From Candidate Require Import ProofBatch0050 ProofBatch0044 ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0003 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0034 ProofBatch0032 ProofBatch0002 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0013 ProofBatch0017 ProofBatch0047 ProofBatch0046 ProofBatch0045 ProofBatch0048 ProofBatch0049 ProofBatch0060 ProofBatch0176 ProofBatch0177 ProofBatch0175 ProofBatch0043 ProofBatch0173 ProofBatch0061 ProofBatch0011 ProofBatch0021 ProofBatch0052 ProofBatch0014 ProofBatch0070 ProofBatch0041 ProofBatch0155 ProofBatch0008 ProofBatch0119 ProofBatch0120 ProofBatch0154 ProofBatch0018 ProofBatch0172 ProofBatch0159 ProofBatch0019 ProofBatch0075 ProofBatch0067 ProofBatch0009 ProofBatch0059 ProofBatch0031 ProofBatch0042 ProofBatch0033 ProofBatch0027 ProofBatch0161 ProofBatch0022 ProofBatch0020 ProofBatch0163 ProofBatch0058 ProofBatch0093 ProofBatch0165 ProofBatch0083 ProofBatch0086 ProofBatch0164 ProofBatch0051 ProofBatch0071 ProofBatch0055 ProofBatch0068 ProofBatch0156 ProofBatch0076 ProofBatch0160 ProofBatch0053 ProofBatch0150 ProofBatch0015 ProofBatch0063 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0157 ProofBatch0054 ProofBatch0080 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0085 ProofBatch0112 ProofBatch0105 ProofBatch0078 ProofBatch0062 ProofBatch0137 ProofBatch0072 ProofBatch0135 ProofBatch0115 ProofBatch0132 ProofBatch0126 ProofBatch0111 ProofBatch0057 ProofBatch0069 ProofBatch0074 ProofBatch0139 ProofBatch0103 ProofBatch0073 ProofBatch0077 ProofBatch0128 ProofBatch0133 ProofBatch0129 ProofBatch0125 ProofBatch0113 ProofBatch0134 ProofBatch0138 ProofBatch0095 ProofBatch0090 ProofBatch0056 ProofBatch0038 ProofBatch0037 ProofBatch0130 ProofBatch0091 ProofBatch0089 ProofBatch0140 ProofBatch0118 ProofBatch0082 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0092 ProofBatch0123 ProofBatch0097 ProofBatch0116 ProofBatch0141 ProofBatch0106 ProofBatch0087 ProofBatch0146 ProofBatch0094 ProofBatch0131 ProofBatch0142 ProofBatch0147 ProofBatch0066 ProofBatch0145 ProofBatch0158 ProofBatch0064 ProofBatch0162 ProofBatch0174 ProofBatch0171 ProofBatch0166 ProofBatch0084 ProofBatch0099 ProofBatch0100 ProofBatch0122 ProofBatch0121 ProofBatch0144 ProofBatch0143 ProofBatch0124 ProofBatch0101 ProofBatch0117 ProofBatch0127 ProofBatch0148 ProofBatch0149 ProofBatch0169 ProofBatch0168 ProofBatch0167.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require Lia List Bool Classical_Prop Relations ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
Module Qebl.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qap QbJ Qw2 QD8 QaKv QG.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qak.
Local Opaque guestAst Yi evaluate.
Import QaOs.
Import QaKr.
Local Opaque guestAst.
Import Qdys QbY QaA Qebk Qdwx QaJE QD8 QdsR Qdwu QcZ.
Definition row_fee a:=YF Yhf+(Yc9b+(1+((YF indexed_set_call+setter_fee a)+10))).
Lemma continuing_cost {F} (start:state 64 F)a:mapped start ->base_addr start=n2w sourceBase ->priced_rows start a ->YlnW QG.entry_call start(row_fee a).
Proof.
intros M Base Prices s u v j At Map Arena(h&arr&n&H&Tree&Arr&Nn&Small&Space&Values&Order)G Nz Tick B W.
assert(Seen:reached QG.entry_call start Yhf(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n i)))by(now rewrite n2w_w2n).
destruct(YcHb start(dec_clock s)Yhf M Base eq_refl Seen)as(key&K&Kr&_).
destruct(Prices(dec_clock s)u h arr n(w2n i)Seen H Tree Arr Nn Iw Lt Small Space Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(st&done_&Bind&Step&Pay).
destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Clock) &Run& ->).
let p:=eval hnf in Yhf in change(source_work YF p(dec_clock s)=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Seen)D Look)as ->.
lazymatch type of Run with evaluate(_,?y)=_=>destruct(YaD YF YYY y)as[x X];pose proof(Yc9c y _ _ x Map Run ltac:(discriminate)X)as Cost end.
rewrite X in W.
lazymatch type of Step with evaluate(_,?ms)=_=>set(mid:=ms)in*end.
destruct(YaD YF indexed_set_call mid)as[b P];specialize(Pay b P).
unfold row_fee;destruct(_&&_)%bool in W.
- change(YiW(YF Yhf)(Yog(Some x)(source_work YF row_tail mid))=Some j)in W.
let p:=eval hnf in row_tail in change(YiW(YF Yhf)(Yog(Some x)(source_work YF p mid))=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W.
let p:=eval hnf in indexed_set_call in change(evaluate(p,mid)=(None,done_))in Step;change(source_work YF p mid=Some b)in P.
rewrite Step in W;rewrite YaW in P;cbn[work_layer]in P;rewrite P in W.
change(Some(YF Yhf+(x+(1+(b+4))))=Some j)in W.
assert(Eq:YF Yhf+(x+(1+(b+4)))=j)by congruence;rewrite<-Eq;lia.
- change(Some(YF Yhf+(x+0))=Some j)in W.
assert(Eq:YF Yhf+(x+0)=j)by congruence;rewrite<-Eq;lia.
Qed.
End Qebl.
Module Qebm.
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
Import QN QT QQ QaP QJ QG QaT Qke QbX Qas QaEw QhS Qap Qab Qko.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw2 QdsP QdsQ QdsR QJ Qdwu Qahj Qas Qdww Qdwx.
Theorem ridge_return_budget {F} root(start:state 64 F)b last limit(origin:state 64 F):(forall s,reached root start ridge s->blocks s<=limit) ->YlnW QG.entry_call origin b ->(forall s,reached root start ridge s->Y7 s/\YdXg origin s/\ reached QG.entry_call origin ridge s)->Yb0 root start Yhf last ->let g:=fst Yams in let c:=YF(While g Yhf)in Yb0 root start(While g Yhf) (last+c+(c+b)*(1+limit)).
Proof.
intros Cap Cheap Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=last+c+(c+b)*rank s).
{ eapply(ranked_last_work YF g Yhf(fun st k=>mapped st/\ reached root start(While g Yhf)st/\ k=rank st)b last); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yhf(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try solve[split;[intros j;exact(Price(dec_clock st)_ u j Row Map B nt)|unfold rank;lia]].
- exfalso;exact(YEU Yhf eq_refl _ _ B).
- destruct(Limit st At)as[Arena[Live Global]];split;[intros j;exact(Cheap st u v j Global Map Arena Live G nz clk B)|].
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlnV origin st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
pose proof(Cap _ Reached);unfold rank,balance;lia.
Qed.
End Qebm.
Module Qebn.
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
Import QT Qbe Qap QN QbP QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw2 QuM QyD Qahj Qas QdsR QdsQ Qdwx Qebm.
Section VariableRoom.
Variable limit:N.
Definition ridge_extra row last(g:exp 64)(body:prog 64):=Some(last+(YF(While g body)+row)*(1+limit)).
Definition ridge_work(update digest cheap:N):=(127+4*(1+limit))+(1+limit)*cheap+(340+update)+digest.
Lemma ridge_reflects update digest cheap:normal_quote_using(ridge_extra cheap(340+update))(Y2r update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest cheap).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YiW Yog YyJ option_map].
f_equal;repeat match goal with|-context[YF ?p]=>let n:=eval vm_compute in(YF p)in change(YF p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b last:forall origin:state 64 F,(forall s,reached root start ridge s->blocks s<=limit) ->YlnW QG.entry_call origin b -> (forall s,reached root start ridge s->Y7 s/\YdXg origin s/\ reached QG.entry_call origin ridge s)->Yb0 root start Yhf last ->reached_loops root start(ridge_extra b last)(Yh guestFn_build_mpt_indexed).
Proof.
intros origin Cap Cheap Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;rewrite N.add_assoc,(N.add_comm _ last);exact(ridge_return_budget root start b last limit origin Cap Cheap Lim Row).
Qed.
Local Opaque Yhf Y2r ridge_extra Yamv guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest cheap:forall origin:state 64 F,(forall s,reached root start ridge s->blocks s<=limit) ->YlnW QG.entry_call origin cheap -> (forall s,reached root start ridge s->Y7 s/\YdXg origin s/\ reached QG.entry_call origin ridge s)->Yb0 root start(Yh guestFn_mpt_set)update ->Yb0 root start(Yh guestFn_mpt_root)digest ->Yb0 root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest cheap).
Proof.
intros origin Cap Cheap Lim U R;pose proof(Yc9d _ _ _ _ U R)as Env.
apply(YVI root start(ridge_extra cheap(340+update))(Y2r update digest)Env); [apply(ridge_loop _ _ _ _ origin Cap);[exact Cheap|exact Lim|];exact(YND root start _ _ Env Yhf _(YSo _) (Yc9g update digest))|exact(ridge_reflects update digest cheap)].
Qed.
End VariableRoom.
End Qebn.
Module Qebo.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX QJ Qjf QcN QcO Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw QcH Qb6 Qdq Qdyl Qdym Qdyr Qdyn Qdys QaTo.
  Definition nibble_price:N:=Eval vm_compute in Qdyo.key_fee.
Theorem nibble_budget:Yjq(Yh guestFn_mpt_nibble_key)nibble_price.
Proof.
refine(Ybn _ _ _ YcE).
intros input ctxt s0 k Facts;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_&_).
exact(Qdyt.YlpS _ M).
Qed.
Definition indexed_fee:=Eval vm_compute in setter_fee nibble_price.
Print indexed_fee.
Theorem covered_setter_returns:covered_starts(fun _ _ s0 k=> @setter_returns_at Ycfm _(set_clock k s0)nibble_price).
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi YcE)nibble_budget)).
intros input ctxt s0 k((D&Facts)&Nib).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(Un&P).
refine(price_setter _ _ M(setter_internal_price _ M B _)Nib).
intros st At;exact(YlpD _ _ 0 M B Un P(N.le_0_l _)At).
Qed.
End Qebo.
Module Qebp.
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
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq Qbe QJ Qjf QcN QcO Qgr QyA QdrK QdPi QdKD QyD Qaw QcH Qb6 Qdq Qdws QdsR QdyK QY QdyT Qdyl Qebk Qebl Qebn QdsX QcL Qc6 QdsP QbX Qebo.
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
Import QN QT QQ QaP QG QaT Qaw Qke QbX Qb6 QcH QaEw QhS QaA Qap Qab Qw2 QdsP QdsR QY QJ QcN QcO Qafa.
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
Import QT Qbe Qb5 Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw2 QuM QyD QdsR Qdwx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qap.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal.
Import QJ QQ QY QG QyZ.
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
Import QY QN QT QQ Qbb QaZ QaIo QJ.
Import Parameters.
Import QyZ QJ QG QeN.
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
Import QT QN Qbb QaZ QQ.
Import alist.
Import QJ QaZ Qf1 QQ Qap QaA QmQ Qb5 QbY Qbe QG QcN QcO Qgr QdK8 QdKD Qfc Qaw Qdq QyA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qap.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QaN.
Import Parameters.
Import QY.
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
Import QY QN QT Qbb QaZ QaIo.
Import QyZ QQ.
Import ProtectedGlobal.
Import QG QJ.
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
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QaZ.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qap.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QaZ.
Import SourceSemantics.
Import QdqR.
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
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QaZ.
Import SourceSemantics.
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
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QaZ.
Import SourceSemantics.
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
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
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
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QaZ.
Import SourceSemantics.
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
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QaZ.
Import SourceSemantics.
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
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QaZ.
Import SourceSemantics.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QQ Qbe QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QQ QdW Qbe QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import Qbe QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ Qdc2 Qdc3 Qau Qdc4 QbJ.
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
Import Qap QN QT QQ Qbe Qb5 QaA.
Import List Lia Bool.
Import Q0y Qdc6 Qdc5 QQz Qdc2 QdqV.
Import QdxF QdxG.
Import QdxF QdxG QdxH.
Import QdxF QdxG QdxH QdxI.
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
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QaZ.
Import SourceSemantics.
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
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QaZ.
Import SourceSemantics.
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
Import QN QT QY QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QyZ QdxF QdxG QdxH QdxI QdxJ.
Import QdxL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG SiteTracker QJ QT QN Qaw Qab QeN.
Import QcH Qb6 QQ Q0y QdyH QdxF QdxH QdyI.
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
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq Qbe QbX QJ Qjf QcN QcO Qgr QyA QdrK QdPi QdKD Qaw QcH Qb6 Qdq Qdws QdsR QdyK QY Qdyi Qdyj Qdyk Qdyu Qafa QyD QdyT QdyH Qdz7 QdxH QdyI Qdz8.
Import Qebn Qdyu QdyI Qdz8 Qdz9.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition Ylua:N:=Eval vm_compute in Ylpz+YlqF+2000.
Definition Ylub:N:=Eval vm_compute in row_fee nibble_price.
Print Ylua.
Print Ylub.
Definition Yluc limit:=Qebn.ridge_work limit set_price Ylua Ylub.
Definition Ylud {F}(start:state 64 F):=forall s,reached QG.entry_call start YGp s ->mapped s ->has_heap s ->Yb0 YGp s(Yh guestFn_build_mpt_indexed) (Yluc((Qc6.room s+6)/8)).
Section Builder.
Context {F:Type}.
Local Abbreviation work:=(@Qb5.Ybr F).
Local Abbreviation top:=QG.entry_call.
Theorem builder_at(start en:state 64 F)loop:Ylq3 start ->YlqH start ->(forall u,reached Ylq9 en ridge u ->mapped u ->work u ridge loop) ->reached top start Ylq9 en ->mapped en ->work en Ylq9(loop+Ylua).
Proof.
intros Ready Handles Loop At M;destruct YlqC as(Pm&Pn);pose proof(lr0 Ylq9 en)as L0.
rewrite Ya3r in L0 at 2;rewrite Ya3r at 1.
refine(Qdc2.work_most en _(loop+Ylpz+(mark_fee+YlqB+cell YlqA)+2000)_ _ _);[|rewrite<-N.add_assoc,<-N.add_assoc;apply N.add_le_mono_l;vm_compute;discriminate].
refine(Qdc2.work_most en _ _ _(shaped_bind en _ _ _ _ _ mark_fee(loop+Ylpz+(YlqB+cell YlqA)+1800)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdqV.body_at _(QdqQ.Ylc2 F)en _ _ b l r _ M Pm En). }
intros b1 l1 r1 v1 z1 En1 Run1 Sa1 Sb1;pose proof(YI _ _ _ _ Run1 M)as M1.
pose proof(lrs _ _ _ _ _ _ L0(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Run1 Sa1 Sb1))as L1.
match goal with|-Qb5.Ybr ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M1.
refine(Qdc2.work_most a _ _ _(shaped_bind a _ _ _ _ _ YlqB(loop+Ylpz+cell YlqA+1600)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdqV.body_at _(QdqQ.Ylc2 F)a _ _ b l r _ Ma Pn En). }
intros b2 l2 r2 v2 z2 En2 Run2 Sa2 Sb2;pose proof(YI _ _ _ _ Run2 Ma)as M2.
pose proof(lrs _ _ _ _ _ _ L1(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Run2 Sa2 Sb2))as L2.
match goal with|-Qb5.Ybr ?st _ _=>set(c:=st)in*end.
assert(Mc:mapped c)by exact M2.
refine(Qdc2.work_most c _ _ _(Qdc6.YNp c _ _ _ _(loop+Ylpz+cell YlqA+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros v V;cbn[eval]in V;injection V as<-.
pose proof(lrs _ _ _ _ _ _ L2(l_dec(strlit "i")One(panLang.Const(n2w 0)) (Seq ridge(Seq root_call YlqA))c(ValWord(n2w 0))eq_refl eq_refl))as L3.
match goal with|-Qb5.Ybr ?st _ _=>set(d:=st)in*end.
assert(Md:mapped d)by exact M2.
pose proof(lrs _ _ _ _ _ _ L3(l_seql _ _ _))as L4.
refine(Qdc2.work_most d _ _ _(QQz.flat_seq d _ _ loop(Ylpz+cell YlqA+1200)_ _)_);[| |lia].
{ intros r t k E Nt W;exact(Loop d(Yaa _ _ _ _ L4)Md r t k E Nt W). }
intros u Eu;pose proof(YI _ _ _ _ Eu Md)as Mu.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ L3(l_seqr _ _ _ _ Eu))(l_seql _ _ _))as L5.
destruct(Handles en root_call u _ At L5(conj eq_refl eq_refl))as(mark&Hm&Typed).
refine(Qdc2.work_most u _ _ _(QQz.flat_seq u _ _(Ylpz+100) (cell YlqA+100)_ _)_);[| |lia].
- refine(Qdc2.work_most u _ _ _(QQz.flat_call u _ _ _ Ylpz(or_intror eq_refl)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros b l r En;pose proof(reached_child _ _ _ _ _ _(reached_trans top start en Ylq9 At _ _(Yaa _ _ _ _ L5))(called_run _ _ _ _ _ _ _ En))as A5.
pose proof En as(vs&Args&_);cbn[extra.OPT_MMAP]in Args.
assert(Ev:eval u(Var Local(strlit "m"))=Some(ValWord mark))by exact Hm.
rewrite Ev in Args;destruct(eval u(Var Local(strlit "out")))as[o|]eqn:Out;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval u)[Var Local(strlit "m");Var Local(strlit "out")]=Some[ValWord mark;o])by(cbn[extra.OPT_MMAP];rewrite Ev,Out;reflexivity).
destruct(entered u(strlit "mpt_root")_ b l r _ _ _ _(proj1 Mu)root_known A2 En)as(-> & ->).
exact(root_work start _ mark Ready A5 Mu eq_refl Typed).
- intros y Y;apply cells;[exact(YI _ _ _ _ Y Mu)|vm_compute;reflexivity|lia].
Qed.
End Builder.
Theorem Ylue:covered_starts(fun _ _ s0 k=>Ylud(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Ygi(Yae _ _ YcE live_inputs)) (Yae _ _ covered_setter_returns(Yae _ _ sharp_set sharp_root)))(Yae _ _ Ylq8 Ylq7))).
intros input ctxt s0 k(((D&Facts&Live)&Setter&U&R)&Ready&Entries)s At Map H.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(Un&P).
intros en r t w Here Me E Nt W.
pose proof(reached_trans _ _ _ _ At _ _ Here)as Full.
set(limit:=(Qc6.room s+6)/8).
refine(Qdc2.work_most en _((340+set_price)+YF ridge+(YF ridge+Ylub)*(1+limit)+Ylua)_ _ _ r t w E Nt W).
2:{ unfold Yluc,Qebn.ridge_work;fold limit;change(YF ridge)with 4;lia. }
refine(builder_at(set_clock k s0)en _ Ready _ _ Full Me).
- intros e site caller args A L C;exact(reached_builder_root_handle input ctxt s0 k e site caller args D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries A L C).
- intros u Ur Mu r1 t1 k1 E1 N1 W1.
pose proof(Yc9d _ _ _ _ U R)as Env.
refine(Qebm.ridge_return_budget YGp s Ylub(340+set_price)limit(set_clock k s0) (fun t=>tail_blocks s t Map H)_ _ _ u r1 t1 k1(reached_trans _ _ _ _ Here _ _ Ur)Mu E1 N1 W1).
+exact(continuing_cost _ _ M B(priced_rows_via_setter _ _ _ _ _ D Setter)).
+intros st Site;pose proof(reached_trans _ _ _ _ At _ _ Site)as Fu.
exact(conj(YlgO _ _ 0 M B Un P(N.le_0_l _)Fu)(conj(Live st Fu)Fu)).
+intros st r2 t2 j Site;exact(YND _ _ _ _ Env Yhf _(YSo _) (Yc9g set_price root_price)st r2 t2 j(reached_trans _ _ _ _ At _ _ Site)).
Qed.
End Qebp.
Module Qebq.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX Qsl QJ Qjf Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QG QaV QdSi QdSj.
  Import Qdw2 QcL QbX Qb2 Qgr QaD.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkW "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yi5=[(YaO,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yi5.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:Yb0 QG.entry_call start YaO n ->region_quote(from_beacon n)silent block_known Yi5=Some k ->Yb0 QG.entry_call start Yi5 k.
Proof.
intros R Q;refine(Y4f(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yi5 k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(YdP QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YSN;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import QY.
Definition new_bloom_price:N:=YF YvU+180000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YCI p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->Yb0 root start YvU new_bloom_price ->YanW root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->Yb0 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y4f cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanL)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(YdP root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YCI q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 YCI _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeI YCI QG.entry_call))in In;rewrite Yl30 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qebq.
Module Qebr.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX Qsl QJ Qjf Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QG QaV QdSi QdSj.
  Import Qdw2 QcL QbX Qb2 Qgr QaD.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkW "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yi5=[(YaO,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yi5.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:Yb0 QG.entry_call start YaO n ->region_quote(from_beacon n)silent block_known Yi5=Some k ->Yb0 QG.entry_call start Yi5 k.
Proof.
intros R Q;refine(Y4f(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yi5 k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(YdP QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YSN;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import QY.
Definition new_bloom_price:N:=YF YvU+2150000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YCI p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->Yb0 root start YvU new_bloom_price ->YanW root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->Yb0 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y4f cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanL)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(YdP root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YCI q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 YCI _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeI YCI QG.entry_call))in In;rewrite Yl30 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qebr.
Module Qebs.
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
Import QN QT QU Qbb Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qp5 QaY QaZ QaSI Qd9t.
Definition Yluf {F}(s:state 64 F):=exists i,Ya s(strlit "i")i/\ forall n,Ya s(strlit "len")n ->w2n i<=w2n n.
Lemma Ylug {F}(s:state 64 F)i n:Ya s(strlit "i")i ->Ya s(strlit "len")n ->eval s Yccs=Some(ValWord(if w2n n<? w2n(i+n2w 64)%w then n2w 0 else n2w 1)).
Proof.
intros I N;unfold Yccs;cbn[eval loc];rewrite(Ybh _ _ _ _ I),N.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n;destruct(_<? _);reflexivity.
Qed.
Lemma Yluh {F}(s t:state 64 F):Ya s(strlit "i")(n2w 0) ->evaluate(Ycct,s)=(None,t) ->exists i,Ya t(strlit "i")i/\ forall n,Ya t(strlit "len")n ->w2n i<=w2n n<w2n i+64.
Proof.
intros Z Run.
assert(V:Yluf s)by(exists(n2w 0);split;[exact Z|intros;apply N.le_0_l]).
assert(Step:forall(x y:state 64 F)w,Yluf x ->eval x Yccs=Some(ValWord w) ->w<>n2w 0 ->evaluate(YXg,dec_clock x)=(None,y) ->Yluf y).
{ intros x y w(i&I&Le)G NZ Row.
destruct(Ya1 _ _ _ _ Row)as(v&Call&Inc).
pose proof(Yh8 _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")i)by(unfold Ya;rewrite L;exact I).
destruct(YcZ _ _ _ _ Inc)as(z&Add& ->).
rewrite(Ybh _ _ _ _ Iv)in Add;injection Add as<-.
exists(i+n2w 64)%w;split;[reflexivity|]. intros n N.
unfold Ya in N;cbn[set_var set_locals locals]in N;rewrite FLOOKUP_UPDATE,L in N.
change(Ya x(strlit "len")n)in N.
rewrite(Ylug _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[injection G as<-;contradiction|lia].
}
destruct(Qd9t.while_exit Yluf Yccs YXg eq_refl(fun x H=>H)Step s t V Run)as((i&I&Le)&G).
- exists i;split;[exact I|]. intros n N;split;[auto|].
rewrite(Ylug _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[|discriminate G].
rewrite<-(n2w_w2n i),word_add_n2w,w2n_n2w in H.
eapply N.lt_le_trans;[exact H|apply N.mod_le;discriminate].
Qed.
End Qebs.
Module Qebt.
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
Import QAR QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 QdJL.
  Import QdYC Qnx QnI QaN Qa6Y Qyh Qdw1 Qxb Qfc Qf5 QdYi.
Import Qpt Qii.
Definition Ylui:state2:=List.fold_left(take[]) [Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)]] (sharp_table|+ (strlit "sha256_finish",417),[]).
Definition Yluj:=match YaOY with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition Yluk:renv:=[(strlit "rem",(0,63))].
Definition Ylul:=QdYi.all_price trial_text Ylui 100 Yluj Yluk.
Lemma Ylum F:good F Ylui.
Proof.
unfold Ylui;apply(plan_good F[] (List.Forall_nil _));split;[|constructor].
apply Yy0;[exact(YkZw F)|].
intros ps p sh D;exact(Qdw1.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition Ylun:N:=31726.
Theorem Yluo {F}(s:state 64 F):mapped s ->knows s Yluk ->forall r t k,evaluate(Yluj,s)=(r,t) ->r<>Some TimeOut ->source_work YF Yluj s=Some k ->k<=Ylun.
Proof.
intros M K r t k E Nt W.
assert(Q:match Ylul with Some o=>rc o=?Ylun|None=>false end=true)by(vm_compute;reflexivity).
unfold Ylul,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F _ _(proj1(Ylum F)) (proj2(Ylum F))) (QdYi.all_loops_ok F trial_text 100 _ _(trial_text_ok F) (proj1(Ylum F)) (proj2(Ylum F)))M K H r t k E Nt W)).
Qed.
End Qebt.
Module Qebu.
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
Import QT QN QU QQ QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qbu Qap QaA Qbe QSX Qkc Qb5 Qmz QbY Qpt Qebs Qebt QdW Qfc QdJH Qdw1 QaSI.
Local Opaque evaluate Yi source_work.
Definition Ylup:exp 64:=Op asm.Sub[Var Local(strlit "len");Var Local(strlit "i")].
Lemma Yluq {F}(s t:state 64 F)v:Ya s(strlit "i")(n2w 0) ->evaluate(Ycct,s)=(None,t) ->eval t Ylup=Some v ->knows(set_var(strlit "rem")v t)Yluk.
Proof.
intros Z Run E.
destruct(Yluh _ _ Z Run)as(i&I&Q).
unfold Ylup in E;cbn[eval extra.OPT_MMAP]in E;rewrite I in E.
destruct(FLOOKUP(locals t)(strlit "len"))as[[[n]| |]|]eqn:N;try discriminate E.
specialize(Q n N);injection E as<-.
intros x a u A U;cbn[Yluk rassoc]in A.
destruct(YdD x(strlit "rem"))as[->|];[|discriminate A].
injection A as<-;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U.
change(Some(ValWord(n-i)%w)=Some u)in U;injection U as<-.
change(0<=w2n(n-i)%w<=63);rewrite YkS6 by lia;lia.
Qed.
Definition Ylur:=YaOa 52 sha_loop_work(4+Ylun).
Theorem Ylus F:@Yb9 F YF Y6r Ylur.
Proof.
intros s r t k M E G W.
revert r t k E G W.
change(Qb5.Ybr s(Seq YaOX(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq Ycct YaOY))) (YaOa 52 sha_loop_work(4+Ylun))).
refine(YrZ s _ _ 52 _(fun r t k=>YeF _ YaOO YaOX 52(f_equal fst checked_sha_sides)s r t k M)_).
intros u Run;pose proof(YI _ _ _ _ Run M)as Mu.
intros r t k E ok W;refine(YpU _ _ _ _ _ _ _ _ _ _ E ok W).
intros v[= <-]vt vr vk;revert vr vt vk;set(entry:=set_var(strlit "i") (ValWord(n2w 0))u).
refine(YrZ entry Ycct YaOY sha_loop_work(4+Ylun) (fun r t k=>sha_loop_fine F entry r t k Mu)_).
intros z Loop;pose proof(YI _ _ _ _ Loop Mu)as Mz.
change(Qb5.Ybr z(Dec(strlit "rem")One Ylup Yluj) (4+Ylun)).
intros r' t' k' E' G' W';refine(YpU _ _ _ _ _ _ _ _ _ _ E' G' W').
intros x X tx rx j;exact(Yluo(set_var(strlit "rem")x z)Mz(Yluq entry z x eq_refl Loop X)rx tx j).
Qed.
End Qebu.
Module Qebv.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL QsF QBL QB1 QdJB Qkc Qp5 QdIq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJD.
  Import Qdw1 Qebu.
Definition sha_price:N:=Eval vm_compute in Ylur.
Definition requests_table:specs:=[(strlit "heap_mark",Yfq 2);(strlit "heap_release",Yfq 5);(strlit "alloc",Yfq 84);(strlit "sha256",Yfq sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkQI);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(YuY F _ _ _ _ _ sha_decl(Ylus F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\ l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in*;pose proof(Y5r _ _ In)as Top;unfold Yhb in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(YhvR p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Yb9 F YF(Yh guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(YqD F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in*;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(Ye0(slice_state z y o c m b)) | |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>apply(Ye0(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i&In& -> &Pay);pose proof(Y5r _ _ In)as Top;unfold Yhb in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in*;unfold after in*;nia).
reduce;split;[apply Hx;unfold after,slice_step in*;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in*;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w|- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in*;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in*;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in*;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in*;lia.
Qed.
Eval vm_compute in(Qdw1.requests_hash_price,requests_hash_price).
End Qebv.
Module Qebw.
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
Import QaR Qe3 QaA QbY QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq Qbe QdJD QbX Qsl QJ QtU Qjf Qgr QdJE QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QG QaV QdSi QdSj.
  Import Qdw2 QcL QbX Qgr.
Import QY Qebr.
Definition block_known(f:mlstring):=if bool_decide(f=strlit "compute_requests_hash")then Some Qebv.requests_hash_price else QdPj.block_known f.
Lemma block_known_sound F:@Ydp F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(QdPj.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as<-;rewrite QdJE.requests_decl in D;injection D as _<- _;exact(Qebv.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))YanL then Some(0,[f])else option_map Y4u(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))YanL then Some(cost f)else block_known f.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->Yb0 root start YvU new_bloom_price ->YanW root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->Yb0 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y4f cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanL)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(YdP root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YCI q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 YCI _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeI YCI QG.entry_call))in In;rewrite Yl30 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qebw.
Module Qebx.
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
Import QaR Qe3 QaA QbY QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX Qsl QJ Qjf Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QG QaV QdSi QdSj Qdvz.
  Import Qdw2 QcL QbX Qb2 Qgr QaD.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkW "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yi5=[(YaO,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yi5.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:Yb0 QG.entry_call start YaO n ->region_quote(from_beacon n)silent block_known Yi5=Some k ->Yb0 QG.entry_call start Yi5 k.
Proof.
intros R Q;refine(Y4f(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yi5 k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(YdP QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YSN;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import QY.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->Yb0 root start YvU bloom_call_price ->YanW root start cost ->forall p n,region_quote bloom_marks silent(known_env cost)p=Some n ->Yb0 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y4f bloom_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanL)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(YdP root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YCI q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 YCI _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeI YCI QG.entry_call))in In;rewrite Yl30 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qebx.
Module Qeby.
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
Import QaR Qe3 QaA QbY QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX Qsl QJ Qjf Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QG QdSi QdSj Qdvz.
  Import QdsX QY QcL Qc6 Qebp.
Definition Ylut:=strlit "build_mpt_indexed".
Definition Yluu(c:mlstring->N)(n m:N) (x:mlstring):N:=if bool_decide(x=Ylut)then n else if bool_decide(x=strlit "compute_state_root")then m else c x.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Bloom:Yb0 root start YvU bloom_call_price.
Hypothesis Calls:YanW root start c.
Hypothesis Tails:Qebp.Ylud start.
Hypothesis Z:forall s,reached root start YGp s->mapped s->has_heap s->Yb0 YGp s(Yh guestFn_compute_state_root)(Qdsn.YlhI s).
Lemma Yluv s:reached root start YGp s ->forall p n,Yb0 root start p n ->Yb0 YGp s p n.
Proof. intros At p n B u r t k Site;exact(B u r t k(reached_trans _ _ _ _ _ _ At Site)). Qed.
Definition YaIf(s:state 64 HostMemory.HostMemory):=Yluu c(Yluc((room s+6)/8)) (Qdsn.YlhI s).
Lemma local_calls s:reached root start YGp s ->mapped s ->has_heap s ->YanW YGp s(YaIf s).
Proof.
intros Site Map Heap f ps p sh In Decl;unfold YaIf,Yluu.
destruct(bool_decide(f=Ylut))eqn:H.
- apply bool_decide_spec in H;subst f.
assert(D:FLOOKUP Yi Ylut=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _<- _.
exact(Tails s Site Map Heap).
- destruct(bool_decide(f=strlit "compute_state_root"))eqn:J.
+apply bool_decide_spec in J;subst f.
assert(D:FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _<- _;exact(Z s Site Map Heap).
+exact(Yluv s Site _ _(Calls f ps p sh In Decl)).
Qed.
End EndPrice.
End Qeby.
Module Qebz.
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
Import QN QT QU QQ QaP QJ QaT Qke QbX QaEw QhS Qbu Qap Qab Qko.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw2 QdsP QdsR Qbu QJ QcZ QU QdB.
Definition Yluw {F}(s:state 64 F)limit:=forall n,Ya s(strlit "n")n ->w2n n<=limit.
Theorem Ylux {F} root(start:state 64 F)limit b:(forall s,reached root start ridge s->Yluw s limit)->Yb0 root start Yhf b ->let g:=fst Yams in let c:=YF(While g Yhf)in Yb0 root start(While g Yhf) (c+(c+b)*(1+limit)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+(limit-Ya0G st(strlit "i"))).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(YnU YF g Yhf(fun st k=>mapped st/\ reached root start(While g Yhf)st/\ k=rank st)b); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yhf(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEU Yhf eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
change(eval st(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord v))in G.
destruct(lower_true _ _ _ _ G nz)as(i&n&I&Nn&Less).
pose proof(Limit st At n Nn)as Hi.
pose proof(YhZ(strlit "i")Yhf 1 eq_refl(dec_clock st)i I)as Next.
rewrite B in Next.
unfold rank;rewrite(Ya0I _ _ _ I),(Ya0I _ _ _ Next).
unfold word_add;rewrite !w2n_n2w.
pose proof(w2n_lt n)as Fit.
change(dimword 64)with 18446744073709551616 in*.
rewrite(N.mod_small 1)by lia;rewrite N.mod_small by lia;lia. }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;lia.
Qed.
End Qebz.
Module Qec0.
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
Import QT Qbe QN QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw2 QuM QyD QdsR QdsW Qebz.
Section VariableRoom.
Variable limit:N.
Lemma Yluy {F} root(start:state 64 F)b: (forall s,reached root start ridge s->Yluw s limit)->Yb0 root start Yhf b ->reached_loops root start(ridge_extra limit b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(Ylux root start limit b Lim Row).
Qed.
Theorem Yluz {F} root(start:state 64 F)update digest: (forall s,reached root start ridge s->Yluw s limit)->Yb0 root start(Yh guestFn_mpt_set)update ->Yb0 root start(Yh guestFn_mpt_root)digest ->Yb0 root start(Yh guestFn_build_mpt_indexed)(ridge_work limit update digest).
Proof.
intros Lim U R;pose proof(Yc9d _ _ _ _ U R)as Env.
apply(YVI root start(ridge_extra limit(340+update))(Y2r update digest)Env); [apply Yluy;[exact Lim|];exact(YND root start _ _ Env Yhf _(YSo _) (Yc9g update digest))|exact(ridge_reflects limit update digest)].
Qed.
End VariableRoom.
End Qec0.
Module Qec1.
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
Import QN QT QJ Qav SiteTracker.
Import QTB Qex QU.
Open Scope N_scope.
Import QdsX.
Definition Ylv0(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[_;Var Local k;_]=>bool_decide(f=strlit "build_mpt_indexed") &&bool_decide(k=strlit "ntx") |_=>false end.
Definition Ylv1(f:mlstring):=negb(existsb(fun g=>bool_decide(f=g)) [strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]).
Example counted_scope:forallb(YaG Ylv0 Ylv1)(functions guestAst)=true/\ forallb(YaG(fun _=>false)Ylv1)(functions guestAst)=true/\excludes_site(fun _=>false)Ylv1 YGp=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ylv2 {F}(s:state 64 F):=forall w,Ya s(strlit "ntx")w ->w2n w<=8279.
Lemma counted_path {F}(s t:state 64 F)q:code s=Yi ->Ylv2 s ->reached YGp s q t ->Ylv0 q=true ->Ylv2 t.
Proof.
intros C Bound Site Mark n Word.
destruct counted_scope as(M&A&B).
pose proof(YOy _ _ _ _ _ _ M A B C Site Mark)as L.
pose proof(Yjk(strlit "ntx")YGp s q t eq_refl L)as Eq.
apply Bound;unfold Ya;rewrite<-Eq;exact Word.
Qed.
End Qec1.
Module Qec2.
Import Q3w Qab.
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
Import Qat QT QQ Qaf QJ QG Q1U Q6v Q2P Qa7 Q3w QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QaY QaV.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qma QQ Qaf QJ QN QEx Qau Qiq Qat QG QY QaT Qav QDo Quo Qbg QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QT Qav QKZ QaY QQ Qaf QJ Qab QY Qau QG Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6.
Local Opaque evaluate guestAst.
Import QDo QQ Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qab QQ QG QN QT Qaf Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qaf QeN QJ SiteTracker QG QQ QN QT QY.
Import QbX Qc4 Qgv QaN Qab QWS Qav QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB Qbg.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import QT QQ QbO Qaf QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qbg QaV QaN QcmM QcmK QaT Qat Qau Qha QjQ QccS Qab QZQ Qav.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP Qcmt Qciu Qcms Qcmu Qns Qmi QDb QTu QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import Qat QfA QT QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj QPM QIH QJd QaV Qav QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH Qaf QY QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT Quo Qma QqC QQ Qaf QJ QN Qau QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QaP QaN QY QJ Qab QQ Qw9 QiG QzE Qaf.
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
Import QaN QQ QbO QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd QuX Qm9 QI2 QXZ QMq Qbg QaV Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QY QkH.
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
Import QG QN QQ QaN Qb2 Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qab QQ QG QN QT Qaf Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qaf QeN QJ SiteTracker QG QQ QN QT QY.
Import QbX Qc4 Qgv QaN Qab QWS Qav QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB Qbg.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QcI0 Q63 QtM Qtm Qrv QdT QeO QaV QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qbg QG QQ QaY QY QaV.
Import SourceSemantics.
Import lemmas.
Import Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qma QQ Qaf QJ QN QEx Qau Qiq Qat QG QY Qa7 QaT Qav QsG QDo QqC Quo Qbg.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QQ QY Qaf Qdz QbX QqP Qma Qvt QCW QeS Qav QwK QiG QcqB QcqC.
Import QPS QCW Qvt QqP Qrv Q0r Qcq8.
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
Import Qdr QqC QJ Qab QQ QG QN QT Qaf Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qaf QeN QJ SiteTracker QG QQ QN QT QY.
Import QbX Qc4 Qgv QaN Qab QWS Qav QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB Qbg.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU.
Import Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ Qaf QaN ProtectedGlobal Qav.
Import QQ QY QaT QG QaX QeS QdT QeO Qab Qdz QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF Qbg QaV QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X QaY QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7.
Import QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QdSg.
Local Opaque evaluate Yi guestAst.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Import Qbg QaV Qss.
Import QdSh QdSi QTB QPM Qav Qc4.
Import QdSj.
Definition Ylv3:list(exp 64):=[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)]);panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)]);loc "rqh"].
Definition Y9f:prog 64:=discard "compute_requests_hash" Ylv3.
Definition Ylv4(p:prog 64):=match p with panLang.Call(Some(None,None))f(panLang.Load _ _::_)=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Lemma Ylv5:YeI Ylv4 QG.entry_call=[Y9f].
Proof. vm_compute;reflexivity. Qed.
Example call_after_tail:forallb(cut_entry tail_mark Ylv4 anywhere)(functions guestAst)=true/\ Yft tail_mark Ylv4 anywhere QG.entry_call=true/\Yft tail_mark Ylv4 anywhere Y9f=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_marks:forallb(YaG allocation_mark tail_member)(functions guestAst)=true/\ forallb(YaG Ylv4 tail_member)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example call_after_allocation:forallb(cut_entry allocation_mark Ylv4 within)(functions guestAst)=true/\ Yft allocation_mark Ylv4 within YfA=true/\Yft allocation_mark Ylv4 within Y9f=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylv6(start s:S):mapped start ->reached QG.entry_call start Y9f s ->exists b last e,reached QG.entry_call start YaO b/\reached YaO b YfA last/\ lreach YfA last Yxh e/\lreach Yxh e Y9f s.
Proof.
intros M At;pose proof(proj1 M)as C.
destruct call_after_tail as(T1&I1&O1).
destruct(Yfz _ _ _ T1 _ _ _ _ C I1 O1 At)as(q1&last&Mark1&R1&S1).
pose proof(Yc3 tail_mark _ _ _ _ C R1 Mark1)as Z1;rewrite tail_sites in Z1;destruct Z1 as[<-|[]].
destruct tail_after_beacon as(T2&I2&O2).
destruct(Yfz _ _ _ T2 _ _ _ _ C I2 O2 R1)as(q2&b&Mark2&R2&S2).
pose proof(Yc3 YJz _ _ _ _ C R2 Mark2)as Z2;rewrite Yl31 in Z2;destruct Z2 as[<-|[]].
pose proof(YJ _ _ C _ _ R1)as Cl.
destruct call_after_allocation as(T3&I3&O3).
destruct(Yfz _ _ _ T3 _ _ _ _ Cl I3 O3 S1)as(q3&e&Mark3&R3&S3).
pose proof(Yc3 allocation_mark _ _ _ _ C(reached_trans _ _ _ _ _ _ R1 R3)Mark3)as Z3;rewrite Yl32 in Z3;destruct Z3 as[<-|[]].
destruct tail_scope as(Closed&Root&Inner);destruct tail_marks as(Alloc&Bloom).
exists b,last,e;split;[exact R2|split;[exact S2|split]].
- exact(YOy allocation_mark tail_member _ _ _ _ Alloc Closed Root Cl R3 Mark3).
- exact(YOy Ylv4 tail_member _ _ _ _ Bloom Closed Inner(YJ _ _ Cl _ _ R3)S3 ltac:(vm_compute;reflexivity)).
Qed.
End Qec2.
Module Qec3.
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
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork Qbe.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 Qii QdJL.
  Import QdYC Qnx QnI QaN Qa6Y Qyh Qdw1 Qxb Qfc Qf5 QdYi.
Definition request_map:=sharp_table|+ (strlit "sha256",sha_price).
Definition eight:renv:=[(strlit "n",(0,8))].
Definition req_body:=Yh guestFn_compute_requests_hash.
Definition req_cost:=QdYi.all_price trial_text(request_map,[])100 req_body eight.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Ydp F(YaN request_map).
Proof.
apply Yy0;[exact(YkZw F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite Qdw1.sha_decl in D;injection D as _<- _;exact(sha_work F).
Qed.
Theorem Ylv7 {F}(s:state 64 F):mapped s ->knows s eight ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->source_work YF req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _)) (QdYi.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.
Print req_limit.
End Qec3.
Module Qec4.
Import Q3w Qab.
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
Import Qat QT QQ QJ QG Q1U Q6v Q2P Qa7 Q3w QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf QZ.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QaY.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qma QQ QJ QN QEx Qau Qiq QZ Qat QG QaT QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QZ QT QKZ QaY QQ QJ Qab Qau QG Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6.
Local Opaque evaluate guestAst.
Import QDo QQ Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qab QQ QG QN QT Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import QeN QJ SiteTracker QG QQ QN QT.
Import QZ QbX Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import QZ QT QQ QbO QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Qat Qau Qha QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP Qcmt Qciu Qcms Qcmu Qns Qmi QDb QTu QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Quo Qma QqC QQ QJ QN Qau QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QZ QaP QaN QJ Qab QQ Qw9 QiG QzE.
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
Import QZ QaN QQ QbO QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd QuX Qm9 QI2 QXZ QMq Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QkH.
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
Import QG QN QQ QZ QaN Qb2 Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qab QQ QG QN QT Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import QeN QJ SiteTracker QG QQ QN QT.
Import QZ QbX Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QcI0 Q63 QtM Qtm Qrv QdT QeO QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaY.
Import SourceSemantics.
Import lemmas.
Import QZ Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qma QQ QJ QN QEx Qau Qiq QZ Qat QG Qa7 QaT QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QQ Qdz QbX QqP Qma Qvt QCW QZ QeS QwK QiG QcqB QcqC.
Import QPS QCW Qvt QqP Qrv Q0r Qcq8.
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
Import Qdr QqC QJ Qab QQ QG QN QT Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import QeN QJ SiteTracker QG QQ QN QT.
Import QZ QbX Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU.
Import Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN ProtectedGlobal.
Import QQ QaT QG QaX QeS QdT QeO Qab Qdz QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W QZ Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X QaY QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7.
Import QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QdSg.
Local Opaque evaluate Yi guestAst.
Import QdEU QdEV SiteTracker QbX QqP.
Import Qss.
Import QdSh QdSi Qc4.
Import Qgp QaR Qcw Qao Qbr QaX.
Import Qqm Qab.
Import QaMx Qa5.
Import QaI Qer Qa3 QQ QG QT QN QJ Qg1 Qmo Qb2.
Import Qgr IRBackCapBuilderShift SiteTracker QdSj.
Import QcrH Qcr6 Qcr5 QdOy QdSk QdSr QdSw QdSx QaA Qap.
Local Opaque evaluate Yi guestAst source_work.
Import Qec3 Qec2 QdSy Qfc.
Definition hash_price:=Qec3.req_limit.
Lemma Ylv8:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Qec3.req_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition at_call(s:S)(p:prog 64)(u:S):=(p=Y9f/\u=s) \/exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")Ylv3 p ls rt/\u=set_locals ls(dec_clock s).
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "compute_requests_hash")then Some hash_price else None.
Definition Ylv9:N:=YF Y9f+hash_price.
Lemma call_quote:Qbe.normal_quote_using(fun _ _=>None)hash_only Y9f=Some Ylv9.
Proof. vm_compute;reflexivity. Qed.
Lemma YlvA(s:S): (forall p ls rt,QJ.entry_call s(strlit "compute_requests_hash")Ylv3 p ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))p hash_price) ->mapped s ->Qb5.Ybr s Y9f Ylv9.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN4(at_call s)Ylv4 _(fun _ _=>None)hash_only _ Y9f Ylv9 _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold Y9f,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof Ylv8 as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold hash_only in Q;destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Eq;[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
apply bool_decide_spec in Eq;subst f;rewrite Ylv8 in D;discriminate D.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Theorem hash_entry(s:S)bo idx:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yj s bo 64=panSem.Word idx ->w2n idx<=8 ->Qb5.Ybr s Y9f Ylv9.
Proof.
intros M Bo Cell Small;apply YlvA;[|exact M].
intros p ls rt(vs&Vals&Look&_).
assert(Ad:eval s(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])=Some(ValWord(bo+n2w 64)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bo;reflexivity. }
cbn[Ylv3 extra.OPT_MMAP]in Vals.
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)])))as[x|]eqn:A;[|discriminate Vals].
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])))as[y|]eqn:Ld;[|discriminate Vals].
destruct(eval s(loc "rqh"))as[o|]eqn:O;[|discriminate Vals].
rewrite(loaded_value s _ _ _ y Ad Cell Ld)in Vals;injection Vals as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ylv8 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch goal with|- Qb5.Ybr ?en _ _=>refine(Qec3.Ylv7 en M _)end.
intros name a u;cbn[eight rassoc];destruct(QdW.YdD name(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord idx:panSem.v 64)=Some u)in L;injection L as<-.
change(0<=w2n idx/\ w2n idx<=8);lia.
Qed.
End Qec4.
Module Qec5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QQ.
Open Scope N_scope.
Import Qb5 QJ.
Lemma YlvB {F} f args a(s:state 64 F) :mapped s -> (forall body ls rt,entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->Ybr s(panLang.Call(Some(None,None))f args) (YF(panLang.Call(Some(None,None))f args)+a).
Proof.
intros M call r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as<-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as<-;lia|].
assert(Entry:entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaD YF callee_body entry)as[j J];rewrite J in W;pose proof(call body ls ret Entry)as paid;pose proof(paid res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;injection W as<-;lia.
Qed.
End Qec5.
Module Qec6.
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
Import Qcd QN QT QJ Qav Qk5 SiteTracker.
Import QTB Qex Qebz Qec0 QdsR QU QQ QdsW.
Open Scope N_scope.
Local Definition tree:=Yh guestFn_build_mpt_indexed.
Definition YlvC:=Eval vm_compute in grow_preparation 16(source_callees tree).
Definition YlvD:=Ydx YlvC.
Example tree_scope:forallb(YaG YlgN YlvD)(functions guestAst)=true/\ forallb(YaG(fun _=>false)YlvD)(functions guestAst)=true/\excludes_site(fun _=>false)YlvD tree=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlvE {F}(en u:state 64 F)limit:code en=Yi ->Yluw en limit ->reached tree en ridge u ->Yluw u limit.
Proof.
intros C Bound Site n Word.
destruct tree_scope as(M&A&B).
pose proof(YOy _ _ _ _ _ _ M A B C Site eq_refl)as L.
pose proof(Yjk(strlit "n")tree en ridge u eq_refl L)as Eq.
apply Bound;unfold Ya;rewrite<-Eq;exact Word.
Qed.
Theorem YlvF {F}(en:state 64 F)limit update digest:mapped en ->Yluw en limit ->Yb0 tree en(Yh guestFn_mpt_set)update ->Yb0 tree en(Yh guestFn_mpt_root)digest ->Yb0 tree en tree(ridge_work limit update digest).
Proof.
intros M Bound;apply Yluz;intros u;exact(YlvE en u limit(proj1 M)Bound).
Qed.
End Qec6.
Module Qec7.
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
Import QN QT QJ QU QeN QaP QQ QRQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QagG.
Import QY Qec5 Qec6 Qebz QdsW Qap Qb5.
Local Lemma YlvG {A B}(f:A->option B)x y z vs:OPT_MMAP f[x;y;z]=Some vs ->exists a b c,vs=[a;b;c] /\f y=Some b.
Proof.
cbn[OPT_MMAP];destruct(f x),(f y),(f z);try discriminate;intros[= <-];eauto 8.
Qed.
Definition YlvH(x z:exp 64):=panLang.Call(Some(None,None)) (strlit "build_mpt_indexed") [x;Var Local(strlit "ntx");z].
Theorem counted_call {F} root(start s:state 64 F)x z limit update digest:reached root start(YlvH x z)s ->mapped s -> (forall w,Ya s(strlit "ntx")w ->w2n w<=limit) ->Yb0 root start(Yh guestFn_mpt_set)update ->Yb0 root start(Yh guestFn_mpt_root)digest ->Ybr s(YlvH x z) (YF(YlvH x z)+ridge_work limit update digest).
Proof.
intros Site Map Small U R.
apply YlvB;[exact Map|].
intros body ls rt Entry.
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))as At.
destruct Entry as(vs&A&Look&Clock).
destruct(YlvG _ _ _ _ _ A)as(a&b&c& -> &Ntx).
destruct(YdRt s _ _ _ _ _ _ _ _(proj1 Map)QRQ.builder_decl Look)as(-> & -> & ->).
lazymatch type of At with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Sz:Yluw en limit).
{ intros n Word;unfold en,Ya in Word;cbn[set_locals locals list.ZIP list.MAP List.map]in Word.
rewrite FLOOKUP_FUPDATE_LIST in Word;apply Small;unfold Ya;change(FLOOKUP(locals s)(strlit "ntx")=Some b)in Ntx;rewrite Ntx;exact Word. }
intros r t j;refine(YlvF en limit update digest Map Sz _ _ en r t j(reached_root _ _)Map).
- intros u o v k P;exact(U u o v k(reached_trans _ _ _ _ _ _ At P)).
- intros u o v k P;exact(R u o v k(reached_trans _ _ _ _ _ _ At P)).
Qed.
End Qec7.
Module Qec8.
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
Import QaR Qe3 QaA QbY QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX Qsl QJ Qjf Qgr QyA QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QG QaV QdSi QdSj Qdvz.
  Import Qdw2 QcL QbX Qgr.
Import QY Qebq.
Import Qebw Qec2 Qec4 QdsX Qec7 Qec1 QdrK QdsW.
Definition indexed_fee:=Eval vm_compute in ridge_work 8279 set_price root_price.
Lemma shape q:Ylv0 q=true ->exists x z,q=YlvH x z.
Proof.
unfold Ylv0;intro E.
repeat match type of E with context[match ?v with _=>_ end]=>is_var v;destruct v;try discriminate E end.
apply andb_true_iff in E as[A B];apply bool_decide_spec in A,B;subst;eexists;eexists;reflexivity.
Qed.
Definition YlvI(p:prog 64):option N:=if YCI p then Some QeaC.bloom_call_price else if Ylv4 p then Some Ylv9 else None.
Local Abbreviation root:=YGp.
Theorem priced_local(base:state 64 HostMemory.HostMemory) (start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->Ylv2 start ->Yb0 root start(Yh guestFn_mpt_set)set_price ->Yb0 root start(Yh guestFn_mpt_root)root_price ->Yb0 root start Y9f Ylv9 ->Yb0 root start YvU QeaC.bloom_call_price ->YanW root start cost ->forall p n,region_quote YlvI silent(known_env cost)p=Some n ->Yb0 root start p n.
Proof.
intros Origin M Count U R0 Hash Bloom Calls p0 n0 Quote.
refine(Y4f YlvI silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanL)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(YdP root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold YlvI in Q;destruct(YCI q)eqn:Mk.
2:{ destruct(Ylv4 q)eqn:Hq;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 Ylv4 _ _ _ _(proj1 M)Site Hq)as Is;change(List.In q(YeI Ylv4 QG.entry_call))in Is;rewrite Ylv5 in Is;destruct Is as[<-|[]].
exact(Hash s r t k At Ms E Ok W). }
injection Q as<-.
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 YCI _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeI YCI QG.entry_call))in In;rewrite Yl30 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qec8.
Module Qec9.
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
Import QaR Qe3 QaA QbY QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX Qsl QJ QtU Qjf Qgr QyA QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QG QdSi QdSj Qdvz.
  Import Qdw2 QdsX QdzB QcL Qc6 QdrK QdsW Qebp.
Import Qeby.
Section Symbolic.
Variable YlvJ:N.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Hypothesis YlvK:forall cost,region_quote Qec8.YlvI silent(Qebw.known_env cost)YGp=Some(open_value cost(YlvJ,final_sites)).
Definition YlvL c:=open_value(Yluu c(Yluc 0)Qdsn.root_base) (YlvJ,final_sites).
Definition allowance c:=YlvL c+(12+3*Ylub).
Lemma YlvM c n m:open_value(Yluu c n m)(YlvJ,final_sites)=YlvJ+(c(strlit "build_block_access_list_rlp")+(c(strlit "validate_block_access_list_gas_limit")+(m+(n+(n+(n+0)))))).
Proof. reflexivity. Qed.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Hash:Yb0 root start Qec2.Y9f Qec4.Ylv9.
Hypothesis Bloom:Yb0 root start YvU QeaC.bloom_call_price.
Hypothesis Calls:YanW root start c.
Hypothesis U:Yb0 root start(Yh guestFn_mpt_set)set_price.
Hypothesis R:Yb0 root start(Yh guestFn_mpt_root)root_price.
Hypothesis Count:forall s,reached root start YGp s ->Qec1.Ylv2 s.
Hypothesis Tails:Qebp.Ylud start.
Hypothesis Z:forall s,reached root start YGp s->mapped s->has_heap s->Yb0 YGp s(Yh guestFn_compute_state_root)(Qdsn.YlhI s).
Lemma YlvN C:1722000000000<=C ->Qebi.finish_paid C root start YGp(allowance c).
Proof.
intros Big s At Map H r t j E Nt W.
pose proof(Qec8.priced_local start s(YaIf c s)At M(Count s At) (Yluv start s At _ _ U) (Yluv start s At _ _ R) (Yluv start s At _ _ Hash) (Yluv start s At _ _ Bloom) (local_calls start c Calls Tails Z s At Map H)_ _(YlvK(YaIf c s))s r t j(reached_root _ _)Map E Nt W)as Cost.
refine(N.le_trans _ _ _ Cost _).
unfold allowance,YlvL,YaIf;rewrite !YlvM.
set(n:=(room s+6)/8).
assert(B:n*8<=room s+6)by(unfold n;rewrite N.mul_comm;apply N.mul_div_le;discriminate).
unfold Yluc,Qebn.ridge_work,Ylub,Qdsn.YlhI,Qdsn.YlhH;nia.
Qed.
End EndPrice.
End Symbolic.
End Qec9.
Module QecA.
Import Q3w Qab.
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
Import Qat QT Qag QQ Qaf QJ QG Qay Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf QZ.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal Qby Qgj QgK QaX Qax QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ Q0P QhS Qms Qhi Qgq Qj0 Qh8.
Import Qay.
Import Qah Qaw QaD.
Import QhD.
Import QKQ.
Import QdM QYx QSx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qak Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag QU Qma QQ Qaf Qc0 QJ QN Qaz QEx Qau Qiq QcD QZ Qat QG QY Qae Qai QaT Qad QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3T Qc3H QagX Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QZ QT Qag QU QKZ QQ Qai Qaf QJ Qab QY Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac.
Local Opaque evaluate guestAst.
Import QDo QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QcD QJ Qae Qaw QaJ Qai Qab QQ QG QN QT Qaf Qac Qad Qag Qev Qay QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbX Qak Qac Qc4 Qgv QaN Qab QWS QdM QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QaD QbO Qfn Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qk4 QdT QYH Quo QsG Qc0 Qma.
Import alist.
Import Qaz Qdz QeO Qo4.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import QZ QT Qag QU Qah QQ QbO Qac Qai Qaf QJ QnN QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qaz QaN QcmM QcmK QaT Qay Qat Qau Qha Qad QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu QfD Q9G QQ QOy QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT QU QJv Qai QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG Qay QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH Qayc Qag Qaf QY QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag QU Quo Qma QqC QQ Qai Qaf Qc0 QJ QN Qau QG Qae Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QZ QaP QaN QY QJ Qab QQ Qac Qak Qad QaD Qw9 QiG QzE Qaf.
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
Import QaD QZ QaN QQ QbO Qac QJ Qfn QN QG Qak Q1Q.
Open Scope N_scope.
Import Qh6 Qtm Qay QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QcD QGd Qaw Qah QuX Qm9 QI2 QXZ QOy QMq Qk4 QAy Qby Qag Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QaJ QY QkH.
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
Import QG QN Qai QQ QZ QaN Qb2 Qpl QcU Qak QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n Qc0 QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QcD QJ Qae Qaw QaJ Qai Qab QQ QG QN QT Qaf Qac Qad Qag Qev Qay QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbX Qak Qac Qc4 Qgv QaN Qab QWS QdM QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QaD QbO Qfn Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qk4 QdT QYH Quo QsG Qc0 Qma.
Import alist.
Import Qaz Qdz QeO Qo4.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz Qk4 QSE QcI0 Q63 QtM Qtm Qrv QdT QeO Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal Qby Qgj QgK QaX Qax QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ Q0P QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU QG Qaz QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QaD Qev QcD.
Import alignment.
Import QhD.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QdM QYx QSx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qak Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag QU Qma QQ Qaf Qc0 QJ QN Qaz QEx Qau Qiq QcD QZ Qat QG QY Qa7 Qae Qai QaT Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QcD QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaJ Qak Qdz QbX QqP Qma Qc0 Qvt QCW QZ Qae Qad QeS QwK QiG QcqB QcqC QEm.
Import QPS Qc0 QCW Qvt QqP Qrv Q0r Qcq8.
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
Import Qdr QqC QcD QJ Qae Qaw QaJ Qai Qab QQ QG QN QT Qaf Qac Qad Qag Qev Qay QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbX Qak Qac Qc4 Qgv QaN Qab QWS QdM QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QaD QbO Qfn Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qk4 QdT QYH Quo QsG Qc0 Qma.
Import alist.
Import Qaz Qdz QeO Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU.
Import Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qr3 Qsa Qcq8.
Import QN QT QJ Qaf QaN Qag ProtectedGlobal.
Import Qaz QQ QY Qby QgK Qad Qah QaT QG Qaw QU Qax Qac Qak QaX QeS QdT QeO Qab Qdz Qc0 QaJ Qai QaYU QaNV QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R Qc3P.
Import Qaaq Qc3C QEm Qc39 Qc3E Qc3D Qc3I Qc3W QZ Qke Qc4 Qc3V QcD.
Import Qk4 QdM Qfn Qat2 QaD Q6D Qp8 QKZ QwK Qc3d Qc3T Qc3H Qh6 QcvM QXm QcqA QPS Qcq9 QcU QAy QdEN QdEM QUF Qgj QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3c Qc3G Qc3X Qc3Y Qayc QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qc3b Qtf Qcq7.
Import QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe.
Local Opaque evaluate Yi guestAst.
Import QaZJ Qax Q7m.
Strategy opaque[Yrc sys_allowed].
Ltac base_const:=lazymatch type of @YhR0 with context[base_addr _=n2w ?c]=>c end.
Local Definition sourceBase:N:=ltac:(let c:=base_const in exact c).
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=checked.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
  Definition phase_start(start s0:S)bo arr pl rows n bs cell raw stable rcs:=w2n bs+80<=w2n(YD bs) /\w2n bs+80<=w2n bo/\ YvI start bo arr pl rows n bs cell raw stable rcs s0/\Y0J s0 bo arr.
Lemma phase_apart(start s0 s:S)bo arr pl rows n bs cell raw stable rcs:phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->YOP start bo arr pl rows n bs cell raw stable rcs s0 s ->Y0J s bo arr.
Proof.
intros(_&_&L&A)St b len J.
exact(A b len(proj2(Yl2X _ _ _ _ _ _ _ _ _ _ _ s0 s L St b len)J)).
Qed.
Section Kept.
Context(start:S)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
  Definition band_state(s:S):=Ynq start s bo arr pl rows n bs cell/\YOP start bo arr pl rows n bs cell raw stable rcs s0 s.
Local Abbreviation R s:=(band_state s).
Lemma band_state_frame(s t:S):mapped s ->Yl t=Yl s ->R s ->R t.
Proof.
intros M E(A&St);destruct Geo as(KeyLo&BoLo&L&_).
destruct(Yl2b start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t M E A(proj1 St))as(B&St2).
exact(conj B(YXv _ _ _ _ _ _ _ _ _ _ _ s0 s t L St St2)).
Qed.
Local Abbreviation level s:=(forall hp,Yn s hp ->aligned 3 hp).
Lemma alloc_band_state s t rv:mapped s ->Ya s(strlit "n")(n2w 8) ->level s ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return rv),t) ->R s ->R t.
Proof.
intros M Arg Al Run(Cat&St);destruct Geo as(KeyLo&BoLo&L&_).
pose proof Cat as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(h&key&log&hdr&tab&H&_&_&_&_&_&_&_& (_&_& (q&Q&Fit&Hi) &_) &_).
unfold Yn in H;rewrite H in Q;injection Q as<-.
destruct(YdU s t(n2w 8)rv(proj1 M)Arg Run)as(p&Ptr&Grow&Limit&Out&Mem&G).
rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
enough(X:Ynq start t bo arr pl rows n bs cell/\YOP start bo arr pl rows n bs cell raw stable rcs s t)by exact(conj(proj1 X)(YXv _ _ _ _ _ _ _ _ _ _ _ s0 s t L St(proj2 X))).
refine(Yl2a start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t h(Yac h(n2w 8))M H _ _ _ D B _ _ Cat(proj1 St)).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- specialize(Grow Hi);lia.
- intros _;exact(Al h H).
- intros a _ _ _;exact(f_equal(fun m=>m a)Mem).
- intros name Member;rewrite G,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
Qed.
Lemma checked_ready_forward_band ready wrapper:mapped ready ->level ready ->follows_route Y9i YNd ready YU9 wrapper ->R ready ->R wrapper.
Proof.
intros M Al Route Cat;pose proof(proj1 M)as C.
destruct Route as(p&mid& [= <-] &Step&q&after& [= <-] &Entry&_& ->).
change(child_run(Seq YcvL YcvM)ready YcvM mid)in Step;inversion Step;subst.
match goal with H:evaluate(YcvL,_)=(None,_) |- _=>apply YcvN in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YO8)ready YO8 wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
all:assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity);unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>change(evaluate(Yh guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;assert(Se:R en)by(exact(band_state_frame ready en M eq_refl Cat));pose proof(alloc_band_state en fin rv M eq_refl Al Run Se)as Last;eapply(band_state_frame fin _(YI _ _ _ _ Run M));[reflexivity|exact Last]end.
Qed.
Definition ext_keeps_band s lower:=forall e fin rv,YLo s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->R s ->R fin/\level fin.
Theorem checked_prefix_band s sys lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->ext_keeps_band s lower ->reached QG.entry_call start checked s ->reached checked s unchecked sys ->lower<=clock sys ->R s ->R sys.
Proof.
intros M B U P Ext At Visit Cut Cat.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YhPx s sys Ms Visit)as(wrapper&Way&Last).
pose proof(YhQA wrapper sys(YJ _ _(proj1 Ms)_ _(YdG _ _ _ _ _ Way))Last)as Exit.
pose proof(Yay _ _ _ _ Last)as Cw.
rewrite<-forward_site_shape in Way.
change(follows_route(seq_second::binding_tail::Y9i) (Seq Qo4.fresh_tx_call YcuN)s YU9 wrapper)in Way.
destruct Way as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked s)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YNd)mid YNd z)in Binding.
pose proof(path_mapped _ _ _ _ Ms MidPath)as Mm.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
assert(FreshAt:reached QG.entry_call start Qc0.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(MidCut:lower<=clock mid).
{ pose proof(YdG _ _ _ _ _ Rest)as W.
pose proof(Yay _ _ _ _ W);pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ mid)Binding));lia. }
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Ent;destruct E as(vs&Args&Look&Tick)end.
all:pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Look)as Eq.
- discriminate Eq.
- subst.
lazymatch goal with Run:evaluate(ext,?en)=(Some(panSem.Return ?rv),?fin) |- _=>assert(EAt:reached checked s ext en)by(eapply reached_child;[exact MidPath|eapply bound_run;exact Ent]);pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Rest))as Time;change(clock wrapper<=clock fin)in Time;assert(Direct:YLo s en)by(unfold YLo;eexists mid,_,_;split;[eassumption|split;[exact Ent|reflexivity]]);destruct(Ext en fin rv Direct EAt Run ltac:(lia)Cat)as(Done&Level);pose proof(YI _ _ _ _ Run(path_mapped _ _ _ _ Ms EAt))as Mf;lazymatch type of Rest with follows_route _ _ ?ready _ _=>assert(Rc:R ready)by(exact(band_state_frame fin ready Mf eq_refl Done));assert(Mr:mapped ready)by(exact Mf);pose proof(checked_ready_forward_band ready wrapper Mr Level Rest Rc)as Wc;exact(band_state_frame wrapper sys(path_mapped _ _ _ _ Mr(YdG _ _ _ _ _ Rest))Exit Wc)end end.
Qed.
End Kept.
Theorem checked_return_band input ctxt d0 k entry t lower v bo arr pl rows n bs cell raw stable rcs s0 cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some d0 ->let start:=set_clock k d0 in phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start checked entry ->evaluate(checked,entry)=(Some(panSem.Return v),t) ->lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->ext_keeps_band start bo arr pl rows n bs cell raw stable rcs s0 entry lower -> (forall en fin rv,reached checked entry unchecked en ->evaluate(unchecked,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Ysi en bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 en ->Ysi fin bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 fin) ->Ysi entry bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 entry ->Ysi t bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 t.
Proof.
intros D start Geo Root Run Cut U P Ext Return(idx&Small&Table)C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst d0 D)|exact(YQ guestAst _ d0 D)]).
destruct(YhQ5 entry t v Run)as(w&last&Way&Body&Frame&Clock).
pose proof(YdG _ _ _ _ _ Way)as WayR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root WayR))as Mw.
destruct(YhQx w last v Mw Body)as(en&fin&rv&Local&Eval&EntryFrame&FinFrame&SameClock).
pose proof(reached_trans _ _ _ _ _ _ WayR Local)as Reach.
pose proof(evaluate_clock _ _ _ _ Eval)as Time.
assert(Ce:band_state start bo arr pl rows n bs cell raw stable rcs s0 en).
{ exact(checked_prefix_band start bo arr pl rows n bs cell raw stable rcs s0 Geo entry en lower M(Yab _ _ _ D)U P Ext Root Reach ltac:(lia)C). }
pose proof(YhQ7 input ctxt d0 k entry w last v bo arr idx lower D Root Way Body ltac:(lia)U P Table)as Ordered.
rewrite<-forward_site_shape in Way.
pose proof(YhPq input ctxt d0 k entry w lower bo arr idx D Root Way ltac:(pose proof(evaluate_clock _ _ _ _ Body);lia)U P Ordered)as Tw.
assert(Te:Ysi en bo arr cap).
{ exists idx;split;[exact Small|].
exact(Ye5m w en bo arr idx(f_equal memory EntryFrame)(f_equal globals EntryFrame) (f_equal memaddrs EntryFrame)(f_equal be EntryFrame)Tw). }
destruct(Return en fin rv Reach Eval ltac:(lia)Te Ce)as(Tf&Cf).
assert(Final:Yl t=Yl fin)by(now rewrite Frame).
split;[exact(counted_same bo arr fin t cap(f_equal memory Final)(f_equal globals Final)(f_equal memaddrs Final)(f_equal be Final)Tf)|].
exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo fin t(YI _ _ _ _ Eval(path_mapped _ _ _ _ Mw Local))Final Cf).
Qed.
Definition only_memcpy(f:mlstring):=bool_decide(f=strlit "memcpy").
Lemma memcpy_heap:forallb(entry_ok(strlit "heap_ptr")only_memcpy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_heap:keeps_key(strlit "heap_ptr")only_memcpy QaZJ.Ycwu=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma append_leaves_aligned(s t:S)ret:mapped s ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return ret),t) ->forall hp,Yn t hp ->aligned 3 hp.
Proof.
intros M Run hp Hp.
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[QaZJ.Ycws]QaZJ.Ycwu,s)=(Some(panSem.Return ret),t))in Run.
destruct(Qax.Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Payload& ->).
cbn[extra.OPT_MMAP]in Args.
destruct(eval s QaZJ.Ycws)as[size|]eqn:Sz;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
assert(Word:exists w,size=ValWord w).
{ revert Sz;unfold QaZJ.Ycws;clear;intro Sz;cbn[eval extra.OPT_MMAP]in Sz;repeat match type of Sz with context[match ?x with _=>_ end]=>destruct x;try discriminate Sz end;injection Sz as<-;eexists;reflexivity. }
destruct Word as(w& ->).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z w val(proj1 M)eq_refl Call)as(p&_&_&_&_&_&Gb)end.
set(b:=set_var(strlit "blob")val(set_locals(locals s)z))in*.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
pose proof(Yap(strlit "heap_ptr")only_memcpy memcpy_heap(QaZJ.Ycwu,b)(proj1 Mb)payload_heap _ _ Payload)as Kh.
cbn[snd]in Kh;unfold Yn in Hp.
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Kh in Hp;change(globals b)with(globals z)in Hp;rewrite Gb,FLOOKUP_UPDATE in Hp.
injection Hp as<-;exact(Qlf.Yl7 _ _).
Qed.
  Lemma guarded_append_aligned(s t:S)bo arr cap g args:mapped s ->cap<8 ->Ysi s bo arr cap ->(forall hp,Yn s hp ->aligned 3 hp) ->evaluate(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip,s)=(None,t) ->forall hp,Yn t hp ->aligned 3 hp.
Proof.
intros Ms _ _ Al Run hp Hp.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(Al hp Hp)].
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
exact(append_leaves_aligned(set_locals ls(dec_clock s))z rv Ms Body hp Hp).
Qed.
Section Walk.
Context(start:state 64 HostMemory.HostMemory)(lower:N)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis KeyLo:w2n bs+80<=w2n(YD bs).
Hypothesis BlockLow:w2n(YD bs)<=w2n bo.
Hypothesis PlBo:w2n pl+64<=w2n bo.
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
Local Abbreviation K s:=(band_state start bo arr pl rows n bs cell raw stable rcs s0 s).
Local Abbreviation counted s cap:=(Ysi s bo arr cap).
Lemma k_frame(s t:state 64 HostMemory.HostMemory):mapped s ->Yl t=Yl s ->K s ->K t.
Proof. exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo s t). Qed.
Lemma count_frame(s t:state 64 HostMemory.HostMemory)cap:Yl t=Yl s ->counted s cap ->counted t cap.
Proof. intros E;exact(counted_same bo arr s t cap(f_equal memory E)(f_equal globals E)(f_equal memaddrs E)(f_equal be E)). Qed.
  Lemma guarded_append_band(s t:state 64 HostMemory.HostMemory)cap g args:let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in mapped s ->cap<8 ->counted s cap ->(forall hp,Yn s hp ->aligned 3 hp) ->K s ->evaluate(If g call panLang.Skip,s)=(None,t) ->K t.
Proof.
intros call Ms Cap Count Al(A&St)Run.
pose proof(guarded_append_aligned s t bo arr cap g args Ms Cap Count Al Run)as AlT.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(conj A St)].
unfold call in Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(EnCount:counted en cap)by exact(counted_same bo arr s en cap eq_refl eq_refl eq_refl eq_refl Count).
assert(Bound:forall idx,YFl en bo arr idx ->w2n idx<8)by(intros idx J;pose proof(YhQu en bo arr cap idx EnCount J);lia).
pose proof(k_frame s en Ms eq_refl(conj A St))as(Aen&Sen).
pose proof(Yl2d start en z bo arr pl rows n bs cell raw stable rcs rv Ms PlBo BlockLow KeyLo Bound Al AlT Body(phase_apart start s0 en bo arr pl rows n bs cell raw stable rcs Geo Sen)Aen(proj1 Sen))as St2.
pose proof(Yj8k start en z bo arr pl rows n bs cell rv Ms PlBo BlockLow KeyLo Bound Al Body Aen)as Az.
refine(k_frame z(set_locals(locals s)z)(YI _ _ _ _ Body Ms)eq_refl(conj Az _)).
exact(YXv _ _ _ _ _ _ _ _ _ _ _ s0 en z(proj1(proj2(proj2 Geo)))Sen St2).
Qed.
Definition tail_ok cap(p:prog 64):=forall(s t:state 64 HostMemory.HostMemory)v,reached QG.entry_call start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s cap ->K s ->counted t 8/\ K t.
Lemma tail_guard cap g args q:cap<8 ->tail_ok(cap+1)q ->tail_ok cap(Seq(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaE(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q s t v eq_refl Run)as(u&First&Rest).
assert(AtG:reached QG.entry_call start(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(AtQ:reached QG.entry_call start q u)by(eapply reached_child;[exact At|apply seq_right_run;exact First]).
refine(Tail u t v AtQ Rest Cut(YhQB s u bo arr cap g args Ms Small C First) (guarded_append_band s u cap g args Ms Small C _ V First)).
exact(Yj96 start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)AtG).
Qed.
Hypothesis Checked:forall cap(s t:state 64 HostMemory.HostMemory)rv,cap<=4 ->reached QG.entry_call start checked_body s ->evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->K s ->counted t cap/\K t.
Lemma tail_checked cap k args q:cap<=4 ->tail_ok cap q ->tail_ok cap(DecCall k One(strlit "process_checked_system_transaction")args q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&rv&mid&last&Args&Look&AtC&Body&AtQ&Rest&Fr&Cl).
assert(Fn:FLOOKUP Yi(strlit "process_checked_system_transaction")=Some([(strlit "target",One)],(checked_body,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest)as Q;change(clock last<=clock mid)in Q;lia).
destruct(Checked cap _ mid rv Small AtC Body Tm(count_frame s(set_locals ls(dec_clock s))cap eq_refl C)(k_frame s(set_locals ls(dec_clock s))Ms eq_refl V))as(Cm&Vm).
pose proof(YI _ _ _ _ Body Ms)as Mm.
pose proof(Tail _ last v AtQ Rest ltac:(lia)(count_frame mid(set_var k rv(set_locals(locals s)mid))cap eq_refl Cm)(k_frame mid(set_var k rv(set_locals(locals s)mid))Mm eq_refl Vm))as Vl.
exact(conj(count_frame last t 8 Fr(proj1 Vl)) (k_frame last t(YI _ _ _ _ Rest Mm)Fr(proj2 Vl))).
Qed.
Lemma tail_return cap e:cap<=8 ->tail_ok cap(panLang.Return e).
Proof.
intros Lim s t v At Run Cut C V;split;[|exact(k_frame s t(path_mapped _ _ _ _ M At)(Yj6 _ _ _ _ Run)V)].
apply(count_frame s t 8(Yj6 _ _ _ _ Run));destruct C as(i&Hi&St);exists i;split;[lia|exact St].
Qed.
Lemma tail_requests:tail_ok 0 Ysl.
Proof.
let p:=eval vm_compute in Ysl in change Ysl with p.
repeat first[apply tail_guard;[lia|]|apply tail_checked;[lia|]|apply tail_return;lia].
Qed.
Lemma request_body_keeps_band(s t:state 64 HostMemory.HostMemory)v:reached QG.entry_call start Yg4 s ->evaluate(Yg4,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s 0 ->K s ->counted t 8/\ K t.
Proof.
intros At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Run)as(x1&z1&_&A1&E1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(x2&z2&_&A2&E2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(x3&z3&_&A3&E3& ->).
lazymatch type of A3 with reached _ _ _ ?st=>set(s1:=st)in*end.
assert(Ms1:mapped s1)by exact Ms.
assert(V1:K s1)by exact(k_frame s s1 Ms eq_refl V).
assert(C1:counted s1 0)by exact(count_frame s s1 0 eq_refl C).
destruct(Yfc _ _ _ _ _ _ _ _ _ _ A3 E3)as(vs&pc&ls&rt&value&fin&last&Args&Look&_&Body&AtQ&Rest&Fr&Cl).
change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(LsN:FLOOKUP ls(strlit "n")=Some(ValWord(n2w 8))).
{ unfold lookup_code in Look;rewrite(proj1 Ms1),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _;reflexivity|discriminate Look]. }
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?e)=_=>destruct(YdU e fin(n2w 8)value(proj1 Ms1)LsN Body)as(hp&H&Grow&Hi& -> &Mem&G)end.
pose proof V1 as((((_& (idx&Journal) &_) &_) &_) &St1).
pose proof Journal as(old&key&lg&owner&tab&Ptr&_&_&_&_&_&_&BoArr&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yn s1 hp)in H;unfold Yn in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ AtQ Rest)as(y1&w1& [= <-] &B1&F1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B1 F1)as(y2&w2& [= <-] &B2&F2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B2 F2)as(y3&w3& [= <-] &B3&F3& ->).
lazymatch type of B3 with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M B3).
assert(Inv:Yd2c s1 en hp).
{ exists hp,(n2w 0),(n2w 0),(Yac hp(n2w 8)).
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
change(evaluate(Seq QaYo.request_loop Ysl,en)=(Some(panSem.Return v),w3))in F3.
assert(Split:exists u,evaluate(QaYo.request_loop,en)=(None,u) /\evaluate(Ysl,u)=(Some(panSem.Return v),w3)).
{ rewrite evaluate_eqn in F3;cbn[evaluate_body]in F3;rewrite fix_clock_evaluate in F3.
destruct(evaluate(QaYo.request_loop,en))as[[x|]u]eqn:Loop in F3.
- pose proof(YfQ QaYo.request_loop ltac:(vm_compute;reflexivity)_ _ _ Loop)as Flow;injection F3 as -> <-;exact(False_rect _ Flow).
- exists u;exact(conj Loop F3). }
destruct Split as(u&Loop&Tail).
destruct(YhQk HostMemory.HostMemory s1 en u hp Men Inv Loop)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Loop)as(Dom&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Body)as(DomA&_&ByteA&_).
assert(AtU:reached QG.entry_call start Ysl u)by(eapply reached_child;[exact B3|apply seq_right_run;exact Loop]).
assert(DomU:memaddrs u=memaddrs s1)by exact(eq_trans Dom DomA).
assert(ByteU:be u=be s1)by exact(eq_trans Byte ByteA).
assert(Cu:counted u 0).
{ destruct C1 as(j&Small&State);exists j;split;[exact Small|].
apply(Yd2d s1 u bo arr j hp next H State Frame);[destruct Bounds;lia|exact DomU|exact ByteU]. }
destruct Frame as(Globals&Keep).
assert(Top:Yn u next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 hp)by(lazymatch type of A3 with reached _ _ ?site _=>exact(Yj96 start s1 site M Base ltac:(vm_compute;reflexivity)A3 hp H)end).
assert(Vu:K u).
{ pose proof Geo as(_&BoLo&L&_).
enough(X:Ynq start u bo arr pl rows n bs cell/\YOP start bo arr pl rows n bs cell raw stable rcs s1 u)by exact(conj(proj1 X)(YXv _ _ _ _ _ _ _ _ _ _ _ s0 s1 u L St1(proj2 X))).
refine(Yl2a start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s1 u hp next Ms1 H Top _ _ DomU ByteU _ _(proj1 V1)(proj1 St1)).
- destruct Bounds;lia.
- intros _;exact Alv.
- intros a _ Below _;exact(Keep a Below).
- intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence. }
assert(Cw:lower<=clock w3)by(change(lower<=clock z3)in Cut;rewrite Cl in Cut;exact Cut).
pose proof(tail_requests u w3 v AtU Tail Cw Cu Vu)as Vw.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M AtU))as Mw.
split;[refine(count_frame w3 _ 8 _(proj1 Vw))|refine(k_frame w3 _ Mw _(proj2 Vw))];exact Fr.
Qed.
End Walk.
Theorem request_vectors_kept input ctxt s0 k high b s t v bo arr pl rows n bs cell raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yl2P start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaO b ->reached YaO b Yg4 s ->evaluate(Yg4,s)=(Some(panSem.Return v),t) ->high+1<=clock t ->Yj s bo 64=panSem.Word(n2w 0) ->Ynq start s bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs s ->Y0J s bo arr ->Ysi t bo arr 8/\ Ynq start t bo arr pl rows n bs cell/\YOP start bo arr pl rows n bs cell raw stable rcs s t.
Proof.
intros D start U0 P0 Seeds VecAt Rb0 Path Run Cut Zero State Loop Apart.
pose proof(YwP input ctxt s0 k high D U0 P0 Seeds)as Systems.
pose proof(Yl2h input ctxt s0 k high D U0 P0 Seeds)as Vectors.
destruct VecAt as(Places&first&Rfirst&CatFirst&Praw&Pstable&Prcs).
pose proof Places as(b1&Rb&Pl&Ws&Bs&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(Yfl start b b1(proj1 M)Rb0 Rb)as<-.
pose proof(Yfl start b first(proj1 M)Rb0 Rfirst)as<-.
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Path)as At.
assert(Tb:high+1<=clock b)by(pose proof(Yay _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YnR input ctxt s0 k b(high+1)D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
pose proof(proj1(proj1 State))as Cat.
assert(Dim:w2n(YD bs)+64<=w2n bo/\w2n pl+64<=w2n bs).
{ pose proof Cat as((Bs1&_&PlB&_) & (idx&h&key&j&block&tab&_&Sk&J1&_&_&K1&K2&K3&_) &_).
destruct(request_output_ancestor start s(proj1 M)At)as(out&Out&Site).
destruct(YoU input ctxt s0 k out Yg4 s D Out Site)as(bs0&Bs0&Ad).
rewrite Bs1 in Bs0;injection Bs0 as<-;rewrite Ad in Sk;injection Sk as<-.
split;[lia|exact PlB]. }
destruct Dim as(G1&G3).
assert(Geo:phase_start start s bo arr pl rows n bs cell raw stable rcs)by exact(conj KeyLo(conj BoLo(conj Loop Apart))).
assert(Ks:band_state start bo arr pl rows n bs cell raw stable rcs s s)by exact(conj State(Yl2O _ _ _ _ _ _ _ _ _ _ _ _ Loop)).
destruct(fun Checked=>request_body_keeps_band start(high+1)bo arr pl rows n bs cell raw stable rcs s M Base KeyLo ltac:(lia)ltac:(lia)Geo Checked s t v At Run Cut(YhR8 s bo arr pl rows n bs cell(n2w 0)Cat Zero)Ks)as(Ct&St&Wt);[|exact(conj Ct(conj St Wt))].
intros cap e f rv Small AtC RunC CutC Ce Ke.
refine(checked_return_band input ctxt s0 k e f(high+1)rv bo arr pl rows n bs cell raw stable rcs s cap D Geo AtC RunC CutC U P _ _ Ce Ke).
- intros x y w Direct Visit RunX CutX(Sx&Lx).
destruct(YUI start e checked_body(proj1 M)eq_refl eq_refl AtC)as(out&Out&Site).
destruct(YhQy start e x(high+1)bo arr pl rows n bs cell M Base U P ltac:(pose proof(evaluate_clock _ _ _ _ RunX);pose proof(Yay _ _ _ _ Visit);lia)AtC Direct(proj1(proj1 Sx))Low)as(tx&lg&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj8y start e target M Base AtC Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Lown).
destruct(Yl2f input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target raw stable rcs D Out Site U P SpPl Order Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX BoLo Sx(proj1 Lx))as(Sy&Ly&Vy).
split;[|exact Ly].
exact(conj Sy(YXv _ _ _ _ _ _ _ _ _ _ _ s e y Loop Lx Vy)).
- intros q g w Vq Eq Tq Cq(Sq&Lq).
pose proof(reached_trans _ _ _ _ _ _ AtC Vq)as Rq.
destruct(Systems bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj8h input ctxt s0 k b q g w(high+1)bs pl rows n bo arr cell D U P Rb Pl Rq Eq Tq ltac:(lia)Low KeyLo Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq)))as(Sg&Gf).
split;[|split;[exact Sg|]].
+destruct Cq as(idx&Bound&Out);exists idx;split;[exact Bound|].
exact(YO7 g bo arr pl rows n bs cell idx(proj1(proj1 Sg))(eq_trans Gf(YedO q bo arr idx Out))).
+refine(YXv _ _ _ _ _ _ _ _ _ _ _ s q g Loop Lq _).
refine(Vectors bo arr pl rows n bs cell raw stable rcs b q g w Places Rb CatFirst Praw Pstable Prcs _ Eq Tq Sq(proj1 Lq)).
destruct(Y0g q g w(YJ _ _(proj1 M)_ _ Rq)Eq)as(target&Target).
destruct(Y0u input ctxt s0 k q high target D Rq Target ltac:(pose proof(evaluate_clock _ _ _ _ Eq);lia)U0 P0)as(b2&B2&Path2&_).
pose proof(Yfl start b b2(proj1 M)Rb B2)as<-;exact Path2.
Qed.
End QecA.
Module QecB.
Import Q3w Qab.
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
Import QbW Qat QT QQ QJ QG Q1U Q6v Qae Q2P Qa7 Q3w QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QbW QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QcR.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qak QcT Qac QaJ QeS Qev Qdr Qab Qdk Qdz QeO QdT QaP QT QU Qma QQ QJ QN Qaz QEx Qau Qiq Qat QG QY Qae Qai QaT QdV QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3H QagX Qc3I Qcb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QT QU QKZ QQ Qai QJ Qab QY Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac QbW.
Local Opaque evaluate guestAst.
Import QDo QQ Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae QaJ Qai Qab QQ QG QN QT Qac Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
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
Import Qah QcT QeN QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbX Qak Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qaz Qdk Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import QT QU Qah QQ QbO Qac Qai QJ QnN QY QN QG Qae QdV QcR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qaz QaN QcmM QcmK QaT Qat Qau Qha QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QbW QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP Qcb QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import QbW Qat QfA QT QU QJv QcR Qai QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QdV QUE QPq Qtm Qh6 QrH QY QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qcb Quo Qma QqC QQ Qai QJ QN Qau QG Qae Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QaP QaN QY QJ Qab QQ Qac Qak Qw9 QiG QzE.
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
Import QaN QQ QbO Qac QJ QN QG Qak Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QbW QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qah QuX Qm9 QI2 QXZ QMq Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QaJ QY QkH.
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
Import QG QN Qai QQ QaN Qb2 Qcb Qpl QcU Qak QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae QaJ Qai Qab QQ QG QN QT Qac Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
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
Import Qah QcT QeN QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbX Qak Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qaz Qdk Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QcI0 Q63 QtM Qtm Qrv QdT QeO Qcb Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QbW QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU QG Qaz QQ QY Qdk.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qev.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import QcR.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qak QcT Qac QaJ QeS Qev Qdr Qab Qdk Qdz QeO QdT QaP QT QU Qcb Qma QQ QJ QN Qaz QEx Qau Qiq Qat QG QY Qa7 Qae Qai QaT QdV QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QcqG QG QJ QN QT QU QQ Qac QY Qah Qai QcT QaJ Qak Qdz QbX QqP Qma Qcb Qvt QCW Qae QeS QwK QiG QcqB QcqC.
Import QPS QdV Qcb QCW Qvt QqP Qrv Q0r Qcq8.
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
Import Qdr QbW QqC QJ Qae QaJ Qai Qab QQ QG QN QT Qac Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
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
Import Qah QcT QeN QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbX Qak Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qaz Qdk Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU.
Import Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN ProtectedGlobal.
Import Qaz QQ QY Qdk Qah QaT QG QU Qac Qak QaX QeS QdT QeO Qab Qdz QaJ Qai QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qc3H Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X Qcb QdV QcR QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7.
Import QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QecA.
Local Opaque evaluate Yi guestAst.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Strategy opaque[Yrc sys_allowed].
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
  Lemma tail_shape:YfA=Seq YHF(Seq panLang.Skip(Seq YiG(Seq panLang.Skip(Seq YvK YuW)))).
Proof. vm_compute;reflexivity. Qed.
Definition plain_leaf(a:prog 64):bool:=match a with Assign _ _ _|panLang.Skip|panLang.Call(Some(None,None))_ _=>true|_=>false end.
  Lemma past_leaf(a b:prog 64)(s e:S):plain_leaf a=true ->lreach(Seq a b)s Yxh e ->exists w,evaluate(a,s)=(None,w) /\lreach b w Yxh e.
Proof.
intros Leaf R;destruct(QeN.lreach_seq _ _ _ _ _ R)as[(E&_)|[L|X]];[vm_compute in E;discriminate E| |exact X].
exfalso;destruct(lreach_first _ _ _ _ L)as[(E&_)|(q&t&Edge&_)].
- revert Leaf;first[rewrite E|rewrite<-E];vm_compute;discriminate.
- destruct a;try discriminate Leaf;inversion Edge;subst;cbn[plain_leaf]in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x end;discriminate Leaf.
Qed.
Import Qc3H Qc3I.
Theorem loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs cell raw stable rcs nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yl2Q start(high+1) ->Yl2P start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaO b ->reached YaO b YfA last ->Ya last(strlit "pl")pl ->FLOOKUP(globals last)YaF=Some(ValWord nib) ->FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n nib+64<=w2n pl ->Y43 start last bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs last ->Y0J last bo arr ->lreach YfA last Yxh e ->high+1<=clock e ->exists z,reached YaO b YuW z/\lreach YuW z Yxh e/\ Ysi z bo arr 8/\Ynq start z bo arr pl rows n bs cell/\YOP start bo arr pl rows n bs cell raw stable rcs last z.
Proof.
intros D start U0 P0 Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut.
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
destruct(past_leaf YHF _ _ _ ltac:(vm_compute;reflexivity)Way)as(s1&E1&W1).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W1)as(s2&E2&W2).
destruct(past_leaf YiG _ _ _ ltac:(vm_compute;reflexivity)W2)as(s3&E3&W3).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W3)as(s4&E4&W4).
destruct(past_leaf YvK _ _ _ ltac:(vm_compute;reflexivity)W4)as(z&E5&W5).
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;injection E2 as<-.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;injection E4 as<-.
assert(T1:reached YaO b(Seq panLang.Skip(Seq YiG(Seq panLang.Skip(Seq YvK YuW))))s1)by(eapply reached_child;[exact Tail|apply seq_right_run;exact E1]).
assert(T2:reached YaO b(Seq YiG(Seq panLang.Skip(Seq YvK YuW)))s1)by(eapply reached_child;[exact T1|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T3:reached YaO b(Seq panLang.Skip(Seq YvK YuW))s3)by(eapply reached_child;[exact T2|apply seq_right_run;exact E3]).
assert(T4:reached YaO b(Seq YvK YuW)s3)by(eapply reached_child;[exact T3|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T5:reached YaO b YuW z)by(eapply reached_child;[exact T4|apply seq_right_run;exact E5]).
assert(Cz:high+1<=clock z)by(pose proof(Yay _ _ _ _(Yaa _ _ _ _ W5));lia).
pose proof(evaluate_clock _ _ _ _ E5)as C5.
assert(M1:mapped s1)by exact(YI _ _ _ _ E1 Ml).
assert(M3:mapped s3)by exact(YI _ _ _ _ E3 M1).
  pose proof(Yk5H start bo arr pl rows n bs cell BoLo KeyLo last s1 Ml E1 Count)as Count1.
assert(Pl1:Ya s1(strlit "pl")pl)by(unfold Ya in*;exact(eq_trans(YeJ(strlit "pl")(YHF,last)eq_refl _ _ E1(or_introl eq_refl))Pl)).
assert(G1:exists v,s1=set_global(strlit "bal_index")v last).
{ change YHF with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in E1.
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;destruct(eval last(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in E1;[|discriminate E1].
destruct(is_valid_value _ _ _ _)in E1;[injection E1 as<-;exists v;reflexivity|discriminate E1]. }
destruct G1 as(v1&G1).
assert(Keys1:forall key,List.In key(YaF::strlit "heap_ptr"::strlit "ws"::Yaf true::Yha) ->FLOOKUP(globals s1)key=FLOOKUP(globals last)key).
{ assert(No:~List.In(strlit "bal_index")(YaF::strlit "heap_ptr"::strlit "ws"::Yaf true::Yha))by(vm_compute;intuition discriminate).
intros key In;rewrite G1;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst key;contradiction|reflexivity]. }
pose proof(Yjxu _ _ _ _ _ _ _ _ _(proj1 Count))as State0.
assert(Step1:YOP start bo arr pl rows n bs cell raw stable rcs last s1).
{ destruct(Yk5E start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp&H&Lim&_).
refine(proj2(Yl2a start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _ State0 Loop)).
- unfold Yn in*;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
pose proof(eq_trans(Keys1 _(or_introl eq_refl))Nib)as Nib1.
  assert(At3:reached QG.entry_call start YiG s1)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Rb T2)|apply seq_left_run]).
assert(ArrLo:w2n bs+80<=w2n arr).
{ pose proof(proj1(proj1 State0))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia. }
destruct(Yj9I start s1 bo arr pl rows n bs cell ArrLo(Yjxu _ _ _ _ _ _ _ _ _(proj1 Count1)))as(_&Cat48&Cat56).
destruct(Yjz8 input ctxt s0 k s1 s3(high+1)bo arr pl rows n bs cell nib D U P At3 E3 ltac:(lia)Pl1 Sw Low Nib1 Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56(proj1 Count1))as(Q3&Z3&_).
assert(Count3:Y43 start s3 bo arr pl rows n bs cell)by exact(conj Q3(eq_trans Z3(proj2 Count1))).
pose proof(Withdraw bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 Nib0 NibC NibPl Count1 Count3(proj1 Step1))as Step3.
pose proof(YXv _ _ _ _ _ _ _ _ _ _ _ last s1 s3 Loop Step1 Step3)as Upto3.
pose proof(Yjxu _ _ _ _ _ _ _ _ _ Q3)as State3.
  assert(Pos:clock s3<>0)by exact(Ykw _ _ _ _ E5).
pose proof E5 as Run5.
destruct(YbM _ _ _ _ _ Run5 Logic.I)as(vs&pc&ls&rt&v&y&Vals&Look&Body&_&Ez).
assert(Fn:exists ps rt0,FLOOKUP Yi(strlit "process_general_purpose_requests")=Some(ps,(Yg4,rt0)))by(vm_compute;do 2 eexists;reflexivity).
destruct Fn as(ps&rt0&Fn);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M3)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s3))in*.
assert(Path:reached YaO b Yg4 en).
{ eapply reached_child;[eapply reached_child;[exact T4|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look Pos)). }
destruct(Yl2b start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s3 en M3 eq_refl State3(proj1 Step3))as(StateE&StepE).
pose proof(YXv _ _ _ _ _ _ _ _ _ _ _ last s3 en Loop Upto3 StepE)as UptoE.
assert(ApartE:Y0J en bo arr).
{ exact(phase_apart start last en bo arr pl rows n bs cell raw stable rcs(conj KeyLo(conj BoLo(conj Loop Apart)))UptoE). }
assert(Cy:high+1<=clock y)by(rewrite Ez in Cz;exact Cz).
destruct(request_vectors_kept input ctxt s0 k high b en y v bo arr pl rows n bs cell raw stable rcs D U0 P0 Seeds VecAt Rb Path Body Cy(proj2 Count3)StateE(proj1 StepE)ApartE)as(CountY&StateY&StepY).
pose proof(YXv _ _ _ _ _ _ _ _ _ _ _ last en y Loop UptoE StepY)as UptoY.
assert(My:mapped y)by exact(YI _ _ _ _ Body M3).
destruct(Yl2b start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo y z My ltac:(rewrite Ez;reflexivity)StateY(proj1 StepY))as(StateZ&StepZ).
exists z;split;[exact T5|split;[exact W5|split;[rewrite Ez;exact(Qc3I.counted_same bo arr y _ 8 eq_refl eq_refl eq_refl eq_refl CountY)|split;[exact StateZ|]]]].
exact(YXv _ _ _ _ _ _ _ _ _ _ _ last y z Loop UptoY StepZ).
Qed.
End QecB.
Module QecC.
Import Q3w Qab.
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
Import Qat QT Qag QQ QJ QG Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf QZ Qaa.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN QeZ Qc4 Qdl ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag Qan Qma QQ QJ QN QEx Qau Qiq QZ Qaa Qat QG QY Qae Qai QaT Qav Qad QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QZ QT Qag Qav Qan Qaa QKZ QQ Qai QJ Qab QY Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac.
Local Opaque evaluate guestAst.
Import QDo QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa QaJ Qai Qab Qan QQ QG QN QT Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QR4 QeN QJ SiteTracker QG QQ QN QT QY Qai Qb6 Qad Qae.
Import QZ Qan Qgs Qag Qaa QbX Qac Qdl Qc4 Qgv QaN Qab QdL QWS Qav QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import QZ QT Qag Qan Qah QQ QbO Qac Qai QJ QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Qat Qau Qha Qad QjQ QccS Qab QZQ Qav.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso Q6d Qcs7 QaT Qan Qcs3 Qcs6 QTP QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qac QDb QTu Qaa QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT Qan QJv Qai QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj Qae QIH QJd Qav QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH Qag QY QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qan Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag Qan Quo Qma QqC QQ Qai QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QZ QaP QaN QY QJ Qab QQ Qac Qad Qw9 QiG QzE.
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
Import QZ QaN QQ QbO Qac QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qah QuX Qm9 QI2 QXZ QMq Qag Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qgs Qaa Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QaJ QY QkH.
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
Import QG QN Qai QQ QZ QaN Qb2 Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa QaJ Qai Qab Qan QQ QG QN QT Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QR4 QeN QJ SiteTracker QG QQ QN QT QY Qai Qb6 Qad Qae.
Import QZ Qan Qgs Qag Qaa QbX Qac Qdl Qc4 Qgv QaN Qab QdL QWS Qav QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QcI0 Q63 QtM Qtm Qrv QdT QeO Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN QeZ Qc4 Qdl ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QZ Qan Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag Qan Qma QQ QJ QN QEx Qau Qiq QZ Qaa Qat QG QY Qa7 Qae Qai QaT Qav Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QQ Qac QY Qah Qai QaJ Qdz QbX QqP Qma Qvt QCW QZ Qae Qad QeS Qav QwK QiG QcqB QcqC.
Import QPS QCW Qvt QqP Qrv Q0r Qcq8.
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
Import Qdr QqC QJ Qae Qaa QaJ Qai Qab Qan QQ QG QN QT Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QR4 QeN QJ SiteTracker QG QQ QN QT QY Qai Qb6 Qad Qae.
Import QZ Qan Qgs Qag Qaa QbX Qac Qdl Qc4 Qgv QaN Qab QdL QWS Qav QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU.
Import Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN QeZ Qag Qdl ProtectedGlobal Qav.
Import QQ QY Qad Qah QaT QG Qaa Qac QaX QeS QdT QeO Qab Qdz QaJ Qai QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qan QZ Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF Qgs QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7.
Import QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QecB.
Local Opaque evaluate Yi guestAst.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Import QR4 Qhf Qss Qpc QdL Qb6.
Import QdSh QdSi Qav Qdl QeZ Qc4.
  Definition bloom_binding(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "bloom")|_=>false end.
Example bloom_binding_writers:forallb(YaG bloom_binding Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tail_floor:YDZ YfA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlvO input ctxt s0 k high b last e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yl2Q start(high+1) ->Yg3 start -> (forall b,reached QG.entry_call start YaO b ->YlG YaO b(Yjb start)Y8b) -> (forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdPl start entry) ->Yl2n start ->Yl2m start(high+1) ->reached QG.entry_call start YaO b ->reached YaO b YfA last ->lreach YfA last Yxh e ->high+1<=clock e ->exists bo idx he,reached QG.entry_call start Yxh e/\Yn e he/\w2n he<=w2n Yy/\ FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\ w2n bo+88<=w2n he/\ w2n idx<=8/\ Yj e bo 64=panSem.Word idx/\ w2n YG<=w2n bo/\ Y0t start(bo+n2w 64)%w.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(Yay _ _ _ _(Yaa _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&VecAt&Pl&Nib&Nib0&NibC&NibPl&Count&Loop&Apart&Rows).
destruct(loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut)as(z&Rz&Wz&Small&Req&Step).
pose proof Step as(Lz&Kz).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl&Hl&Raw&RawLo& ((V0&V8&V16) &Pos&Fit&Room&Lim) &Each).
assert(Hz:exists hz,Yn z hz).
{ destruct(Yl2W _ _ _ _ _ _ _ _ _ _ _ z Lz)as(? & ? & ? & ? & ? & ? &h&Hh&_);exists h;exact Hh. }
destruct Hz as(hz&Hz).
destruct(Yl2y input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Wz)as(Ae& (he&He&Hze&Le) &Rec&Area).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yy).
{ refine(YpF bloom_binding YfA last e Yxh(w2n hl)bloom_binding_writers(proj1 Ml)tail_floor _(Yaa _ _ _ _ Way)_).
- exists hl;split;[exact Hl|lia].
- vm_compute;reflexivity. }
destruct Floor as(h1&H1&Lo&_);unfold Yn in He;rewrite He in H1;injection H1 as<-.
assert(BoL:FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n arr).
{ destruct Loop as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_& (_& (idx&hj&kj&lj&bj&tj&_&_&_&_&_&_&_&Gj& (B&_) &_) &_) &_) &_) &_);exact(conj B Gj). }
destruct BoL as(BoL&BoArr).
destruct Small as(idx&Bound&hp&buf&bs1&tab&PhRay&_&_&FitBo& (_&_& (ptr&Hptr&Lptr&_) &Fields) &_).
unfold Yn in Hz;rewrite Hz in Hptr;injection Hptr as<-.
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_&_&Cell).
exists bo,idx,he;split;[exact Ae|split;[exact He|split;[exact Le|split]]].
{ rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)YfA last Yxh e(proj1 Ml)ltac:(vm_compute;reflexivity)(Yaa _ _ _ _ Way)));exact BoL. }
split;[lia|split;[exact Bound|]].
split.
{ unfold Yj in*;rewrite Rec;[exact Cell| |];rewrite Yo by(pose proof(w2n_lt arr);lia);lia. }
destruct(proj1 VecAt)as(b1&_&_&_&_&Sw&Low&_&_&BoLo).
assert(KeyNow:FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs)).
{ destruct Lz as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_&Cat&_) &_) &_);exact(proj1(proj1 Cat)). }
split;[lia|].
refine(Yl2x input ctxt s0 k z bs _ D(reached_trans _ _ _ _ _ _ Rb Rz)KeyNow _).
rewrite Yo by(pose proof(w2n_lt arr);lia);lia.
Qed.
End QecC.
Module QecD.
Import Q3w Qab.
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
Import Qat QT QQ QJ QG Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX Qax QgU Qit Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah Qaw.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QeS Qev Qdr Qab Qdz QeO QdT QaP QT QU Qan Qma QQ QJ QN QEx Qau Qiq Qat QG QY Qae QaT Qad QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QT QU Qan QKZ QQ QJ Qab QY Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac.
Local Opaque evaluate guestAst.
Import QDo QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaw Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QR4 QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qb6 Qad Qae Qax.
Import Qan QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Ql9 Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA QgW Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import QT QU Qan Qah QQ QbO Qac QJ QnN QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Ql9 Qat Qau Qha Qad QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso Q6d Qcs7 QaT Qan Qcs3 Qcs6 QTP Qcmt Qciu Qcms Qcmu Qns Qmi Qac QDb QTu QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import Qat QfA QT QU Qan QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH QY QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qan Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qan Quo Qma QqC QQ QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QaP QaN QY QJ Qab QQ Qac Qad Qw9 QiG QzE.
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
Import QaN QQ QbO Qac QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QI2 QXZ QMq Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QY QkH.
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
Import QG QN QQ QaN Qb2 Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaw Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QR4 QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qb6 Qad Qae Qax.
Import Qan QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Ql9 Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA QgW Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QcI0 Q63 QtM Qtm Qrv QdT QeO Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX Qax QgU Qit Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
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
Import Qaw Qan Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QeS Qev Qdr Qab Qdz QeO QdT QaP QT QU Qan Qma QQ QJ QN QEx Qau Qiq Qat QG QY Qa7 Qae QaT Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QU QQ Qac QY Qaw Qah Qdz QbX QqP Qma Qvt QCW Qae Qad QeS QwK QiG QcqB QcqC.
Import QPS QCW Qvt QqP Qrv Q0r Qcq8.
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
Import Qdr QqC QJ Qae Qaw Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QR4 QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qb6 Qad Qae Qax.
Import Qan QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Ql9 Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA QgW Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU.
Import Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN ProtectedGlobal.
Import QQ QY Qad Qah QaT QG Qaw QU Qax Qac QaX QeS QdT QeO Qab Qdz QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qan Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7.
Import QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QdSg.
Local Opaque evaluate Yi guestAst.
Import Qax.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Import QagH QR4 Qss Qb6.
Import QdSh QdSi Qc4.
Import Parameters.
Import QdSj Qec2 QagU QagH QdSi QcL.
Lemma YlvP key size q(s e:S)hp:w2n(n2w size:word 64)=size ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->lreach(YdRZ key size q)s Y9f e ->exists u,lreach(YdRZ key size q)s q u/\lreach q u Y9f e/\mapped u/\Ya u(strlit key)hp/\ memory u=memory s/\Yn u(Yac hp(n2w size)) /\ w2n hp+size<=w2n(Yac hp(n2w size)) /\w2n(Yac hp(n2w size))<=w2n Yy.
Proof.
intros Off M Hp Cap Path;pose proof(proj1 M)as C.
destruct(Qkz.Yf9 _ _ _ _ _ _ _ _ Path)as[(Bad&_)|(body&ls&rt&val&z&Entry&Run&Shape&Srt&Rest)];[discriminate Bad|].
assert(A:extra.OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
destruct(Yor s _ _ _ _ _ _ _ _ _ C Yex Entry A)as(-> & ->).
pose proof(YI _ _ _ _ Run M)as Mz.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdU en z _ val C eq_refl Run)as(ptr&P&Space&Limit& -> &Mem&G)end.
change(Yn s ptr)in P;unfold Yn in Hp,P;rewrite Hp in P;injection P as<-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|exact Shape|exact Srt]]|].
split;[exact Rest|split;[exact Mz|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|split;[specialize(Space Cap);rewrite Off in Space;exact Space|exact Limit]]]]]].
unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YlvQ:=match Qag7.withdrawal_root_allocation with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition wa:exp 64:=Var Global(strlit "wd_rlp_slices").
Definition wb:exp 64:=panLang.Load One(Op asm.Add[loc "pl";Const(n2w 56)]).
Definition trie:=YdRa[wa;wb;loc "wroot"].
Lemma YlvR:Qag7.withdrawal_root_allocation=YdRZ "wroot" 32(Seq trie(YdRZ "rqh" 32(Seq Y9f YlvQ))).
Proof. vm_compute;reflexivity. Qed.
Definition seek:=Qkz.hasc(strlit "compute_requests_hash").
Lemma YlvS a b(s e:S):seek a=false ->lreach(Seq a b)s Y9f e ->exists w,evaluate(a,s)=(None,w) /\ lreach b w Y9f e.
Proof.
intros Off Path;destruct(QeN.lreach_seq _ _ _ _ _ Path)as[(Eq&_)|[L|X]];[discriminate Eq| |exact X].
exfalso;unfold seek in Off;rewrite(Qkz.YeNo(strlit "compute_requests_hash")_ _ _ _ L ltac:(vm_compute;reflexivity))in Off;discriminate.
Qed.
Lemma YlvT(s e:S):lreach(Seq Y9f YlvQ)s Y9f e ->e=s.
Proof.
intro Path;destruct(QeN.lreach_seq _ _ _ _ _ Path)as[(Eq&_)|[L|(w&_&R)]];[discriminate Eq| |].
- destruct(lreach_first _ _ _ _ L)as[(_&A)|(q&t&Edge&_)];[congruence|inversion Edge].
- pose proof(Qkz.YeNo(strlit "compute_requests_hash")_ _ _ _ R ltac:(vm_compute;reflexivity))as Bad;vm_compute in Bad;discriminate.
Qed.
Lemma YlvU:floor_ok YvU=true.
Proof. vm_compute;reflexivity. Qed.
Import QagU QagH QdSi QcL QdSj Qec2.
Theorem YlvV input ctxt s0 k(s e:S)hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg3 start -> (forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdPl start entry) ->reached QG.entry_call start Yxh s ->lreach Yxh s Y9f e ->Yn s hp ->w2n hp<=w2n Yy ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->Y0t start a ->memory e a=memory s a.
Proof.
intros D start Pairs Inputs At Path H Cap Low High Key.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct final_execution_builder_shapes as(_&_&Shape).
rewrite Shape in At,Path.
destruct(YlvP "bloom" 256 _ s e hp eq_refl Ms H Cap Path)as(u&U&Wu&Mu&Out&Mem&Hu&Du&Lu).
destruct(YlvS YvU _ _ _ eq_refl Wu)as(z&Bloom&Wz).
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ U))as Au.
assert(B:reached QG.entry_call start YvU u)by(eapply reached_child;[exact Au|apply seq_left_run]).
set(F:=Yl2w(fun x=>x=a)(memory s)).
assert(Phys:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(HeldZ:holds F(memory z)).
{ refine(YdSU start u z(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))hp(Yac hp(n2w 256))F M Base B Out Hu Lu ltac:(lia)_ _ Bloom).
- intros x Cx;change(x=a)in Cx;subst x;lia.
- rewrite Mem;intros x _;reflexivity. }
assert(Az:reached QG.entry_call start Qag7.withdrawal_root_allocation z)by(eapply reached_child;[exact Au|apply seq_right_run;exact Bloom]).
pose proof(YI _ _ _ _ Bloom Mu)as Mz.
assert(HU:has_heap u)by(exists 0,(Yac hp(n2w 256));split;[exact Hu|lia]).
destruct(YeC YvU u z None YlvU Mu HU Bloom eq_refl)as(R&l&hz&Hz&_&Lz).
rewrite(Yv7 u _ Hu Lu),(Yv7 z _ Hz Lz)in R.
rewrite YlvR in Az,Wz.
destruct(YlvP "wroot" 32 _ z e hz eq_refl Mz Hz Lz Wz)as(w&Pw&Ww&Mw&Ow&Memw&Hw&Dw&Lw).
destruct(YlvS trie _ _ _ eq_refl Ww)as(t&Build&Wt).
pose proof(reached_trans _ _ _ _ _ _ Az(Yaa _ _ _ _ Pw))as Aw.
assert(Ac:reached QG.entry_call start trie w)by(eapply reached_child;[exact Aw|apply seq_left_run]).
destruct(YdRv input ctxt s0 k w t wa wb(strlit "wroot")hz(Yac hz(n2w 32))F D Pairs Ac)as(Ht&Pt).
- intros ls Enter;apply Inputs;eapply reached_child;[exact Ac|apply called_run with(rt:=One);exact Enter].
- exact Ow.
- exact Hw.
- pose proof(w2n_lt(Yac hz(n2w 32)));lia.
- intros x Cx;change(x=a)in Cx;subst x;split;[exact Low|split;[lia|split;[exact Key|left;lia]]].
- rewrite Memw;exact HeldZ.
- exact Build.
- destruct(YlvP "rqh" 32 _ t e(Yac hz(n2w 32))eq_refl(YI _ _ _ _ Build Mw)Pt Lw Wt)as(y&_&Wy&_&_&Memy&_).
rewrite(YlvT _ _ Wy),Memy;exact(Ht a eq_refl).
Qed.
End QecD.
Module QecE.
Import Q3w Qab.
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
Import Qat QT Qag QQ QJ QG Q1U Q6v Q2P Qa7 Q3w QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf QZ Qaa.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah Qaw.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag Qma QQ QJ QN QEx Qau Qiq QZ Qaa Qat QG QaT QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QZ QT Qag Qaa QKZ QQ QJ Qab Qau QG Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac.
Local Opaque evaluate guestAst.
Import QDo QQ Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qaa Qaw QaJ Qab QQ QG QN QT Qac Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QeN QJ SiteTracker QG QQ QN QT Qaw QcH Qb6.
Import QZ Qgs Qag Qaa QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Ql9 Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA QgW Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import QZ QT Qag Qah QQ QbO Qac QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Ql9 Qat Qau Qha QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qac QDb QTu Qaa QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH Qag QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag Quo Qma QqC QQ QJ QN Qau QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QZ QaP QaN QJ Qab QQ Qac Qw9 QiG QzE.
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
Import QZ QaN QQ QbO Qac QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QI2 QXZ QMq Qag Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qgs Qaa Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QbV QaJ QkH.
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
Import QG QN QQ QZ QaN Qb2 Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qaa Qaw QaJ Qab QQ QG QN QT Qac Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QeN QJ SiteTracker QG QQ QN QT Qaw QcH Qb6.
Import QZ Qgs Qag Qaa QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Ql9 Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA QgW Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ QbV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QbV QcI0 Q63 QtM Qtm Qrv QdT QeO Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag QG QQ.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag Qma QQ QJ QN QEx Qau Qiq QZ Qaa Qat QG Qa7 QaT QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QQ Qac Qaw Qah QaJ Qdz QbX QqP Qma Qvt QCW QZ QeS QwK QiG QcqB QcqC.
Import QPS QCW Qvt QqP Qrv Q0r Qcq8.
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
Import Qdr QqC QJ Qaa Qaw QaJ Qab QQ QG QN QT Qac Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QeN QJ SiteTracker QG QQ QN QT Qaw QcH Qb6.
Import QZ Qgs Qag Qaa QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Ql9 Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA QgW Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU.
Import Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN Qag ProtectedGlobal.
Import QQ Qah QaT QG Qaw Qaa Qac QaX QeS QdT QeO Qab Qdz QaJ QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W QZ Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF Qgs QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7.
Import QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QdSg.
Local Opaque evaluate Yi guestAst.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Import Qafa Qss Qb6.
Import QdSh QdSi Qc4.
Import QEb.
Import Qgp QaR Qcw Qao Qbr QaX.
Import Qqm Qab.
Import QaMx Qaw QcH Qa5.
Import QfP QaI Qer Qa3 QQ QG QT QN QJ Qah Qg1 Qb6 Qmo Qb2.
Import QC5 QahF Qafa.
Import QcO QzR Qfe Qgr IRBackCapBuilderShift QaJ SiteTracker Qahk QdSj.
Import QcrH Qcr6 Qcr5 QdOy QdSk QdSr QdSw QdSx QaA.
Local Opaque evaluate Yi guestAst source_work.
Import QdSy Qec2 Qec4 QecC QecD QdT0.
Theorem YlvW d:2<=d ->covered_exit_facts_late d ->Yjq Y9f Ylv9.
Proof.
intros Two Exits;refine(YkjK d _ _ _).
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YkKl(Yae _ _ YeR Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdXm start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(YdyI input ctxt s0 k D Roots Next)as Records.
destruct(YhrV input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7p start).
{ apply(YdVt input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdXj input ctxt s0 k D Sites Entries)as Inputs.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Ylv6 start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkjL d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(Yay _ _ _ _(Yaa _ _ _ _ Rest))as Z;lia. }
destruct(YlvO input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl3K input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl3N start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B) (Exit Late)Rb Tail Way Ce)as(bo&idx&he&Ae&He&Le&Bo&Bound&Small&Cell&Low&Key).
assert(Bs:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo)).
{ pose proof(path_mapped _ _ _ _ M Ae)as Me.
rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)Yxh e Y9f s(proj1 Me)ltac:(vm_compute;reflexivity)(Yaa _ _ _ _ Rest)));exact Bo. }
refine(hash_entry s bo idx Ms Bs _ Small r t j E Ok W).
unfold Yj in*;refine(eq_trans(YlvV input ctxt s0 k e s he(bo+n2w 64)%w D Sites Inputs Ae Rest He Le _ _ Key)Cell);rewrite Yo by(pose proof(w2n_lt he);lia);lia.
Qed.
End QecE.
Module QecF.
Import Q3w Qab.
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
Import Qat QT QQ QJ QG Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX Qax QgU Qit Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QaY Qah Qaw.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT QU Qan Qma QQ QJ QN QEx Qau Qiq Qat QG Qae QaT Qad QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QT QU Qan QKZ QaY QQ QJ Qab Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac.
Local Opaque evaluate guestAst.
Import QDo QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaw QaJ Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QeN QJ SiteTracker QU QG QQ QN QT Qaw QcH Qb6 Qad Qae Qax.
Import Qan QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import QT QU Qan Qah QQ QbO Qac QJ QnN QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Qat Qau Qha Qad QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso Q6d Qcs7 QaT Qan Qcs3 Qcs6 QTP QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qac QDb QTu QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import Qat QfA QT QU Qan QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qan Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qan Quo Qma QqC QQ QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QaP QaN QJ Qab QQ Qac Qad Qw9 QiG QzE.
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
Import QaN QQ QbO Qac QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QI2 QXZ QMq Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QbV QaJ QkH.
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
Import QG QN QQ QaN Qb2 Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaw QaJ Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QeN QJ SiteTracker QU QG QQ QN QT Qaw QcH Qb6 Qad Qae Qax.
Import Qan QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ QbV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QbV QcI0 Q63 QtM Qtm Qrv QdT QeO Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX Qax QgU Qit Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU QG QQ QaY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw Qan Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT QU Qan Qma QQ QJ QN QEx Qau Qiq Qat QG Qa7 Qae QaT Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QU QQ Qac Qaw Qah QaJ Qdz QbX QqP Qma Qvt QCW Qae Qad QeS QwK QiG QcqB QcqC.
Import QPS QCW Qvt QqP Qrv Q0r Qcq8.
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
Import Qdr QqC QJ Qae Qaw QaJ Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QeN QJ SiteTracker QU QG QQ QN QT Qaw QcH Qb6 Qad Qae Qax.
Import Qan QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU.
Import Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN ProtectedGlobal.
Import QQ Qad Qah QaT QG Qaw QU Qax Qac QaX QeS QdT QeO Qab Qdz QaJ QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qan Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X QaY QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7.
Import QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QdSg.
Local Opaque evaluate Yi guestAst.
Import Qax.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Import Qafa Qss Qb6.
Import QdSh QdSi Qc4.
Import QEb.
Import Qgp QaR Qcw Qao Qbr QaX.
Import Qqm QU Qab.
Import QaMx Qaw QcH Qa5.
Import QfP QaI Qer Qa3 QQ QG QT QN QJ Qah Qg1 Qb6 Qmo Qb2.
Import QC5 QahF Qafa.
Import QcN QcO QzR Qfe Qgr IRBackCapBuilderShift QaJ SiteTracker Qahk QagT QdSj QdzJ.
Import QcrH Qcr6 Qcr5 QdOy QdSk QdSr QdSw QdSx QaA Qap.
Local Opaque evaluate Yi guestAst source_work.
  Import Qea0.
Definition bloom_price:N:=180000000000000000000.
Lemma bloom_lookup:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YCI(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma no_bloom_body f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->YCI p=false.
Proof.
intro D;unfold Yi in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yi.
  Definition at_call(s:S)(p:prog 64)(u:S):=(p=YvU/\u=s) \/exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt/\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YF YvU+bloom_price.
Lemma call_quote:Qbe.normal_quote_using(fun _ _=>None)bloom_only YvU=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S): (forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qb5.Ybr s YvU bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN4(at_call s)YCI _(fun _ _=>None)bloom_only _ YvU bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold YvU,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
pose proof(no_bloom_body f ps YvU sh D)as X;clear -X;vm_compute in X;discriminate X.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as<-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YCI p))(Qch.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order(t:S)raw safe:Yl2k t raw safe ->Yl34 t raw safe.
Proof.
intros(A&B&C&R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
  Theorem bloom_call_entry(start e s:S)he bo raw data m cap:mapped start ->base_addr start=n2w 2701131776 ->reached QG.entry_call start Yxh e ->reached QG.entry_call start YvU s ->Yn e he ->w2n he<=w2n Yy ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->m<=8388608 ->Yl2i e bo raw data m cap ->lreach Yxh e YvU s ->Qb5.Ybr s YvU bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Small Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdST start s YvU M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(QeN.Yl2 _ _ _ _ _ _ _ _ R)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w 256)val(proj1 Me)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn e p)in Hp;unfold Yn in He,Hp;rewrite He in Hp;injection Hp as<-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in*end.
assert(Sb:s=b).
{ destruct(QeN.lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(w&_&Right)]];[discriminate Bad| |].
- destruct(QeN.lreach_first _ _ _ _ Left)as[(_&E)|(q&u&E&_)];[exact E|inversion E].
- exfalso;pose proof(Qch.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in*;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e|+(strlit "heap_ptr",ValWord(Yac he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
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
match goal with|- Qb5.Ybr ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yn entry(Yac he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yac he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YM7 entry(Yac he(n2w 256))he Yc2 Yc1 YG).
{ unfold YM7;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(Yl2l e entry bo raw data m cap he He Rows(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count&_&Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
destruct Rows as(h&_&_&Front& (_&_&Fits&Low&High&Top) &_).
change(w2n Yy)with 2952790016 in Top.
change(w2n YG)with 2701132496 in Front;lia.
Qed.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YgB d s0 k ->YlqV(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->Yjq YvU bloom_call_price.
Proof.
intros Two Exits;refine(YkjK d _ _ _).
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YkKl(Yae _ _ YeR Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdXm start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(YdyI input ctxt s0 k D Roots Next)as Records.
destruct(YhrV input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7p start).
{ apply(YdVt input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdXj input ctxt s0 k D Sites Entries)as Inputs.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl33 start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkjL d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(Yay _ _ _ _(Yaa _ _ _ _ Rest))as Z;lia. }
destruct(YlqW input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl3K input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl3N start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B) (Exit Late)Rb Tail Way Ce)as(bo&raw&data&m&cap&he&Ae&He&Le&Bo&Small&Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Small Rows Rest r t j E Ok W).
Qed.
End QecF.
Module QecG.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbQ QbX Qsl QJ QtU Qjf Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QdSi.
  Import Qdw2 QdsX QdzB Qebw Qec8.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Definition YlvJ:N:=Eval vm_compute in match marked_open YlvI(fun _ _=>None)known_symbol YGp with Some(n,_)=>n|None=>0 end.
Print YlvJ.
Lemma YlvX:marked_open YlvI(fun _ _=>None)known_symbol YGp=Some(YlvJ,final_sites).
Proof. vm_compute;reflexivity. Qed.
Theorem YlvK cost:region_quote YlvI silent(known_env cost)YGp=Some(open_value cost(YlvJ,final_sites)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ YlvX).
- intros g b t H;discriminate H.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply YamG].
Qed.
End QecG.
Module QecH.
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
Import QN QT QQ QaP Qad Qae QJ QY QG QaT Qke QbX Qac Qas QdJS QaEw QhS QaA Qap Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJT Qebb QDM Qebc.
Definition row_bytes:=28368.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YdM st ->evaluate(YdM,st)=(None,u) ->sourceBase<=YSB st/\YSB st+row_bytes<=YSB u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVF start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yn st h)in Ph.
destruct(YaD YF YdM st)as(k&W).
destruct(Yahi st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yn decode h)by(unfold Yn;rewrite G1;exact Ph).
assert(Pd:YaH decode h fp sp)by(unfold YaH;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Ycpo decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)as(h1& (H1&_) &_&Grow1&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(YkV5 start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yn entry h2)in X;unfold Yn in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yn u h3)by(unfold Yn;rewrite G3;exact H3).
rewrite(YkVI _ _ Ph),(YkVI _ _ Hu);split;[exact Low|change(w2n h1+27968<=w2n h3<=w2n Yy)in Grow3;unfold row_bytes;lia].
Qed.
  Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(YSB s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YSB s ->YSB s+row_bytes<=YSB u<=w2n Yy ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YSB u)1 28368)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End QecH.
Module QecI.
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
Import QT Qap QQ QN QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QCJ.
Import QaS Qfa QJ Qe3 Qap QaO QhC QaR Qo8 Qc6 Qcg QbH Qav Qfm.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
  Definition resumes(r:option(panSem.result 64)):bool:=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>false|_=>true end.
Definition has_heap {F} (s:state 64 F):=exists low,YaK low(globals s).
Definition floor_ok(p:prog 64):bool:=check_marks[]p&&Yg2 p&&excludes_site YmN YmT p.
Import QcL.
Section VariableRounds.
Context {F:Type}.
Variable C:N.
Theorem YlvY root(start:state 64 F)g body(inv:state 64 F ->N ->Prop): (forall s n v r u,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->exists price,Yeh C(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ YF(While g body)+price+m<=n|_=>price<=n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->Yeh C s(While g body) (YF(While g body)+n).
Proof.
intros step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(step _ _ _ _ _ Re M H I G Nz ltac:(lia)B nt)as(price&Pay&next).
destruct(YaD YF body(dec_clock s))as[j J].
destruct(Pay _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct next as(m&smaller&next&cost);destruct(YaD YF(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End VariableRounds.
End QecI.
Module QecJ.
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
Import QN QT QU QQ QaP Qad QJ QG QaT Qke QbX Qac QaEw QhS QaA Qap Qab Qai.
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
Import QN QT QG QQ QJ Qai Qe7 QiW QfA Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qe7 QiW QfA QX9 QdJ8 QdJ9 Qgr QaR QbY QdJT Qc6 QcL.
Open Scope N_scope.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qebg QdJT Qebc QecH.
Definition env:=state 64 HostMemory.HostMemory.
Import QFW QaR QcZ.
Local Opaque evaluate.
Lemma YlvZ(start s t:env)ds js:mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->block_transactions s t ds js ->reached QG.entry_call start Yen s ->N.of_nat(List.length ds)+heap_rank t<=heap_rank s.
Proof.
intros M B U P Trace;induction Trace;intro At.
- cbn[List.length N.of_nat];lia.
- unfold Yan in H.
destruct(eval s tx_guard)as[[[w]| | ]|]eqn:G;try discriminate H.
apply Bool.andb_true_iff in H as[Nz Tick].
apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(Ne:w<>n2w 0)by(intro Eq;subst w;discriminate Nz).
assert(Row:reached QG.entry_call start YdM(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
assert(Next:reached QG.entry_call start Yen u).
{ eapply reached_child;[exact At|eapply while_next_run with(w:=w)(r:=None);[exact G|exact Ne|lia|exact H0|left;reflexivity]]. }
destruct(iteration_grows start(dec_clock s)u M B U P Row H0)as(Lo&Up).
pose proof(heap_rank_step s u Lo Up).
specialize(IHTrace Next);cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Theorem Ylva input ctxt s0 k s t n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yen s ->evaluate(Yen,s)=(None,t) ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "ntx")n ->Ye6 n - Ye6(n2w 0)<=8279.
Proof.
intros D start M Base U P At Run I Ntx.
destruct(YaD YF Yen s)as[j Work].
destruct(proj2(Yahk s t None j(proj1(path_mapped _ _ _ _ M At))Run Work)eq_refl)as(ds&js&Trace&_).
rewrite<-(Ycol _ _ _ _ _ _ Trace I Ntx).
pose proof(YlvZ _ _ _ _ _ M Base U P Trace At)as Bound.
destruct(YluY input ctxt s0 k s D M U P At)as(hp&Ph&Low&High).
assert(Cap:heap_rank s<=8279).
{ unfold heap_rank,row_bytes;rewrite(YkVI s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
lia.
Qed.
End QecJ.
Module QecK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaga QJ SiteTracker QG Qah QQ Qb6 QcH QU Qaw QT QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import lemmas.
Import finite_map.
Import panLang.
Import QecJ QaXN QoC QbX QcZ QaO.
Theorem Ylvb input ctxt s0 k init last w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg3 start ->reached QG.entry_call start(Seq Yen YfA)init ->evaluate(Yen,init)=(None,last) ->Ya last(strlit "ntx")w ->w2n w<=8279.
Proof.
intros D start Sites At Run End.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ygb start M(Yab _ _ _ D)(Ygc _(proj1 M)Sites))as[Pr Sv].
destruct(Ycox start init M At)as(u&Pub&_&Eq).
assert(Ntx:Ya init(strlit "ntx")w).
{ unfold Ya in End;rewrite(Ybf(strlit "ntx")Yen eq_refl init last None Run I)in End;exact End. }
assert(N:Ya u(strlit "ntx")w)by(unfold Ya;rewrite<-Eq;exact Ntx).
pose proof(Ycop start init M At)as First.
assert(Head:reached QG.entry_call start Yen init)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(Ylva input ctxt s0 k init last w D M(Yab _ _ _ D)Pr Sv Head Run First Ntx)as Small.
destruct(YdSv start u w M Pub N)as(s&si&AtS&Late&Si&Transfer).
destruct(YdSx input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&n&Bound&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yj in Stored;rewrite Word in Stored;injection Stored as<-.
clear -Small Bound. change(Ye6(n2w 0))with 9223372036854775808 in Small. unfold Ye6 in Small.
change(INT_MIN 64)with 9223372036854775808 in Small.
change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*.
change(2^32)with 4294967296 in Bound.
rewrite(N.mod_small n)in Small by lia. rewrite N.mod_small in Small by lia.
rewrite N.mod_small by lia;lia.
Qed.
End QecK.
Module QecL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QJ SiteTracker QG Qb6 QU QT.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import lemmas.
Import finite_map.
Import panLang.
Import QbX QaO.
Import QecK Qec1 QdsX QaX.
Definition Ylvc(p:prog 64):=match p with|Seq panLang.Skip(DecCall _ _ f _ _)=>bool_decide(f=strlit "build_block_access_list_rlp") |_=>false end.
Definition rights:=List.repeat seq_second 5.
Lemma list_route:unique_route(seq_second::rights)Ylvc(Seq Yen YfA)YGp.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition before(j:nat):=match rest_after j YfA with Seq a _=>a|_=>panLang.Skip end.
Lemma Ylvd {F} p q ds(s u:state 64 F):framed(strlit "ntx")p=true ->follows_route(seq_second::ds) (Seq p q)s YGp u ->Ylv2 s ->exists t,follows_route ds q t YGp u/\Ylv2 t.
Proof.
intros Frame(body&t&Eq&Step&Rest)Small.
change(Some q=Some body)in Eq;injection Eq as<-.
exists t;split;[exact Rest|].
inversion Step;subst;try assumption.
intros w Ntx;apply Small;unfold Ya in*.
match goal with Run:evaluate(_,_)= (None,_) |- _=>rewrite<-(Ybf _ _ Frame _ _ None Run I);exact Ntx end.
Qed.
Theorem Ylve input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg3 start ->reached QG.entry_call start YGp u ->Ylv2 u.
Proof.
intros D start Sites Site.
destruct(YeO _ _ _ _ start u list_route(evaluate_decls_functions _ guestAst s0 D)Site)as(init&At&body&last&Eq&Edge&Tail).
change(Some YfA=Some body)in Eq;injection Eq as<-.
assert(Run:evaluate(Yen,init)=(None,last))by(inversion Edge;subst;assumption).
assert(Small:Ylv2 last)by(intros w W;exact(Ylvb input ctxt s0 k init last w D Sites At Run W)).
destruct(Ylvd(before 0%nat) (rest_after 1%nat YfA) (List.repeat seq_second 4)_ _ eq_refl Tail Small)as(t1&R1&S1).
destruct(Ylvd(before 1%nat) (rest_after 2%nat YfA) (List.repeat seq_second 3)_ _ eq_refl R1 S1)as(t2&R2&S2).
destruct(Ylvd(before 2%nat) (rest_after 3%nat YfA) (List.repeat seq_second 2)_ _ eq_refl R2 S2)as(t3&R3&S3).
destruct(Ylvd(before 3%nat) (rest_after 4%nat YfA) (List.repeat seq_second 1)_ _ eq_refl R3 S3)as(t4&R4&S4).
destruct(Ylvd(before 4%nat) (rest_after 5%nat YfA) (List.repeat seq_second 0)_ _ eq_refl R4 S4)as(t5&R5&S5).
change(YGp=YGp/\ t5=u)in R5;destruct R5 as(_& ->);exact S5.
Qed.
End QecL.
Module QecM.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcG Qac QgU QaJ QbX QdT Qb2 Qhw Qdz Qab Qce Qay QgY QaZQ Qev QaZT QaE.
Definition journal_output_regions key log bo arr b n:=YLV key bo arr b n \/ (b=log/\n=YP).
Import Qk4.
Definition Ylvf {F}(start:state 64 F):=forall b bs,reached QG.entry_call start YaO b ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs<=2732371776.
Theorem journal_floor input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall st,reached QG.entry_call start YaO st ->YaK 2717909712(globals st) /\ (Ylvf start \/YaK 2749148992(globals st)).
Proof.
intros D start Sys Cut U P st Seen;destruct(Ycx8 input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&Visit&Next&Layout&Gap&Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YctW Yk3 Yoh b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:YJA first hdr bo)by(change(YJA(Yl first)hdr bo);rewrite Frame;exact Layout).
assert(O:Ypa first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(Ypa(Yl first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(YmX input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YD bs)in*.
assert(Initial:Ycz first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(YcxF input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(Yay _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
pose proof(Yfl start st b(proj1 M)Seen Visit)as ->.
assert(Limit:w2n log+16777216<=w2n bo)by exact Past.
assert(HighFloor:YaK 2717909712(globals b)).
{ change(YaK 2717909712(globals(Yl b)));rewrite<-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;lia. }
split;[exact HighFloor|]. destruct(N.le_gt_cases(w2n bs)2732371776)as[Small|Large].
- left;intros x r X R. pose proof(Yfl start x b(proj1 M)X Visit)as ->.
change(FLOOKUP(globals(Yl b))(strlit "bs")=Some(ValWord r))in R;rewrite<-Frame in R.
change(FLOOKUP(globals first)(strlit "bs")=Some(ValWord r))in R;rewrite B in R;injection R as<-;exact Small.
- right;change(YaK 2749148992(globals(Yl b)));rewrite<-Frame.
exists hp;split;[exact H|split;[lia|exact High]].
Qed.
End QecM.
Module QecN.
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
Import QbOl QEx Qaav Qiq QDu.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmr QbP0 QdB QaN QaIo QdM QdR2 QJ.
Import QdR3 SiteTracker QqW QeN.
Import QdR4 QZc Qb5 Qbu Qap QQ.
Local Abbreviation body:=withdrawal_iteration.
Local Abbreviation loop:=(While withdrawal_guard body).
Definition wd_loop_cost price:=YF loop+(YF loop+price)*710000.
Lemma wd_loop_price {F} root(start s:state 64 F)price n:mapped start ->Yb0 root start body price ->reached root start loop s ->Ya s(strlit "nwd")(n2w n) ->Ya s(strlit "i")(n2w 0) ->n<=710000 ->Ybr s loop(wd_loop_cost price).
Proof.
intros M Price At N0 I0 Cap.
set(I:=fun x d=>reached root start loop x/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n/\n-j<=d).
assert(Base:I s 710000)by(split;[exact At|split;[exact N0|exists 0;split;[exact I0|change(n<=710000)in Cap;lia]]]).
intros r t k Run Good W.
refine(YnU YF withdrawal_guard body I price _ _ _ _ _ Base Run Good k W).
intros x mid res flag0 y Inv G Nz Tick Body Ok.
destruct Inv as(Site&Nw&j&Iw&Bound&Slack).
assert(Guard:n<=2^32)by(change(n<=4294967296);lia).
pose proof(Yc7u x "nwd" j n res Bound Guard Iw Nw G Nz)as Live.
assert(T:clock x<>0)by lia.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz T))as Here.
split;[intros h;exact(Price _ flag0 y h Here(path_mapped _ _ _ _ M Here)Body Ok)|].
destruct flag0 as[z|].
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct z;try lia;contradiction.
- pose proof(YhZ(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock x)(n2w j)Iw)as Inc.
pose proof(YhZ(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock x)(n2w n)Nw)as Count.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count.
exists(n-(j+1));split;[lia|unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz T Body(or_introl eq_refl)))|]].
split;[exact Count|exists(j+1);split;[exact Inc|lia]].
Qed.
End QecN.
Module QecO.
Import Qbc Qai Qaa.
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
Import Qaw QZ Qev.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QYr QSx QY2 QY3.
Import QZk.
Import QPI QZu QZJ QUI Qvt QqP QbX Qac QeS Qev Qdr Qab Qdz QeO QdT QaP QT QU Qcb Qma QQ Qc0 QJ QN QjB QEx Qau Qiq QZ Qaa Qat QG Qa7 Qai QaT QsG QqC Quo.
Import HostMemory.
Import QtL QPI QZD.
Import QU1 QdIa.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrc sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQm SiteTracker QqW QeN QbP0.
Import Qdsu QdSV Qdsq Qdst Qb5 Qyf Qap.
Import QecN.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+ ((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+ ((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start wb s ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->Yb0 wb s(Yh guestFn_create_ether)wd_credit_price ->Yb0 wb s(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->w2n n<=710000 ->Ybr s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc Nlim.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter&EndWork&FreshWork).
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
rewrite wb_shape;unfold withdrawal_cost;apply YyC.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yfzr start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ytq start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yo by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yh8 _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(YZY _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(YZY _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(YZY _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as<-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in*end.
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaT|apply Yat;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(YyC _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaT)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End QecO.
Module QecP.
Import words.
Import finite_map.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw QcH Qb6 Qgl Qe7 QbV QiW QfA QcN QcO Qgr QyP Qu7 QxI QX9 Q6P.
Open Scope N_scope.
Import QcU QbV.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YEG Yte Yih.
Import QdQq QdQr QdQp QdIm QdIa QdQm Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQt Qab.
Import QdR6 QdR7 QdR9 QdFz QdFn QdEo QU1 Qcb SiteTracker Qa8.
Import QecO.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Import Qdt1 QdSR Qdt2 QdSQ Qdst QecO QdFz Qcb QdET Qa8 Qag Qdh QecM Qb2 QdEo QdQm.
Local Example keeps:keeps_key(strlit "bs")Ydu YaO=true.
Proof. vm_compute;reflexivity. Qed.
Theorem withdrawal_phase:covered_starts(fun _ _ s0 k=>Ylvf(set_clock k s0) ->Yb0 QG.entry_call(set_clock k s0)wb withdrawal_cost).
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Ygi YcE)(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR))) (Yae _ _(Yae _ _(Yl1t YcE YeR)(Yl1u YcE YeR)) (Yae _ _(withdrawal_create_price YcE YeR)(withdrawal_merge_price YcE YeR))))).
intros input ctxt s0 k(((D&Un) &Facts&Meter&Runs&_) & (Counts&Accounts) &Price&Merge)Small sys r t j Root Ms.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yju 2 _ _ _ _ Root)as R.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(Ykzq input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Ye7 in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Ygb(set_clock k s0)M0 B(Ygc _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:Yb0 wb sys(Yh guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(YkME(set_clock k s0)x 0 M0 B U0 P0(reached_trans _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
assert(Limit:w2n n<=710000).
{ destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkBC _ _ _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&R0&X&Enter&Eq).
pose proof(Yaa _ _ _ _ R0)as Seen.
pose proof(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init)_ _ _ _(YJ _ _(proj1 M0)_ _ Rb)keeps Seen))as Same.
destruct(proj1 Prior)as(Bs&_&_&Low&High&_).
assert(BB:FLOOKUP(globals bb)(strlit "bs")=Some(ValWord bs))by(rewrite<-Same;rewrite Eq in Bs;exact Bs).
pose proof(Small bb bs Rb BB);change(2701131776<=w2n rows)in Low;lia. }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl(Yx4(YdX 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior) (Price sys Root)Budget Limit r t j).
Qed.
End Facts.
Eval vm_compute in QecO.withdrawal_cost.
End QecP.
Module QecQ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QN.
Open Scope N_scope.
Import QJ.
Local Opaque evaluate Yi source_work.
Lemma Ylvg {F} root(start:state 64 F)f args ps body ret tail:FLOOKUP Yi f=Some(ps,(body,ret)) -> ~(exists en,reached root start body en) ->Yb0 root start(Seq(panLang.Call(Some(None,None))f args)tail) (1+YF(panLang.Call(Some(None,None))f args)).
Proof.
intros Fn Absent s r t k At M E Nt W.
set(c:=panLang.Call(Some(None,None))f args)in*.
assert(Site:reached root start c s)by(eapply reached_child;[exact At|apply seq_left_run]).
rewrite YaW in W;cbn[work_layer]in W.
destruct(evaluate(c,s))as[[z|]u]eqn:L.
2:{ exfalso;apply Absent;unfold c in L,Site.
rewrite evaluate_eqn in L;cbn[evaluate_body]in L.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(andb _ _)eqn:OK;[|discriminate];destruct(clock s=?0)eqn:Clock;[discriminate|].
eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]]. }
rewrite<-?YaW in W.
destruct(YaD YF c s)as[j J];rewrite J in W;injection W as<-.
change(1+j<=1+YF c).
unfold c in J,Site;rewrite YaW in J;cbn[work_layer]in J;unfold Yhk in J.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection J as<-;rewrite N.add_0_r;reflexivity].
unfold lookup_code in J;rewrite(proj1 M),Fn in J.
destruct(andb _ _)eqn:OK;[|injection J as<-;rewrite N.add_0_r;reflexivity];destruct(clock s=?0)eqn:Clock;[injection J as<-;rewrite N.add_0_r;reflexivity|].
exfalso;apply Absent;eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]].
Qed.
End QecQ.
Module QecR.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIH QaV QG Qbg QJd.
Definition hashes_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Definition Ylvh:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"is_valid_versioned_hashes"]).
Example hashes_unique_check:forallb(YaG hashes_mark Ylvh)(functions guestAst)=true/\ YeI(fun p=>negb(separated hashes_mark Ylvh p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ylvi {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)s ->reached QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)t ->s=t.
Proof.
intros C A B;destruct hashes_unique_check as[Closed Static].
exact(YdYw _ _ Closed QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)s t C Static eq_refl A B).
Qed.
End QecR.
Module QecS.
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
Import QaD Qcz QbX QT QeA QaX QbE QQ Qac QJ Qaj QcY QN QG Qak Q8I.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa4y.
Lemma Ylvj {F} (start s:state 64 F):mapped start ->reached QG.entry_call start Yno s ->exists entry rv mid,reached QG.entry_call start YAk entry/\ evaluate(YAk,entry)=(Some(panSem.Return rv),mid) /\globals s=globals mid.
Proof.
intros M Root.
destruct count_validation_path as(_&U&Slot&Spine&Pure).
destruct(YeO _ _ _ _ _ _ U(proj1 M)Root)as(b&V&Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(YlU[seq_second;seq_second;seq_second] (YkW "validate_header")_ _ _ _ _ Yno b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&Nz) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yak b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (YkW "validate_header")Ycq1 Yno)by(exact(proj2 U)).
destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(Ygj no_reads YhD _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists entry,rv,mid;split;[|exact(conj Run Gl)].
eapply reached_child;[exact V|].
change(child_run(DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes") [Var Local(strlit "si")]Ycq1)b YAk entry).
eapply bound_run with(rt:=rt);exists vs;auto.
Qed.
End QecS.
Module QecT.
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
Import QaD Qcz QbX QT Qbp QeA QaX QQ QJ QN QhV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb2 Qc6 QPM Qdt QaN QcL.
Definition Ylvk:=spine_route(YkW "execute_block")Yno.
Definition Ylvl:=spine_route YJz Yi5.
Lemma Ylvm:unique_route Ylvk(YkW "execute_block")Yno Yzg/\ spine_check Ylvk(YkW "execute_block")(YkW "execute_block")Yno=true/\ floor_ok(before_mark(YkW "execute_block")Yno)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylvn:unique_route Ylvl YJz Yi5 YaO/\ spine_check Ylvl YJz YJz Yi5=true/\ floor_ok(before_mark YJz Yi5)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma prefix_room {F} mark ds root p(s t:state 64 F):unique_route ds mark root p ->spine_check ds mark mark root=true ->floor_ok(before_mark mark root)=true ->mapped s ->has_heap s ->follows_route ds root s p t ->room t<=room s/\has_heap t.
Proof.
intros U Ch Fl M H Visit.
destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ U Ch(proj1 M)Visit))as(last&Prefix&Mg).
pose proof(f_equal snd Mg)as Gl;change(globals last=globals t)in Gl.
unfold room,has_heap;rewrite<-Gl.
exact(YeC _ _ _ _ Fl M H Prefix eq_refl).
Qed.
End QecT.
Module QecU.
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
Import QbX QT Qb1w QaX QQ Qac QJ QN QG QhV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb2 Qc6 QaN QcL QecS QecT Qa4y.
Theorem Ylvo {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YaO b ->exists entry rv mid,reached QG.entry_call start YAk entry/\ evaluate(YAk,entry)=(Some(panSem.Return rv),mid) /\ (has_heap mid ->room b<=room mid).
Proof.
intros M R;destruct Ylvn as(B&S&T).
destruct(YeO _ _ _ _ start b B(proj1 M)R)as(en&Entry&Path).
destruct(ProofBatch0075.Qb1w.timed_execute_caller start en M Entry)as(c&Call&Time&G&_).
destruct(YeO _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct Ylvm as(U&Ch&Fl).
destruct(YeO _ _ _ _ start c U(proj1 M)Z)as(s&Visit&V).
destruct(Ylvj start s M Visit)as(i&rv&mid&Reach&Eval&Gl).
exists i,rv,mid;split;[exact Reach|split;[exact Eval|]].
intros Heap.
assert(H:has_heap s)by(unfold has_heap;rewrite Gl;exact Heap).
destruct(prefix_room _ _ _ _ _ _ U Ch Fl(path_mapped _ _ _ _ M Visit)H V)as(L&Hc).
assert(He:has_heap en)by(unfold has_heap;rewrite G;exact Hc).
pose proof(proj1(prefix_room _ _ _ _ _ _ B S T(path_mapped _ _ _ _ M Entry)He Path))as K.
unfold room in*;rewrite G in K;rewrite Gl in L;exact(N.le_trans _ _ _ K L).
Qed.
End QecU.
Module QecV.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaP QaT Qke QaEw QhS Qab QfA.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork.
Import Qv2 Qa3 Qe7 QdIq.
Import string.
Import QSX QdIw QdIx Qgr QdJ8.
Import QrT Qc6 QcL QsF QoU.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW7.
  Import Qdtt Qb2.
Definition limited {F}(start:state 64 F)cap:=forall b,reached QG.entry_call start YaO b ->room b<=cap.
Definition before_price cap:=hashes_flat+hashes_rate*(251658241-cap).
End QecV.
Module QecW.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QDW QEM QdJC QdIq QbQ Qa4y Qmg Qa0B QtU QJ Qjf Qrj QaHK Qbe QdJB QdJi QdJR.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qgr QdQi.
Import Qdyw.
Import Qdyx.
Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some Qdvg.headers_price else if(bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool then YaN enc_table f else if bool_decide(f=strlit "nodedb_build")then Some returning_price else Ykyj f.
Definition fast_phase_prices vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y4u(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else YamV si ph eb f.
  Definition fast_attempt_rest:N:=Eval vm_compute in match fine_open_quote fast_phase_open(Yh guestFn_run_attempt)with Some(k,_)=>k|None=>0 end.
Print fast_attempt_rest.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yh guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YVH(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamG;intros t[= <-];unfold open_value,fast_pending,YamV;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:Ydr(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(YamL _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F root start: @Yb0 F root start(Yh guestFn_nodedb_build)returning_price -> @Yik F root start fast_static.
Proof.
intros Db f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
apply YdP;assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(Qdvg.headers_work F)as H;rewrite Qdvg.headers_checked in H;exact H. }
destruct((bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool).
- intro H;apply YdP;exact(YlpU F _ _ _ _ _ D H).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact Db. }
intro H;apply YdP;exact(Ykyq F _ _ _ _ _ D H).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:Yb0 root start(Yh guestFn_nodedb_build)returning_price ->Yb0 root start YAk vh ->Yb0 root start(Yh guestFn_state_init)si ->Yb0 root start(Yh guestFn_payload_header)ph ->Yb0 root start(Yh guestFn_execute_block)eb ->Yb0 root start(Yh guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Db Vh Si Ph Eb;refine(YND root start _(fast_phase_prices vh si ph eb)_ _ _(YSo _) (fast_phase_affine vh si ph eb)).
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
End QecW.
Module QecX.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav QIH QaV QJd QG Qbg Qbo QbE Qdtm QaIo QaIr.
Definition stage(p:prog 64):=match p with Seq a _=>YliY a|_=>false end.
Lemma Ylvp:forallb(YaG stage outside_hash)(functions guestAst)=true/\ YeI(fun p=>negb(separated stage outside_hash p))QG.entry_call=[] /\ forallb(cut_entry stage YliY(fun _=>true))(functions guestAst)=true/\ Yft stage YliY(fun _=>true)QG.entry_call=true/\ YeI stage QG.entry_call=[Yc87] /\ no_hash Yc86=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylvq {F}(start head u:state 64 F):code start=Yi ->reached QG.entry_call start Yc87 head ->reached QG.entry_call start YPT u ->reached YPT head YPT u.
Proof.
intros C Seed At;destruct Ylvp as(Closed&Static&Check&Init&Sites&Tail).
destruct(Yfz _ _ _ Check _ _ _ _ C Init(eq_refl:Yft stage YliY(fun _=>true)YPT=false)At)as(q&b&Mark&Seek&Next).
pose proof(Yc3 stage _ _ _ _ C Seek Mark)as Z;rewrite Sites in Z;destruct Z as[<-|[]].
pose proof(YdYw _ _ Closed QG.entry_call start Yc87 head b C Static eq_refl Seed Seek)as ->.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(a&x&Child&Visit)];[discriminate Bad|].
change(child_run(Seq YPT Yc86)b a x)in Child.
pose proof(YfB _ _ _ _(YJ _ _ C _ _ Seek)Child)as Ca.
inversion Child;subst;[exact Visit|].
pose proof(YaS _ _ hash_exclusions _ _ _ _ Ca Tail Visit)as Off;rewrite tx_loop_body_marked in Off;discriminate.
Qed.
End QecX.
Module QecY.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa96 QG.
Local Opaque Yi evaluate Yh.
Import Qc6 QcL.
Import panProps.
Import Qac QdP.
Open Scope N_scope.
Import QecX Qdtm Qdtl QaIo QaIr QU QdB Qbu Qap QaR.
Definition count {F} n(s:state 64 F):=Ya s(strlit "ntx")(n2w n) /\exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma next_count {F} (s t:state 64 F)n j w r:n<=2^32 ->j<=n ->Ya s(strlit "ntx")(n2w n)->Ya s(strlit "i")(n2w j)->eval s(Yc7o "ntx")=Some(ValWord w)->w<>n2w 0 ->evaluate(Yc7s Transactions,dec_clock s)=(r,t)->(r=None \/r=Some panSem.Continue)->j<n/\Ya t(strlit "ntx")(n2w n) /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Cap Le Ns Is G V E Active.
split;[exact(Yc7u s _ j n w Le Cap Is Ns G V)|].
pose proof(YhZ(strlit "i")(Yc7s Transactions)1 eq_refl(dec_clock s)(n2w j)Is)as Inc.
pose proof(YhZ(strlit "ntx")(Yc7s Transactions)0 eq_refl(dec_clock s)(n2w n)Ns)as Save.
rewrite E in Inc,Save;destruct Active as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in Save;rewrite word_add_n2w in Inc;split;assumption.
Qed.
Lemma YcjK {F} (head s:state 64 F)n:mapped head ->n<=2^32 ->count n head ->reached YPT head YPT s ->count n s.
Proof.
intros M Cap Seed R.
set(g:=Yc7o "ntx"). set(b:=Yc7s Transactions).
change(reached(While g b)head YPT s)in R.
assert(I:forall q v,reached(While g b)head q v ->(q=While g b/\count n v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &Ns&j&Le&Is)|Ex];[|right;exact(YBS _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_,G:eval _ g=Some(ValWord ?w),V:?w<>_|- _=>destruct(next_count _ _ _ _ _ _ Cap Le Ns Is G V E K)as(L&H&J);split;[exact H|exists(j+1);split;[lia|exact J]]end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.
Definition funded {F} (start:state 64 F):=exists head n,reached QG.entry_call start Yc87 head/\count n head/\ n<=7864320.
Definition fee:=YF YPT+(YF YPT+round_fee)*7864320.
Theorem tx_priced {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->funded start ->Yb0 QG.entry_call start YPT fee.
Proof.
intros M Base(head&n&Site&Init&Bound)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
destruct(YcjK head s n(path_mapped _ _ _ _ M Site)Cap Init(Ylvq _ _ _(proj1 M)Site At))as(Ns&j&Le&I).
set(g:=Yc7o "ntx"). set(b:=Yc7s Transactions).
unfold fee;eapply N.le_trans.
- refine(YnU YF g b(fun x l=>reached QG.entry_call start YPT x/\ Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=n-i/\Ya x(strlit "i")(n2w i))round_fee _(n-j)s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good k W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(round_priced F(dec_clock x) (path_mapped _ _ _ _ M Here) (Ylit start x M Base Here)z y h Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<n-i/\reached QG.entry_call start YPT y/\ Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=n-j/\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(D&N1&I1).
exists(n-(i+1));split;[lia|split].
- change YPT with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc7u x _ i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End QecY.
Module QecZ.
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
Import QdXs QdXy.
Import QdTm Qfc QdJe QdPY.
Definition Ylvr lo k:row:=(strlit "ceil_log2",([(lo,8)],(200,(k,3)))).
Lemma Ylvs F lo d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->row_fine F(Ylvr lo d).
Proof.
intros Low High D.
refine(YkX0 F(strlit "ceil_log2") [(lo,8)]200(d,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(lo,8)(w2n n))in B;apply YkX5 in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with|- match ?x with Some _=>_|None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply Yt2 in G;cbn[word_cmp]in G;rewrite Yqv in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as<-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- assert(Gd:d<=i).
{ apply YAo in G;cbn[word_cmp]in G;rewrite Yqv in G;apply N.ltb_ge in G.
assert(C:i=0 \/i=1 \/i=2 \/i=3)by lia.
destruct C as[->|[->|[->| ->]]];vm_compute in Shf;injection Shf as<-; [change(w2n n<=1)in G|change(w2n n<=2)in G|change(w2n n<=4)in G|change(w2n n<=8)in G];lia. }
lwalk;spend X;apply R;[unfold after in*;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End QecZ.
Module Qeca.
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
Import QaR Qe3 QaA QbY Qap QbP QT QN QQ Qbu QdW QhL QsF.
Import QdJK QsF QdIn QaO QbQ Qbe QoO.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition rng:=(N*N)%type.
Definition top:rng:=(0,18446744073709551615).
  Definition inside(a:rng) (n:N):Prop:=if fst a<=?snd a then fst a<=n/\n<=snd a else fst a<=n \/n<=snd a.
Definition ranged(a:rng) (v:panSem.v 64):Prop:=match v with panSem.Val(Word w)=>inside a(w2n w)|_=>True end.
Definition flat(a:rng):rng:=if fst a<=?snd a then a else top.
Definition renv:=list(mlstring*rng).
Fixpoint rassoc(x:mlstring) (l:renv):option rng:=match l with[]=>None|(y,a)::r=>if YeA x y then Some a else rassoc x r end.
Fixpoint rdrop(x:mlstring) (l:renv):renv:=match l with[]=>[]|(y,a)::r=>if YeA x y then rdrop x r else(y,a)::rdrop x r end.
Definition setr x a(l:renv):renv:=(x,a)::rdrop x l.
Definition half:N:=9223372036854775808.
Definition join_rng(a b:rng):rng:=let x:=(N.min(fst a) (fst b),N.max(snd a) (snd b))in if andb(fst a<=?snd a) (fst b<=?snd b)then if andb(snd a<?half) (half<=?fst b)then(fst b,snd a)else if andb(snd b<?half) (half<=?fst a)then(fst a,snd b)else x else if fst a<=?snd a then if snd a<?half then if N.max(snd a) (snd b)<?fst b then(fst b,N.max(snd a) (snd b))else top else if half<=?fst a then if snd b<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd b)else top else top else if fst b<=?snd b then if snd b<?half then if N.max(snd a) (snd b)<?fst a then(fst a,N.max(snd a) (snd b))else top else if half<=?fst b then if snd a<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd a)else top else top else if N.max(snd a) (snd b)<?N.min(fst a) (fst b)then x else top.
Fixpoint hull(l m:renv):renv:=match l with[]=>[]|(x,a)::r=>match rassoc x m with Some b=>(x,join_rng a b)::hull r m|None=>hull r m end end.
Definition join(o p:option renv):option renv:=match o,p with None,x|x,None=>x|Some l,Some m=>Some(hull l m)end.
Definition join_ret(o p:option rng):option rng:=match o,p with None,x|x,None=>x|Some a,Some b=>Some(join_rng a b)end.
Definition lower_of(a b:rng):option bool:=if snd a<?fst b then Some true else if snd b<=?fst a then Some false else None.
Definition equal_of(a b:rng):option bool:=if andb(fst a=?snd a) (andb(fst b=?snd b) (fst a=?fst b))then Some true else if orb(snd a<?fst b) (snd b<?fst a)then Some false else None.
Definition decide_cmp(c:asm.cmp) (a b:rng):option bool:=match c with|asm.Equal=>equal_of a b|asm.NotEqual=>option_map negb(equal_of a b) |asm.Lower=>lower_of a b|asm.NotLower=>option_map negb(lower_of a b) |asm.Less=>if andb(snd a<?half) (snd b<?half)then lower_of a b else None|asm.NotLess=>if andb(snd a<?half) (snd b<?half)then option_map negb(lower_of a b)else None|_=>None end.
Fixpoint range(l:renv) (e:exp 64):rng:=match e with|panLang.Const c=>(w2n c,w2n c) |Var Local x=>match rassoc x l with Some a=>a|None=>top end|LoadByte _=>(0,255) |Op asm.Add[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(fst x+fst y,snd x+snd y)else top|Op asm.Sub[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd y<=?fst x then(fst x-snd y,snd x-fst y)else if andb(snd x<?fst y) (snd y<?wrap)then(fst x+wrap-snd y,snd x+wrap-fst y)else top|Op asm.And[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in(0,N.min(snd x) (snd y)) |Op asm.Or[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(0,2^N.max(N.size(snd x)) (N.size(snd y))-1)else top|Panop Mul[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x*snd y<?wrap then(fst x*fst y,snd x*snd y)else top|Cmp c a b=>match decide_cmp c(flat(range l a)) (flat(range l b))with Some true=>(1,1)|Some false=>(0,0)|None=>(0,1)end|panLang.Shift ast.Lsr a b=>let x:=flat(range l a)in let y:=flat(range l b)in if fst y=?snd y then(fst x/2^fst y,snd x/2^fst y)else(0,snd x) |panLang.Shift ast.Lsl a b=>let x:=flat(range l a)in let y:=flat(range l b)in if andb(snd y<?64) (snd x*2^snd y<?wrap)then(fst x*2^fst y,snd x*2^snd y)else top|_=>top end.
  Definition cut_lower(t:bool) (a b:rng):rng*rng:=if t then((fst a,N.min(snd a) (snd b-1)),(N.max(fst b) (fst a+1),snd b))else((N.max(fst a) (fst b),snd a),(fst b,N.min(snd b) (snd a))).
Definition cut_equal(t:bool) (a b:rng):rng*rng:=if t then let c:=(N.max(fst a) (fst b),N.min(snd a) (snd b))in(c,c)else if fst b=?snd b then((if fst a=?fst b then fst a+1 else fst a,if snd a=?fst b then snd a-1 else snd a),b)else(a,b).
Definition cut(c:asm.cmp) (t:bool) (a b:rng):rng*rng:=match c with|asm.Equal=>cut_equal t a b|asm.NotEqual=>cut_equal(negb t)a b|asm.Lower=>cut_lower t a b|asm.NotLower=>cut_lower(negb t)a b|asm.Less=>if andb(snd a<?half) (snd b<?half)then cut_lower t a b else(a,b) |asm.NotLess=>if andb(snd a<?half) (snd b<?half)then cut_lower(negb t)a b else(a,b) |_=>(a,b)end.
Definition learn(e:exp 64) (a:rng) (l:renv):renv:=match e with Var Local x=>setr x a l|panLang.Shift ast.Lsr(Var Local x) (panLang.Const k)=>let o:=flat(range l(Var Local x))in let b:=flat a in setr x(N.max(fst o) (fst b*2^w2n k),N.min(snd o) (snd b*2^w2n k+2^w2n k-1))l|_=>l end.
  Definition below_half(a:rng):rng:=if fst a<=?snd a then(fst a,N.min(snd a) (half-1))else if half<=?fst a then(0,N.min(snd a) (half-1))else(0,half-1).
Definition refine(e:exp 64) (t:bool) (l:renv):renv:=match e with|Cmp c a b=>let '(x,y):=cut c t(flat(range l a)) (flat(range l b))in if andb(match c with asm.Less=>true|_=>false end) (andb(negb t) (match b with panLang.Const w=>w2n w=?0|_=>false end))then learn a(below_half(range l a))l else learn a x(learn b y l) |_=>l end.
  Lemma inside_of a n:fst a<=n<=snd a ->inside a n.
Proof. intro H;unfold inside;destruct(N.leb_spec(fst a) (snd a));lia. Qed.
Lemma top_all v:ranged top v.
Proof. destruct v as[[w]|?|? ?];cbn;try exact I;pose proof(Ykd w)as B;unfold wrap in B;unfold inside,top;cbn;split;[apply N.le_0_l|lia]. Qed.
Lemma flat_inside a(w:word 64):inside a(w2n w) ->fst(flat a)<=w2n w<=snd(flat a).
Proof.
pose proof(Ykd w)as B;unfold wrap in B;unfold inside,flat;destruct(N.leb_spec(fst a) (snd a));[exact(fun H=>H)|intros _;unfold top;cbn[fst snd];lia].
Qed.
Ltac cases_of:=repeat match goal with|- context[N.leb ?a ?b]=>destruct(N.leb_spec a b)|H:context[N.leb ?a ?b] |- _=>destruct(N.leb_spec a b) | |- context[N.ltb ?a ?b]=>destruct(N.ltb_spec a b);cbn[andb fst snd]end.
Lemma join_left a b v:ranged a v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Ykd w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in*;try lia;cases_of;lia.
Qed.
Lemma join_right a b v:ranged b v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Ykd w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in*;try lia;cases_of;lia.
Qed.
Lemma rassoc_drop x l y:rassoc y(rdrop x l)=if YeA x y then None else rassoc y l.
Proof.
induction l as[|[z a]r IH];cbn[rassoc rdrop];[destruct(YeA x y);reflexivity|].
destruct(YdD x z)as[->|D];cbn[rassoc].
- rewrite IH;destruct(YdD z y)as[->|E];[reflexivity|destruct(YdD y z);congruence].
- rewrite IH;destruct(YdD y z)as[->|E];[destruct(YdD x z);congruence|reflexivity].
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
- rewrite Yqv;exact(lower_of_sound a b _ _ t H A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(lower_of_sound a b _ _ t H A B).
- destruct(equal_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;exact(equal_of_sound a b x y u Q A B).
- destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;rewrite Yqv;exact(lower_of_sound a b _ _ u Q A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;rewrite less_small by lia;exact(lower_of_sound a b _ _ u Q A B).
Qed.
Lemma cut_lower_sound t a b x y:(x<?y)=t ->fst a<=x<=snd a ->fst b<=y<=snd b ->let '(p,q):=cut_lower t a b in(fst p<=x<=snd p) /\(fst q<=y<=snd q).
Proof. intros H A B;destruct t;cbn;[apply N.ltb_lt in H|apply N.ltb_ge in H];split;split;lia. Qed.
Lemma cut_equal_sound t a b(x y:word 64):bool_decide(x=y)=t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->let '(p,q):=cut_equal t a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros H A B;destruct t;cbn.
- apply bool_decide_spec in H;subst y;split;split;lia.
- assert(D:w2n x<>w2n y).
{ intro E;assert(x=y)as ->by(rewrite<-(n2w_w2n x),<-(n2w_w2n y),E;reflexivity).
rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. }
destruct(N.eqb_spec(fst b) (snd b))as[E|E];cbn;[|split;assumption].
destruct(N.eqb_spec(fst a) (fst b)),(N.eqb_spec(snd a) (fst b));split;split;lia.
Qed.
Lemma cut_sound c a b(x y:word 64):fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->let '(p,q):=cut c(word_cmp c x y)a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros A B;destruct c;cbn[cut word_cmp];rewrite ?Bool.negb_involutive;try(split;assumption).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite Yqv;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite Yqv;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
Qed.
Lemma and_below(x y:word 64):w2n(word_and x(word_and y(word_1comp(n2w 0))))<=N.min(w2n x) (w2n y).
Proof.
assert(L:forall a b:word 64,w2n(word_and a b)<=w2n a).
{ intros a b;rewrite YkSp;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
assert(R:forall a b:word 64,w2n(word_and a b)<=w2n b).
{ intros a b;rewrite YkSp;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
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
pose proof(YkNW b);unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct op;try exact(top_all v);destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E; (destruct(eval s a)as[x|]eqn:A;[|discriminate E]);(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E;cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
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
- destruct c;cbn[range];cbv zeta;try apply top_all;cbn[eval]in E;(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);destruct x as[[x]|?|? ?];try discriminate E;(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*;unfold wordLang.word_sh in E;(destruct(andb(negb _)_);[discriminate E|]);injection E as<-.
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
destruct(YdD y x)as[->|D].
- intros[= <-]E;destruct(decide(x=x));congruence.
- destruct(YdD x y)as[Q|_];[congruence|];intros B E;destruct(decide(x=y));[congruence|exact(K y b u B E)].
Qed.
Lemma knows_put(s:state 64 F)l x a w:knows s l ->FLOOKUP(locals s)x=Some(ValWord w) ->inside a(w2n w) ->knows s(setr x a l).
Proof.
intros K E A y b u;unfold setr;cbn[rassoc];rewrite rassoc_drop.
destruct(YdD y x)as[->|D];[intros[= <-]Q;rewrite E in Q;injection Q as<-;exact A|].
destruct(YdD x y);[congruence|exact(K y b u)].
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
exfalso;revert N2;change(half<=?0)with false;cbv iota;intro N2;apply Z.ltb_ge in N2;pose proof(Ykd x)as Bx;unfold wrap,half in*;change(dimword 64)with 18446744073709551616 in*;lia.
- destruct(word_cmp c x y);symmetry;[destruct(bool_decide _)eqn:Q;[apply bool_decide_spec in Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q|reflexivity]|rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity].
Qed.
Lemma hull_get l m x c:rassoc x(hull l m)=Some c ->exists a b,rassoc x l=Some a/\rassoc x m=Some b/\c=join_rng a b.
Proof.
induction l as[|[y a]r IH];cbn[hull rassoc];[discriminate|];destruct(rassoc y m)as[b|]eqn:M;cbn[rassoc];destruct(YdD x y)as[->|D].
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
intros K y a u;rewrite rassoc_drop;cbn[set_locals locals];destruct(YdD x y)as[->|D];[discriminate|intros A E].
refine(K y a u A _);revert E;unfold res_var;destruct old;rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence.
Qed.
End States.
  Local Arguments N.add:simpl never.
Local Arguments N.max:simpl never.
Record result2:={rc:N;rn:option renv;rb:option renv;rr:option rng}.
Ltac open_rc:=try match goal with|- ?a<=rc {|rc:=?x;rn:=_;rb:=_;rr:=_|}=>change(a<=x)end.
Definition row:=(mlstring*(list rng*(N*rng)))%type.
Definition fit(a p:rng):bool:=orb(andb(fst p<=?fst(flat a)) (snd(flat a)<=?snd p)) (andb(snd p<?fst p) (andb(snd a<?fst a) (andb(fst p<=?fst a) (snd a<=?snd p)))).
Fixpoint fits(args pats:list rng):bool:=match args,pats with[] ,[]=>true|a::r,p::q=>andb(fit a p) (fits r q) |_,_=>false end.
Fixpoint row_of(T:list row)f args:option(N*rng):=match T with[]=>None| (g,(pats,out))::r=>if andb(YeA f g) (fits args pats)then Some out else row_of r f args end.
Fixpoint turns(c:N) (e:exp 64) (step:renv ->option result2) (fuel:nat) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match fuel with O=>None|Datatypes.S n=>match turns c e step n l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end end.
Definition scoped x(c:N) (o:option result2):option result2:=match o with None=>None|Some r=>Some {|rc:=c+rc r;rn:=option_map(rdrop x) (rn r);rb:=option_map(rdrop x) (rb r);rr:=rr r|} end.
Definition charged(c:N) (o:option result2):option result2:=match o with None=>None|Some r=>Some {|rc:=c+rc r;rn:=rn r;rb:=rb r;rr:=rr r|} end.
Definition kept e q(l:renv):renv:=List.filter(fun a=>framed(fst a) (While e q))l.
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
Definition row_ok f args(out:N*rng):Prop:=forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->forall(s:state 64 F)vs,mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged args vs ->forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YF body s=Some k ->k<=fst out/\forall v,r=Some(panSem.Return v) ->ranged(snd out)v.
Definition rows_ok:=forall f args out,T f args=Some out ->row_ok f args out.
Definition loops_ok:=forall e q n,X e q=Some n ->@Yb9 F YF(While e q)n.
Definition meets(o:result2) (r:option(panSem.result 64)) (t:state 64 F) (k:N):Prop:=k<=rc o/\match r with|None=>exists l,rn o=Some l/\knows t l|Some panSem.Break=>exists l,rb o=Some l/\knows t l|Some(panSem.Return v)=>exists a,rr o=Some a/\ranged a v|Some panSem.Continue=>False|_=>True end.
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
  Definition known(m:YoP) (T:list row)f args:option(N*rng):=match row_of T f args with Some r=>Some r|None=>match YaN m f with Some n=>Some(n,top)|None=>None end end.
Definition loop_price(m:YoP)e q:=Ydr(YaN m) (While e q).
Definition body_price m T n p l:=price(known m T) (loop_price m)n p l.
  Fixpoint distinct(l:list mlstring):bool:=match l with[]=>true|x::r=>andb(negb(List.existsb(YeA x)r)) (distinct r)end.
  Definition sink T n(m:YoP)f:YoP:=match FLOOKUP Yi f with None=>m|Some(ps,(p,_))=>match body_price m T n p[]with None=>m|Some o=>match YaN m f with Some old=>if rc o<?old then m|+ (f,rc o)else m|None=>m|+ (f,rc o)end end end.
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
Lemma known_ok m T:@Ydp F(YaN m) ->List.Forall row_fine T ->rows_ok(known m T)F.
Proof.
intros Env All f args out H;unfold known in H;destruct(row_of T f args)as[r0|]eqn:Q.
- injection H as ->;induction All as[|[g[pats o]]T' Hd _ IH];cbn[row_of]in Q;[discriminate Q|].
destruct(YdD f g)as[->|D];cbn[andb]in Q;[|exact(IH Q)].
destruct(fits args pats)eqn:Ft;[|exact(IH Q)];injection Q as ->.
intros ps body sh L s vs M Loc Sh V;exact(Hd ps body sh L s vs M Loc Sh(fits_sound _ _ _ Ft V)).
- destruct(YaN m f)as[n|]eqn:P;[|discriminate H];injection H as<-.
intros ps body sh L s vs M Loc Sh V r t k E Nt W;split;[exact(Env f ps body sh n L P s r t k M E Nt W)|intros v _;apply top_all].
Qed.
Lemma loop_ok m:@Ydp F(YaN m) ->loops_ok(loop_price m)F.
Proof. intros Env e q n Q;exact(YeF _ Env _ _ Q). Qed.
Lemma knows_none(s:state 64 F):knows s[].
Proof. intros x a u H;discriminate H. Qed.
Lemma updates_other(ps:list mlstring) (vs:list(panSem.v 64))x:List.existsb(YeA x)ps=false ->forall m:fmap mlstring(panSem.v 64),FLOOKUP(m|++ZIP(ps,vs))x=FLOOKUP m x.
Proof.
revert vs;induction ps as[|p ps IH];intros vs D m;[destruct vs;reflexivity|];destruct vs as[|v vs];[reflexivity|].
cbn[List.existsb]in D;apply orb_false_iff in D as[D0 D];cbn[ZIP];rewrite(proj2(FUPDATE_LIST_THM _)),(IH vs D),FLOOKUP_UPDATE.
destruct(YdD x p);[discriminate D0|destruct(decide _);congruence].
Qed.
Lemma knows_args ps args vs(s:state 64 F):distinct ps=true ->List.Forall2 ranged args vs ->List.length ps=List.length args ->locals s=FEMPTY|++ZIP(ps,vs) ->knows s(List.combine ps args).
Proof.
intros Di V Le Loc x a u A E;rewrite Loc in E;revert E;generalize(FEMPTY:fmap mlstring(panSem.v 64)).
clear Loc;revert args vs Di V Le A;induction ps as[|p ps IH];intros args vs Di V Le A m E;[discriminate A|].
destruct args as[|b args];[discriminate Le|];inversion V as[|? v ? w V0 Vr];subst;cbn[List.combine rassoc distinct]in A,Di;apply andb_true_iff in Di as[Dp Di].
cbn[ZIP]in E;rewrite(proj2(FUPDATE_LIST_THM _))in E;destruct(YdD x p)as[->|D].
- injection A as<-;apply negb_true_iff in Dp;rewrite(updates_other ps w p Dp),FLOOKUP_UPDATE in E;destruct(decide(p=p));[injection E as<-;exact V0|congruence].
- injection Le as Le;exact(IH args w Di Vr Le A _ E).
Qed.
Lemma sink_sound T n m f:@Ydp F(YaN m) ->List.Forall row_fine T ->@Ydp F(YaN(sink T n m f)).
Proof.
intros Env All;unfold sink;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact Env].
destruct(body_price _ _ _ _ _)as[o|]eqn:B;[|exact Env].
assert(P:@Ydp F(YaN(m|+ (f,rc o)))).
{ refine(YlN m f ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok m T Env All) (loop_ok m Env)p s[]o M(knows_none s)B r t k E Nt W)). }
destruct(YaN m f)as[old|];[destruct(_<?_);[exact P|exact Env]|exact P].
Qed.
End Tables.
End Qeca.
Module Qecb.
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
Import QaR Qe3 QaA QbY Qap QbP QT QN Qbu QdW QhL QsF.
Import QdJK QsF QdIn QbQ Qbe QoO Qeca QdJL.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
    Definition op_num(f:asm.binop):N:=match f with asm.Add=>1|asm.Sub=>2|asm.And=>3|asm.Or=>4|_=>0 end.
Definition cmp_num(f:asm.cmp):N:=match f with asm.Equal=>1|asm.Lower=>2|_=>0 end.
Definition shift_num(f:ast.shift):N:=match f with ast.Lsl=>1|ast.Lsr=>2|_=>0 end.
Definition same_num(a b:N):bool:=andb(negb(a=?0)) (a=?b).
Definition two(l:list(exp 64)):option(exp 64*exp 64):=match l with p::r=>match r with q::t=>match t with[]=>Some(p,q)|_=>None end|_=>None end|_=>None end.
Fixpoint exp_same(a b:exp 64):bool:=match a with|panLang.Const c=>match b with panLang.Const d=>w2n c=?w2n d|_=>false end|Var Local x=>match b with Var Local y=>YeA x y|_=>false end|Op f l=>match b with Op g m=>andb(same_num(op_num f) (op_num g)) (match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end)|_=>false end|Panop f l=>match b with Panop g m=>match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end|_=>false end|Cmp f p q=>match b with Cmp g r s=>andb(same_num(cmp_num f) (cmp_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end|panLang.Shift f p q=>match b with panLang.Shift g r s=>andb(same_num(shift_num f) (shift_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end|_=>false end.
Fixpoint prog_same(a b:prog 64):bool:=match a with|panLang.Skip=>match b with panLang.Skip=>true|_=>false end|Assign Local x e=>match b with Assign Local y f=>andb(YeA x y) (exp_same e f)|_=>false end|Seq p q=>match b with Seq r s=>andb(prog_same p r) (prog_same q s)|_=>false end|If e p q=>match b with If f r s=>andb(exp_same e f) (andb(prog_same p r) (prog_same q s))|_=>false end|_=>false end.
Lemma same_num_eq a b:same_num a b=true ->a=b/\a<>0.
Proof. unfold same_num;intro H;apply andb_true_iff in H as[H0 H];apply N.eqb_eq in H;apply negb_true_iff,N.eqb_neq in H0;split;assumption. Qed.
Lemma two_eq l r s:two l=Some(r,s) ->l=[r;s].
Proof. destruct l as[|p[|q[|? ?]]];cbn;intro H;try discriminate H;injection H as<- <-;reflexivity. Qed.
Lemma exp_same_eq:forall a b,exp_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a as[c|k x|es|i e|n fs|n e|sh e|e|e|f es|f es|f p q|f p q| | |];cbn[exp_same]in H;try discriminate H.
- destruct b as[d| | | | | | | | | | | | | | |];try discriminate H;apply N.eqb_eq in H;f_equal;apply word_eq_w2n;exact H.
- destruct k;[|discriminate H];destruct b as[|[]y| | | | | | | | | | | | | |];try discriminate H;destruct(YdD x y);[congruence|discriminate H].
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
fix IH 1;intros a b H;destruct a;cbn[prog_same]in H;try discriminate H;try(match goal with k:varkind|- _=>destruct k end;try discriminate H);destruct b;try discriminate H;try reflexivity;try(match goal with k:varkind|- _=>destruct k end;try discriminate H).
all:repeat match goal with H:andb _ _=true|- _=>apply andb_true_iff in H as[? ?]end;repeat match goal with H:exp_same _ _=true|- _=>apply exp_same_eq in H;subst|H:prog_same _ _=true|- _=>apply IH in H;subst|H:YeA ?x ?y=true|- _=>destruct(YdD x y);[subst|discriminate H]end;reflexivity.
Qed.
Definition text:=((exp 64*prog 64)*N)%type.
Fixpoint text_price(L:list text)e q:option N:=match L with[]=>None|((f,r),n)::t=>if andb(exp_same f e) (prog_same r q)then Some n else text_price t e q end.
Definition any_loop L m e q:=match text_price L e q with Some n=>Some n|None=>loop_price m e q end.
  Inductive step:=Sink(n:nat) (f:string)|Row(n:nat) (f:string) (args:list rng).
Definition state2:=(YoP*list row)%type.
Definition plan_price(L:list text) (a:state2)n p l:=price(known(fst a) (snd a)) (any_loop L(fst a))n p l.
Definition take(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p[]with None=>a|Some o=>match YaN(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Definition texts_ok:=List.Forall(fun a:text=>@Yb9 F YF(While(fst(fst a)) (snd(fst a))) (snd a))L.
Hypothesis Ls:texts_ok.
Definition good(a:state2):Prop:=@Ydp F(YaN(fst a)) /\List.Forall(row_fine F) (snd a).
Lemma any_loop_ok m:@Ydp F(YaN m) ->loops_ok(any_loop L m)F.
Proof.
intros Env e q n Q;unfold any_loop in Q;destruct(text_price L e q)as[k|]eqn:P;[|exact(loop_ok F m Env e q n Q)].
injection Q as<-;induction Ls as[|[[f r]c]t Hd _ IH];cbn[text_price]in P;[discriminate P|].
destruct(andb _ _)eqn:S;[|exact(IH Ls P)];injection P as<-;apply andb_true_iff in S as[S1 S2];apply exp_same_eq in S1;apply prog_same_eq in S2;subst;exact Hd.
Qed.
Lemma take_good a x:good a ->good(take L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(plan_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydp F(YaN(fst a|+ (strlit f,rc o)))).
{ refine(YlN(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s[]o M(knows_none F s)B r t k E Nt W)). }
destruct(YaN(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s _ o M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
Theorem plan_good xs a:good a ->good(List.fold_left(take L)xs a).
Proof. revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(take_good a x G))]. Qed.
End Sound.
Definition trial_text:list text:=[((YkSr,YkSu),YkT1)].
Lemma trial_text_ok F:texts_ok F trial_text.
Proof. constructor;[exact(YkT2 F)|constructor]. Qed.
End Qecb.
Module Qecc.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW Qbe QbQ Qa5U Qfc QdJL Qii QdJd QdJe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YLE length_state.
Import QdtQ QdtY.
Definition economical:=leaves|+ (strlit "memzero",QdVI.zero) |+ (strlit "memcpy",QdVI.copy).
Lemma economical_ok {F}:@Ydp F(YaN economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaN in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as<-;exact(QdVI.Y0U F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+subst f;injection Lookup as<-;exact(QdVI.zero_bound F ps p sh Decl).
+exact(Yd3Y _ _ _ _ _ Decl Lookup).
Qed.
Import QecZ Qeca Qecb.
Definition compact_tree:list step:=[Row 8 "max" [(0,3);(0,3)];Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];Row 10 "alloc" [(0,256)];Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition buckets lo hi d:=List.fold_left(take[]) (List.app(List.firstn 4 compact_tree) [Row 12 "merkleize" [top;(lo,hi);(0,8);top]]) (economical,[Ylvr lo d;log_row]).
Lemma Ylvt F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->good F(buckets lo hi d).
Proof.
intros A B C;unfold buckets;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[exact(Ylvs F lo d A B C)|constructor;[exact(Ylhs F)|constructor]]].
Qed.
Definition Ylvu:=200000.
Lemma branch F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) -> (let z:=buckets lo hi d in exists k,k<=Ylvu/\ known(fst z)(snd z) (strlit "merkleize") [top;(lo,hi);(0,8);top]=Some(k,(0,0))) ->row_ok F(strlit "merkleize") [top;(lo,hi);(0,8);top] (Ylvu,(0,0)).
Proof.
intros A B C(k&Le&Eq).
destruct(Ylvt F lo hi d A B C)as(G&T).
intros ps p sh Decl s vs M L Sh R r t j E N W.
destruct(known_ok F _ _ G T _ _ _ Eq ps p sh Decl s vs M L Sh R r t j E N W)as(P&Q).
split;[exact(N.le_trans _ k _ P Le)|exact Q].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Ylvu.
Definition Ylvv:row:=(strlit "merkleize",(small_args,(small_price,(0,0)))).
Lemma Ylvw F:row_fine F Ylvv.
Proof.
change(row_ok F(strlit "merkleize") [top;(0,8);(0,8);top] (Ylvu,(0,0))).
intros ps p sh Decl s vs M L Sh R.
assert(C:forall v,ranged(0,8)v->ranged(0,1)v \/ranged(2,2)v \/ranged(3,4)v \/ranged(5,8)v).
{ intros[[w]| |]H;[|left;exact I|left;exact I].
change(inside(0,8)(w2n w))in H;apply YkX5 in H;[|lia].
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
Proof. apply YkWz;exact(Ylvw F). Qed.
Definition tree_state:state2:=(economical,Ylvv::snd Qdte.tree_state).
Lemma compact_good F:good F tree_state.
Proof. split;[apply economical_ok|constructor;[apply Ylvw|exact(proj2(Qdte.compact_good F))]]. Qed.
End Qecc.
Module Qecd.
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
Import QdXt.
Import QdXu QdXx QdXy.
Import QdXz QdY3 QoU.
Import QdJe Qfc QdtX Qecc.
Local Transparent Yi guestAst.
Lemma vector_decl:Yj1(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Yfq 100);(strlit "heap_release",Yfq 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlCC);(strlit "memzero",YlCC)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YhwT F).
- exact(YhwU F).
- exact(Ylhr F).
- exact(small_good F).
- exact(YlCD F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQC F)).
- exact(YlCD F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQE F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(YkX0 F(strlit "htr_bytes_vector") [top;(0,96);top]500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply YkX5 in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlCC;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,Ylvu,after in*;lia|apply R;[unfold small_price,Ylvu,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import Qbe QbQ QdtQ Qii QdtY.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Ydp F(YaN fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(economical,vector_row::snd tree_state)_)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaN fast_leaves)Ylhf.
End Qecd.
Module Qece.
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
Import Qe3 QU QT QN QQ QaO QdP QdKR QdKS QJ QaN QdPa.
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
Import QU QT Qbe Qb5 Qap QQ QN QbQ QbY QaA.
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
Import Qgr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdtR Qdtd QdtT QdtW Qecd.
Definition selected_call f:prog 64:=Call(Some(None,None))f YUq.
Definition selected_price f:=Ydr(YaN fast_leaves)(selected_call f).
Import ListNotations.
Definition single_fee:N:=Eval vm_compute in 60+List.fold_right N.max 0(List.map(fun f=>match selected_price(strlit f)with Some k=>k|None=>0 end) ["htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
Print single_fee.
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YW6=Some f -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YFm w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YF rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(Ydr _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaD YF(selected_call f)s)as(j&J).
destruct(Ylhn YUq w f YW6 s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(Ykum YUq w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(YeF _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
Lemma one_kind {F} w f:pick w YW6=Some f ->List.In(f,1%nat)YTZ -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->forall s:state 64 F,mapped s->Ya s YFm w->Qb5.Ybr s request_loop(Ylhh rg rb single_fee).
Proof.
intros P In Bound;refine(Ylhi rg rb single_fee(fun u:state 64 F=>Ya u YFm w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(Ykum YUq w f _ a Ka P)in E.
refine(Ykd9 YTZ f YUq i_key(Var Local Ykub)32 1(fun u=>Ya u YFm w)Ykd2 In(proj2 QdPa.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybf YFm(counted_call f YUq i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(YkdA _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
Definition dispatch_loop_cost:=Ylhh rg rb single_fee.
Definition Ylvx {F}(s:state 64 F):=exists c,c<=4/\Ya s YFm(n2w c).
Lemma request_loop_work {F}(s:state 64 F):mapped s->Ylvx s->Qb5.Ybr s request_loop dispatch_loop_cost.
Proof.
intros M(c&B&K).
assert(C:c=0 \/c=1 \/c=2 \/c=3 \/c=4)by lia.
destruct C as[->|[->|[->|[->| ->]]]].
- exact(one_kind(n2w 0) (strlit "htr_deposit")eq_refl YkuU ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl YkuV ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 2) (strlit "htr_cons")eq_refl YkuW ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 3) (strlit "htr_bdep")eq_refl YkuX ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 4) (strlit "htr_bexit")eq_refl YkuY ltac:(vm_compute;discriminate)s M K).
Qed.
End Qece.
Module Qecf.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QN QQ.
Open Scope N_scope.
Import Qb5 Qbe QJ QU Qmz.
Import Ast.
Local Opaque Yi evaluate source_work.
Definition keyed {F} k w p n:=forall s:state 64 F,mapped s->Ya s k w->Ybr s p n.
Lemma Ylvy {F} k w c a b x sh f args tail: @Ydp F c->c f=Some a->x<>k->@keyed F k w tail b-> @keyed F k w(DecCall x sh f args tail) (YF(DecCall x sh f args tail)+(a+b)).
Proof.
intros Env Price Ne Rest s M K.
apply QdZV.bound_call_args;[exact M| |].
- intros vs p ls rt A L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q ret]]|]eqn:D;[|discriminate].
destruct(andb _ _);[|discriminate];injection L as<- _ _.
intros r t j;exact(Env _ _ _ _ _ D Price(set_locals ls(dec_clock s))r t j M).
- intros v u Mu;apply Rest;[exact Mu|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
Lemma Ylvz {F} k w b x sh e tail:x<>k->@keyed F k w tail b-> @keyed F k w(Dec x sh e tail) ((1+operand_steps e)+b).
Proof.
intros Ne Rest s M K r t j E G W;refine(YpU _ _ _ _ _ _ _ _ _ _ E G W).
intros v _ u o h;apply Rest;[exact M|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
End Qecf.
Module Qecg.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY QT QN.
Open Scope N_scope.
Import Qbe QJ Qq5.
Import Ast.
Import QbQ Qece Qecf QdPa Qecd.
Local Opaque Yi evaluate source_work.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaN fast_leaves)Ykun with Some n=>n|None=>0 end.
Print list_fee.
Lemma list_work {F} c:c<=4->@keyed F YFm(n2w c)Ykun list_fee.
Proof.
intro C.
assert(Weaken:forall b,@keyed F YFm(n2w c)Ykun b->b<=list_fee->@keyed F YFm(n2w c)Ykun list_fee).
{ intros b Q B s M K r t j E G W;exact(N.le_trans _ _ _(Q s M K r t j E G W)B). }
eapply Weaken.
- unfold Ykun;cbn[Yh guestFn_htr_request_list body].
eapply Ylvy;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply Ylvy;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply Ylvz;[discriminate|].
intros s M K;eapply YGP;[exact M| |].
+exact(request_loop_work s M(ex_intro _ c(conj C K))).
+eapply YeF;[exact fast_sound|vm_compute;reflexivity].
- vm_compute;discriminate.
Qed.
End Qecg.
Module Qech.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QN QQ Qbu.
Open Scope N_scope.
Import Qb5 QJ QU.
Import Ast.
Import QdPa Qec5.
Local Opaque Yi evaluate source_work.
Section Sites.
Variable list_fee:N.
Hypothesis list_work:forall {F} c,c<=4->forall s:state 64 F,mapped s->Ya s YFm(n2w c)->Ybr s Ykun list_fee.
Import lemmas.
Definition Ylw0(p:prog 64):option N:=match p with|panLang.Call(Some(None,None))f(Const w::_) =>if bool_decide(f=strlit "htr_request_list")then if w2n w<=? 4 then Some(YF p+list_fee)else None else None|_=>None end.
Lemma Ylw1 {F} p n:Ylw0 p=Some n->@Yb9 F YF p n.
Proof.
destruct p;try discriminate;unfold Ylw0.
repeat match goal with|- (match ?x with _=>_ end) =_ ->_=>destruct x eqn:?;try discriminate end.
intro H;injection H as<-.
match goal with B:bool_decide(?f=strlit "htr_request_list")=true|- _=>apply bool_decide_spec in B;subst f end.
match goal with L:(w2n _<=? 4)=true|- _=>apply N.leb_le in L end.
intros s r t k M;refine(YlvB _ _ _ _ M _ r t k).
intros body ls rt(vs&Args&Look&_);rewrite(proj1 M)in Look.
lazymatch type of Args with context[panLang.Const ?w] =>destruct(QdKR.Ykcv _ _ _ _ _ _ _ _ 0%nat YFm One w QdPb.Ykut Look eq_refl(QdKR.Ykcn s _ _ 0%nat(panLang.Const w)_ Args eq_refl eq_refl))as(-> &K);refine(list_work(w2n w)ltac:(assumption) (set_locals ls(dec_clock s))M _);rewrite n2w_w2n;exact K end.
Qed.
End Sites.
End Qech.
Module Qeci.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QN Qbu.
Open Scope N_scope.
Import QJ.
Import Ast.
Import QbQ Qecd QBt.
Local Opaque Yi evaluate source_work.
Import Qecg.
Import lemmas.
Import Qech.
Definition total_requests:=Eval vm_compute in match call_site_quote(Ylw0 list_fee) (YaN fast_leaves)QdPb.requests with Some n=>n|None=>0 end.
Print total_requests.
Lemma requests_work {F}:@Yb9 F YF QdPb.requests total_requests.
Proof. refine(Yaam(Ylw0 list_fee) (Ylw1 list_fee(@list_work))_ fast_sound _ _ _);vm_compute;reflexivity. Qed.
End Qeci.
Module Qecj.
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
Import Qe3 QT QN QdP QdKR QdKS QJ QaN QdPa.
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
Import QT Qbe Qap QN QbQ Qbu QbY.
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
Import Qg1 Qap QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdtR Qecd.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(Ylhh g b)(Ydr(YaN fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YTZ ->List.nth_error args j=Some Ylhg ->leaf_loop_fee g(counted_call f args i_key)=Some price -> @Yb9 F YF(While g(counted_call f args i_key)) (YF(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(Ydr _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(Ylhi g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(YeF _ fast_sound _ _ Q a x y i Ma).
- apply(Ykd9 YTZ f args i_key(Var Local Ykub)32 j);[exact Ykd2|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(YkdA _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
End Qecj.
Module Qeck.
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
Import Qe3 QT QN QQ QdP QdKR QJ QaN QdPa.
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
Import QT Qbe QQ QN QbQ QbY.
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
Import QG Qg1 QN QT QQ QJ Qah QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QdPb.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe3 QbY QT QN QQ QdW QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QdJR QJ QcL Qdtc Qdtl Qdtm Qecd Qeci Qgr Qaw Qah.
  Import Qecj.
Definition is_tx(b:prog 64):bool:=match b with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some QecY.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee(YaN fast_leaves)payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root(start:state 64 F):Yik root start(YaN fast_leaves).
Proof. intros f ps p sh n D Q;apply YdP;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:QecY.funded start.
Lemma tx_loop_reached:Yb0 QG.entry_call start YliV QecY.fee.
Proof. exact(QecY.tx_priced start Ms Base Fund). Qed.
Lemma payload_reached:Yb0 QG.entry_call start payload thin_payload_fee.
Proof.
refine(YVI _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=QecY.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply YdP;change(leaf_loop_fee(Ykuf YliW) (loop_part YliW)=Some price)in P.
exact(root_loop(Ykuf(site Ykue payload))_(Ykug(site Ykue payload))_ price YkuT(proj2(proj2(proj2 Ykuh)))P).
Qed.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:Yik QG.entry_call start(YaN thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaN,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct Ykv2 as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply YdP,requests_work. }
apply YdP;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match Ydr(YaN thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->QecY.funded(set_clock k s0) ->Yb0 QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D Fund.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yab _ _ _ D)as B.
refine(YND _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B Fund)_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
Print thin_payload_fee. Print thin_merkle.
End Qeck.
Module Qecl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qan QlJ Qcm Qlq QG QcS Qke QaJ Qci QgF QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaJ Qav QPU.
Import alignment.
Import QtB Qan QlJ QcS Qcm.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(f=strlit "nodedb_build") &&bool_decide(k=strlit "nodedb")|_=>false end.
Example early_array_exclusion:forallb(YaG transaction_array_mark YKB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site transaction_array_mark YKB a=true ->transaction_array_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaS _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem transaction_sponge_workspace {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->Yb5 u Yc2 Yc1 YG.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays Ygu _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays Yne _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays YnI _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y9K entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Example array_writers_exclusion:forallb(YaG transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(YaG transaction_array_mark YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->YgD u.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Ygu YoI)x p u)in Tail end.
destruct(Ya4 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaS transaction_array_mark YjP array_init_exclusion Ygu(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Ygu,?st)=(None,?a) |- _=>pose proof(YyQ st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgD a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YVO YoI a 0)by(apply(Yb2H YoI a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YoI a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcy YoI a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End Qecl.
Module Qecm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP Qecl.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qbo Qecl.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaG transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start YgX d/\evaluate(YgX,d)=(None,c) /\reached Yom c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq YgX Yom).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ array_excluded_callers YgX _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End Qecm.
Module Qecn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP QaY Qecl QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qbo QaHf QaHi Qecm QaHg QaHh.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1l.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F)p si low:mapped c ->Ya c(strlit "si")si ->YaK low(globals c) ->reached Yom c p u ->transaction_array_mark p=true ->exists h t root,Ya h(strlit "si")si/\Ya h(strlit "root")root/\memory h=memory c/\ low<=w2n root/\Yn h(Yac root(n2w 32)) /\w2n root+32<=w2n(Yac root(n2w 32)) /\ w2n(Yac root(n2w 32))<=w2n Yy/\reached Yom c payload_hash_call h/\ evaluate(payload_hash_call,h)=(None,t) /\reached Ya1l t p u.
Proof.
intros M Si(root&Ptr&Low&Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
unfold Yom in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaS _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&Tick)end.
injection Args as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as B S T;rewrite<- B,<- S in*|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdU st z(n2w 32)v C eq_refl Run)as(r&Hp&Room&Ceiling& -> &Mem&G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Fit);change(w2n root+32<=w2n(Yac root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in*end.
assert(Here:reached Yom c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YJ _ _ C _ _ Here).
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(q&v&Step&More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+lazymatch type of More with reached ?body ?st _ _=>pose proof(YaS _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaT|];split;[exact Mem|];split;[exact Low|];split.
*unfold h,Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
*split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End Qecn.
Module Qeco.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS Qac QaP Qecl QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qah Qbo QaHf QaHi Qecm QaHg QaHh QoF Qfm Qfa Qcg QbH.
Example post_decoder_floor_checks:excludes_site YmN YmT Yom=true/\ check_marks[]Yom=true/\Yg2 Yom=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F)p low:code c=Yi ->YaK low(globals c) ->reached Yom c p u ->transaction_array_mark p=true ->YaK low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit&Marks&Pure).
refine(YnV Yom c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)Yom c q y C NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists d c base,reached QG.entry_call(set_clock k s0)YgX d/\evaluate(YgX,d)=(None,c) /\ reached Yom c p u/\ Yn d base/\ let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya c(strlit "si")si/\memory c si=panSem.Word(Yac si(n2w 96)) /\ memory c(Yac si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n array/\ w2n si+96<=w2n array/\w2n(Yac si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark)as(d&c&At&Run&Suffix).
destruct(Yc39 input ctxt s0 k d c D At Run)as(base&Ptr&Local&Obj&Raw&Gap).
destruct(Yc3N input ctxt s0 k d c D At Run)as(other&Ptr2&Floor).
unfold Yn in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as<-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At)))as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark)as(hp&H&Bound&_).
unfold Yn in Arr;rewrite Arr in H;injection H as<-.
unfold Yc3J in Bound;apply N.max_lub_iff in Bound as(B1&B2);unfold Yc3F in B2.
exists d,c,base;repeat split;assumption||lia.
Qed.
End Qeco.
Module Qecp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIJ QaII QaIo QaIH QgJ QaIp QaIq QaIr.
End Qecp.
Module Qecq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIJ QaII QaIo QaIH QgJ QaIp QaIq QaIr QaIs QaIt.
Import QaIv QaIw QaIx QaIy Qecp QaIz QaIu.
End Qecq.
Module Qecr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIJ QaII QaIo QaIH QgJ QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw QaIx QaIy QaIz QaJ0 QaLP Qecq.
End Qecr.
Module Qecs.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP Qecl.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qbo Qecl.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaG transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start YgX d/\evaluate(YgX,d)=(None,c) /\reached root start Yom c/\reached Yom c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq YgX Yom).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ array_excluded_callers YgX _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|split;[eapply reached_child;[exact At|exact Edge]|exact Tail]].
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End Qecs.
Module Qect.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QaY.
Import asm.
Import Qw4.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qbo.
Definition attempt_mark(p:prog 64):=match p with|Dec k _ _(Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") &&bool_decide(f=strlit "validate_headers") |_=>false end.
Definition Ylw2 f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example attempt_excluded_callers:forallb(YaG attempt_mark Ylw2)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->exists d c,reached root start YgX d/\evaluate(YgX,d)=(None,c) /\reached root start Yom c/\reached Yom c p u.
Lemma crosses_sequence a b:excludes_site attempt_mark Ylw2 a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ attempt_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:attempt_mark(Dec k sh e b)=false ->crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq YgX Yom).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ attempt_excluded_callers YgX _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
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
Import QN QT QJ Qav QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QaY.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qbo QaHf QaHi Qecm QaHg QaHh.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1l.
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
Import QN QT QaN QJ QQ Q4L Q3t Q6z QaX Q3S QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGe QaGz QaGy QaH0 QaN Qgv QaGf QaGg Qac QMc QaGh QaGc QaGa QaGS Q3n Q3S QaLP.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaH4 QaH3 QMc Qw4 QaH7 QaH6 Qkj QaHf QaHC QaH9 Qbo QaHj Qecn QaLP QaIz QaIM Qeco.
Local Opaque guestAst evaluate_decls.
Import QaHi QaHh QaHg Qecr Qecs.
End Qect.
Module Qecu.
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
Import QN QT QU Qaa QaN QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qac Qad Qae Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj QaHf Qah Qaw QaHk Qag QaZ QaUn QaUo Qecn Qecl QaS.
Local Opaque guestAst evaluate_decls.
Import QaUp QaHi QaUs Qcm Qan Qas.
Theorem verify_inherits_input_layout input ctxt s0 k d c p u base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX d ->evaluate(YgX,d)=(None,c) ->reached Yom c p u ->transaction_array_mark p=true ->Yn d base ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->exists t,reached Ya1l t p u/\mapped t/\Y7 t/\Yb5 t Yc2 Yc1 YG/\w2n YG<=w2n si/\w2n si<=w2n pl/\YaK(N.max(w2n si+96)(w2n pl+136))(globals t) /\Ya t(strlit "si")si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word(base+n2w 62)%w/\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YcgO input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaj _ _ Post Yom c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YcgR h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YcgP _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3N input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G',Hfin;rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YcgT h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Ycgh start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&Front&BaseCap).
destruct(Yc39 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(YaAJ si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
exists t;split;[exact Rt|];split;[exact(YI _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold Ya;rewrite(proj1(YyN _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
End Qecu.
Module Qecv.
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
Import QN QT QU QaN Qdc Qbc QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qecm Qecl Qav Qw4 Qbo QbE.
Definition attempt_body:=Yh guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->reached q s p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yat;assumption)Tail Mark)end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaS _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh(s u:state 64 F)si pc ls rt p:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs&Args&Look&_)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->excludes_site transaction_array_mark outside_array_callers handler=true ->forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaS _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->transaction_array_mark(DecCall key sh f[loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaS _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End Qecv.
Module Qecw.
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
Import QN QT QaN QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qkj Qw4 Qecv.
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
Lemma forwards_verify_call:forwards_attempt_input Ya1l.
Proof.
eapply forwards_binding with(child:=Yh guestFn_verify_stateless_new_payload)(rt:=One); [vm_compute;reflexivity|exact forwards_verify_stateless_new_payload|reflexivity|reflexivity].
Qed.
End Qecw.
Module Qecx.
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
Import QN QT QU QaN Qbc QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qecl Qw4 Qbo Qecv QZ Qc8 QUo.
Definition attempt_validation:=match attempt_body with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:attempt_body=Dec(strlit "pl")One(Ykf(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
Lemma attempt_reads_payload {F}(s u:state 64 F)p si pl:reached attempt_body s p u ->transaction_array_mark p=true ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->let v:=set_var(strlit "pl")(ValWord pl)s in reached attempt_validation v p u/\Ya v(strlit "pl")pl/\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>destruct(Yhi _ _ _ H)as(ptr& ->);pose proof(Ym0 _ _ _ _(Ybh _ _ _(n2w 0)Si)H)as X;rewrite(proj1 WORD_ADD_0),M in X;injection X as<- end.
split;[|split;[apply YaT|apply Yat;[discriminate|exact Si]]].
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(a&t&Step&More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya4 _ _ _ _ More)as[(<- &_)|(q&z&Impossible&_)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as<- end;exact More.
Qed.
End Qecx.
Module Qecy.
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
Import QN QT QU QaN Qam QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qecm Qecl Qav Qw4 Qbo QZ Qc8 QUo Qecx QrT.
Definition headers_body:=Yh guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers") [Ykf(strlit "si")72;Ykf(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F)ret:evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->exists n,Ya s(strlit "n")n/\w2n n<=256.
Proof.
intro E;destruct(YNV _ _ _ _ _ _ _ E)as(Test&_).
destruct(YP7 _ _ _ Test)as(x&n&X&N&Le).
cbn[eval]in X;injection X as<-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup(arr n:word 64)pc ls rt:lookup_code Yi(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->pc=headers_body/\ls=(FEMPTY|+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape)))by(vm_compute;reflexivity).
rewrite H;destruct(_&&_)%bool;[intros E;injection E as<- <- <-;repeat split;reflexivity|discriminate].
Qed.
Theorem attempt_passes_headers {F}(s u:state 64 F)p si:code s=Yi ->Ya s(strlit "si")si ->reached attempt_validation s p u ->transaction_array_mark p=true ->exists arr n en mid ret,Yj s si 72=panSem.Word arr/\Yj s si 80=panSem.Word n/\w2n n<=256/\ code en=code s/\memaddrs en=memaddrs s/\memory en=memory s/\globals en=globals s/\Ya en(strlit "arr")arr/\Ya en(strlit "n")n/\ evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\ reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ array_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&_)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Ykf(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(Ykf(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(Yhi _ _ _ A)as(arr& ->);destruct(Yhi _ _ _ B)as(n& ->);injection Args as<-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> &Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;destruct(returning_header_count _ _ _ E)as(v&V&Le);change(Some(ValWord n)=Some(ValWord v))in V;injection V as<- end.
split;[exact(Ym0 _ _ _ _(Ybh _ _ _ _ Si)A)|].
split;[exact(Ym0 _ _ _ _(Ybh _ _ _ _ Si)B)|].
repeat split;assumption||reflexivity.
Qed.
End Qecy.
Module Qecz.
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
Import QN QT QU QaN Qbc QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qecl Qw4 Qecy QQ QtE QaHM QhC QaD Qas.
Import Parameters.
Import QaD ProtectedGlobal.
Import alignment.
Import Qecx Qecy QaVq QaS QlJ Qag.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys:keeps_key(strlit "keccak_st")YUR headers_body&&keeps_key(strlit "keccak_pad")YUR headers_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem header_continuation_input {F}(s u:state 64 F)p si pl raw st pad:mapped s ->Y7 s ->YaK(N.max(w2n si+96)(w2n pl+136))(globals s) ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->memory s si=panSem.Word pl ->memory s pl=panSem.Word raw ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si<=w2n pl ->reached Qecx.attempt_validation s p u ->transaction_array_mark p=true ->exists v,reached headers_after v p u/\mapped v/\Y7 v/\ Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\memory v si=panSem.Word pl/\memory v pl=panSem.Word raw/\ YaK(N.max(w2n si+96)(w2n pl+136))(globals v) /\ FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord pad) /\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory s a).
Proof.
intros M(hp&fp&sp&P&O) (other&Ptr&Floor&Cap)Si Pl Obj Raw St Pad As Ap S B Order Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(attempt_passes_headers s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaH en hp fp sp)by(unfold YaH;rewrite G;exact P).
pose proof(fun a L R Top=>YckP en mid hp fp sp st pad a ret Me Pe O ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
destruct(Keep pl ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&PlMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YI _ en _ _ Run Me)|].
split;[exists fin,fp,sp;auto|];split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
split;[change(memory mid si=panSem.Word pl);rewrite SiMem,Mem;exact Obj|];split;[change(memory mid pl=panSem.Word raw);rewrite PlMem,Mem;exact Raw|].
split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
assert(EnSt:FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st))by(rewrite G;exact St).
assert(EnPad:FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite G;exact Pad).
split;[exact(eq_trans(Yap _ _ Ts(headers_body,en) (proj1 Me)Ks _ _ Run)EnSt)|split;[exact(eq_trans(Yap _ _ Tp(headers_body,en) (proj1 Me)Kp _ _ Run)EnPad)|]].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qecz.
Module Qed0.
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
Import QN QT QU QaN QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qad Qae.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj Qecl Qeco QaS.
Local Opaque guestAst evaluate_decls.
Import Qan Qas Qecu Qecw Qecx Qecy Qecz.
Theorem installed_after_headers input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists base v,let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in reached headers_after v p u/\mapped v/\Y7 v/\Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\ memory v si=panSem.Word pl/\memory v pl=panSem.Word(base+n2w 62)%w/\YaK(N.max(w2n si+96)(w2n pl+136))(globals v) /\ FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord Yc2) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord Yc1) /\ w2n YG<=w2n si<=w2n pl/\ exists d c,reached QG.entry_call(set_clock k s0)YgX d/\evaluate(YgX,d)=(None,c) /\Yn d base/\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory c a).
Proof.
intros D Path Mark Arr.
destruct(array_decoded_storage input ctxt s0 k p u array D Path Mark Arr)as(d&c&base&At&Dec&Suffix&Hp&_&Obj&Raw&_).
destruct(verify_inherits_input_layout input ctxt s0 k d c p u base D At Dec Suffix Mark Hp Obj Raw)as(t&Rt&Mt&Arena& (St&Pad&As&Ap&Pads&Top) &Front&Order&Floor&Si&O&R&Before).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(forwards_verify_call _ t u p si(proj1 Mt)Si Rt Mark)as(b&Rb&Sib&Mem&Gl&Cb&Db).
assert(Mb:mapped b)by(split;[rewrite Cb;apply Mt|rewrite Db;apply Mt]).
assert(Ab:Y7 b)by(destruct Arena as(h&fp&sp&P&Or);exists h,fp,sp;split;[unfold YaH;rewrite Gl;exact P|exact Or]).
assert(Ob:memory b si=panSem.Word pl)by(rewrite Mem;exact O).
destruct(attempt_reads_payload b u p si pl Rb Mark Sib Ob)as(V&Plb&Siv).
lazymatch type of V with reached _ ?en _ _=>set(entry:=en)in*end.
assert(Fb:YaK(N.max(w2n si+96)(w2n pl+136))(globals b))by(rewrite Gl;exact Floor).
destruct(header_continuation_input entry u p si pl(base+n2w 62)%w Yc2 Yc1 Mb Ab Fb Siv Plb Ob ltac:(change(memory b pl=panSem.Word(base+n2w 62)%w);rewrite Mem;exact R)ltac:(change(FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc2));rewrite Gl;exact St)ltac:(change(FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc1));rewrite Gl;exact Pad)As Ap ltac:(lia)ltac:(lia)Order V Mark)as(v&Tail&Mv&Av&Sv&Pv&ObjV&RawV&Fv&Stv&Padv&After).
exists base,v;cbn zeta;repeat first[assumption|split].
exists d,c;split;[exact At|];split;[exact Dec|];split;[exact Hp|].
intros a Low High;rewrite(After a Low High);change(memory b a=memory c a);rewrite Mem;exact(Before a Low High).
Qed.
End Qed0.
Module Qed1.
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
Import QN QT QaN QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qecm Qecl Qav Qw4 Qbo Qecy QrT.
Definition payload_gas_suffix:=match headers_after with|Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _ tail))))))=>tail|_=>panLang.Skip end.
Definition array_suffix {F}(a b:prog 64)(s:state 64 F)p u:code s=Yi ->excludes_site transaction_array_mark outside_array_callers a=true ->reached(Seq a b)s p u ->transaction_array_mark p=true ->exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
Lemma guard_zero_on_fallthrough {F} g tag arg(s t:state 64 F):evaluate(If g(Raise tag arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst;reflexivity|].
cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
End Qed1.
Module Qed2.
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
Import QN QT QU QaN Qdc Qbc QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qecm Qecl Qav Qw4 Qbo QZ Qc8 QUo QaNR QrT Qed1 QaW6.
Definition gas_limit_args:= [Ykf(strlit "pl")88;Ykf(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
Theorem transaction_database_frame {F}(s u:state 64 F)p pl limit:code s=Yi ->Ya s(strlit "pl")pl ->Yj s pl 88=panSem.Word limit ->reached payload_gas_suffix s p u ->transaction_array_mark p=true ->exists v,reached db_bindings v p u/\memory v=memory s/\globals v=globals s/\Ya v(strlit "pl")pl/\5000<=w2n limit/\ memaddrs v=memaddrs s/\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Slot Path Mark;rewrite gas_limit_to_database in Path;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(b&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ array_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Clock)end.
cbn[gas_limit_args extra.OPT_MMAP]in Args;destruct(eval s(Ykf(strlit "pl")88))as[a|]eqn:A;[|discriminate Args];destruct(eval s(Ykf(strlit "parent")104))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yhi _ _ _ A)as(lim& ->);destruct(Yhi _ _ _ B)as(parent& ->).
pose proof(Ym0 _ _ _ _(Ybh _ _ _(n2w 88)P)A)as L;change(Yj s pl 88=panSem.Word lim)in L;rewrite Slot in L;injection L as<-.
assert(Fn:FLOOKUP Yi(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(Yckp,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
match goal with Body:evaluate(Yckp,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(Yckv en mid parent rv C eq_refl Body)as Data;assert(Cb:code bound=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C));assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv)by(unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(array_suffix gas_ok_gate db_bindings bound p u Cb eq_refl Tail Mark)as(v&Passed&R).
pose proof(guard_zero_on_fallthrough _ _ _ _ _ Passed)as Test.
match goal with Body:evaluate(Yckp,?en)=(Some(panSem.Return ?rv),?mid)|-_=>assert(NZ:rv<>ValWord(n2w 0))by(intros Zero;rewrite Zero in Value;cbn[gas_ok_gate eval loc]in Test;rewrite Value in Test;discriminate Test);pose proof(Ycks en mid limit rv eq_refl NZ Body)as Min end.
pose proof(YcQo _ _ _ _ _ Passed)as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply Yat;[discriminate|exact P]|split;[exact Min|]].
split;[match goal with Body:evaluate(Yckp,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body))end|].
intros l Ne;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qed2.
Module Qed3.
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
Import QN QT QaN QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qecm Qecl Qav Qw4 Qbo Qecv Qecy QyW QrT Qed1.
Definition layout_view {F} (s:state 64 F)l g:= (FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path(b:prog 64) :=forall F(s u:state 64 F)p,code s=Yi ->reached b s p u ->transaction_array_mark p=true ->exists v,reached payload_gas_suffix v p u/\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(Ya4 _ _ _ _ R)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark)as(v&V&H)end.
exists v;split;[exact V|];intros l g N P B G;rewrite(H l g N P B G);destruct Ne as[->| ->];unfold layout_view;cbn[set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_prefix a b:excludes_site transaction_array_mark outside_array_callers a=true -> (forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->gas_layout_path b ->gas_layout_path(Seq a b).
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
intros X G P;apply layout_prefix;[exact X| |exact P];intros F s t E;destruct(YcQs _ G _ _ _ E(or_introl eq_refl))as(_& ->);red;reflexivity.
Qed.
Theorem header_gas_layout:gas_layout_path headers_after.
Proof.
unfold headers_after,Qecx.attempt_validation,attempt_body,Yh,guestFn_run_attempt;cbn iota.
apply layout_decl;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_decl;[auto|].
apply layout_global;[auto|];apply layout_global;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_guard;[reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End Qed3.
Module Qed4.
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
Import QN QT QU Qaa QaN QJ QQ Qad QaX Qa4 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj Qecl QaS.
Local Opaque guestAst evaluate_decls.
Import Qan Qas Qed0 QaW5 Qed2 Qed3.
Theorem Ylw3 input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->declaredGasLimit input<=200000000 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists base b,let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in reached db_bindings b p u/\mapped b/\Y7 b/\Ya b(strlit "si")si/\Ya b(strlit "pl")pl/\ YaK(N.max(w2n si+96)(w2n pl+136))(globals b) /\ FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc2) /\ FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc1) /\w2n YG<=w2n si<=w2n pl/\ Yj b pl 88=panSem.Word(n2w(declaredGasLimit input)) /\5000<=declaredGasLimit input/\ exists d c,reached QG.entry_call(set_clock k s0)YgX d/\evaluate(YgX,d)=(None,c) /\Yn d base/\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory b a=memory c a).
Proof.
intros D Cap Path Mark Arr;destruct(installed_after_headers input ctxt s0 k p u array D Path Mark Arr)as(base&h&Rest&M&Arena&Si&Pl&Obj&Raw&Floor&St&Pad&Order&d&c&Site&Dec&Hp&Saved).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(header_gas_layout _ h u p(proj1 M)Rest Mark)as(v&R&View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal(fun x=>fst(fst(fst x))) (View l(strlit "heap_ptr")N P ltac:(discriminate)ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal(fun x=>snd(fst(fst x))) (View(strlit "si")g ltac:(discriminate)ltac:(discriminate)B N)). }
pose proof(View(strlit "si")(strlit "heap_ptr")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Fixed.
pose proof(f_equal(fun x=>snd(fst x))Fixed)as Mem;change(memory v=memory h)in Mem.
pose proof(f_equal snd Fixed)as Dom;change(memaddrs v=memaddrs h)in Dom.
assert(Cv:code v=Yi)by(rewrite<-(Ymf _ _ _ _ R),(Ymf _ _ _ _ Rest);apply M).
assert(Pv:Ya v(strlit "pl")pl)by(unfold Ya;rewrite L by discriminate;exact Pl).
pose proof(Ycko input ctxt s0 k d c base D Site Dec Hp)as Gas;cbn zeta in Gas;fold si pl in Gas.
assert(Limit:Yj v pl 88=panSem.Word(n2w(declaredGasLimit input))).
{ unfold Yj in*;rewrite Mem,Saved;[exact Gas| |];destruct Floor as(hp&_&Span&Hi);rewrite Yo by(change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(transaction_database_frame v u p pl _ Cv Pv Limit R Mark)as(b&Rb&Mb&Gb&Pb&Min&Db&Lb).
rewrite w2n_n2w,N.mod_small in Min by(change(declaredGasLimit input<18446744073709551616);lia).
exists base,b;cbn zeta;fold si pl;split;[exact Rb|].
assert(Cb:code b=Yi)by(rewrite<-(Ymf _ _ _ _ Rb),(Ymf _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ destruct Arena as(hp&fp&sp& (H&Fp&Sp) &A);exists hp,fp,sp;split;[unfold YaH;rewrite Gb;repeat rewrite G by discriminate;auto|exact A]. }
split;[unfold Ya;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|].
split;[destruct Floor as(hp&H&Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;split;[exact St|];split;[exact Pad|];split;[exact Order|].
split;[unfold Yj in*;rewrite Mb;exact Limit|];split;[exact Min|].
exists d,c;repeat first[assumption|split];intros a Lo Hi;rewrite Mb,Mem;apply Saved;assumption.
Qed.
End Qed4.
Module Qed5.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIH QaV QJd QG Qbg Qecl QaW7 Qbo QbE.
Definition Ylw4:=Qecl.transaction_array_mark.
Definition db_off:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example db_unique_check:forallb(YaG Ylw4 db_off)(functions guestAst)=true/\ YeI(fun p=>negb(separated Ylw4 db_off p))QG.entry_call=[] /\ YdWW Ylw4 db_off db_bindings=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylw5 {F}(s t:state 64 F):code s=Yi ->reached db_bindings s db_bindings t ->s=t.
Proof.
intros C Path;destruct db_unique_check as(Closed&_&Safe).
destruct(Ya4 _ _ _ _ Path)as[(_&E)|(a&x&Child&Tail)];[exact E|].
pose proof(YdWY _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(YaS _ _ Closed _ _ _ _(YfB _ _ _ _ C Child)Off Tail);discriminate.
Qed.
End Qed5.
Module Qed6.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ.
Import QIH QaV QJd QG Qbg Qecl QaW7 Qed5 QKd.
Definition pre_tx f:=negb(bool_decide(f=strlit "execute_block" \/f=strlit "process_transaction")).
Definition watch:=QKd.transaction_array_mark.
Lemma Ylw6:forallb(cut_entry Ylw4 watch pre_tx)(functions guestAst)=true/\ Yft Ylw4 watch pre_tx QG.entry_call=true/\ YeI Ylw4 QG.entry_call=[db_bindings].
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qed6.
Module Qed7.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIH QaV QJd QG Qbg QaW7 Qbo QbE Qed5 Qed6 QgX.
Definition Ylw7:=Yh guestFn_nodedb_build.
Definition Ylw8(p:prog 64):=match p with|Dec k _ _(Seq(While _ _) (DecCall t _ f _ _))=>bool_decide(k=strlit "cap") &&bool_decide(f=strlit "htab_new") |_=>false end.
Definition Ylw9 f:=db_off f&&negb(bool_decide(f=strlit "nodedb_build")).
Definition YlwA f:=negb(bool_decide(f=strlit "nodedb_build")).
Lemma YlwB:forallb(cut_entry Ylw4 Ylw8 YlwA)(functions guestAst)=true/\ Yft Ylw4 Ylw8 YlwA QG.entry_call=true/\ Yft Ylw4 Ylw8 YlwA Ylw7=false/\ forallb(YaG Ylw8 Ylw9)(functions guestAst)=true/\ YdWW Ylw8 Ylw9 Ylw7=true/\ excludes_site Ylw8 Ylw9 YcQV=true/\Ylw8 Ylw7=true.
Proof. repeat split;try(vm_compute;reflexivity). Qed.
Lemma YlwC {F}(s t:state 64 F):code s=Yi ->reached Ylw7 s Ylw7 t ->s=t.
Proof.
intros C Path;destruct YlwB as(_&_&_&Closed&Safe&_&Hit).
destruct(Ya4 _ _ _ _ Path)as[(_&E)|(a&x&Child&Tail)];[exact E|].
pose proof(YdWY _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(YaS _ _ Closed _ _ _ _(YfB _ _ _ _ C Child)Off Tail);congruence.
Qed.
Lemma YlwD {F}(start u:state 64 F):code start=Yi ->reached QG.entry_call start Ylw7 u ->exists b,reached QG.entry_call start db_bindings b/\reached db_bindings b Ylw7 u.
Proof.
intros C At;destruct YlwB as(Check&Init&Bad&_).
destruct(Yfz _ _ _ Check _ _ _ _ C Init Bad At)as(q&b&Mark&Seek&Next).
pose proof(Yc3 Ylw4 _ _ _ _ C Seek Mark)as Z;rewrite(proj2(proj2 Ylw6))in Z;destruct Z as[<-|[]].
exists b;auto.
Qed.
End Qed7.
Module Qed8.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeH.
Lemma capacity_test_value {F}(s:state 64 F)n cap:Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")cap ->2*n+2<dimword 64 ->eval s Ya4a=Some(ValWord(if w2n cap<? 2*n+2 then n2w 1 else n2w 0)).
Proof.
intros N C Fit;cbn[Ya4a YRg Yh guestFn_nodedb_build body eval extra.OPT_MMAP];rewrite C,N.
change(Some(@ValWord 64(if word_cmp Lower cap((n2w 2*n2w n)+(n2w 2+n2w 0))%w then n2w 1 else n2w 0))=Some(ValWord(if w2n cap<? 2*n+2 then n2w 1 else n2w 0))).
cbn[word_cmp];try rewrite(proj1 WORD_ADD_0);try rewrite word_mul_n2w,word_add_n2w;rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit.
destruct(w2n cap<? 2*n+2);reflexivity.
Qed.
Theorem YlwE {F}(s t:state 64 F)n cap ceiling:Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")cap ->2*n+2<dimword 64 ->w2n cap<=ceiling ->2*(2*n+2)<=ceiling ->ceiling<dimword 64 ->(exists j:N,w2n cap=2^j) ->evaluate(YRg,s)=(None,t) ->exists final,Ya t(strlit "cap")final/\2*n+2<=w2n final<=ceiling/\(exists j:N,w2n final=2^j) /\Ya t(strlit "n")(n2w n).
Proof.
intros Len Cap Fit Hi Max Fits;remember(clock s)as fuel;revert s cap Heqfuel Len Cap Hi;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s cap ->Len Cap Hi Pow Run;change(evaluate(While Ya4a(Ya4T(strlit "cap")),s)=(None,t))in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(capacity_test_value s n cap Len Cap Fit)in Run.
destruct(N.ltb_spec(w2n cap)(2*n+2))as[Small|Room].
- cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite(Ya4U(dec_clock s)(strlit "cap")cap Cap)in Run.
eapply(IH(clock s-1)ltac:(lia) (set_var(strlit "cap")(ValWord(word_lsl cap 1))(dec_clock s)) (word_lsl cap 1)eq_refl);[apply Yat;[discriminate|exact Len]|apply YaT| | |exact Run].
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qbc Qao Qbb Qgv QdP.
Import Q6y.
Import alignment.
Import Parameters.
Import Q8m QaBZ Qab Qh8 Qbb QaP.
Import Parameters.
Import QaNF QeH.
Lemma YlwF {F}(s t:state 64 F)n:Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")(n2w 4) ->n<1073741824 ->evaluate(YRg,s)=(None,t) ->exists cap,Ya t(strlit "cap")(n2w cap) /\2*n+2<=cap<=4294967296/\(exists j:N,cap=2^j) /\Ya t(strlit "n")(n2w n).
Proof.
intros N C Limit E;destruct(YlwE s t n(n2w 4)4294967296 N C ltac:(change(2*n+2<18446744073709551616);lia)ltac:(change(4<=4294967296);lia)ltac:(lia)ltac:(vm_compute;reflexivity)ltac:(exists 2;reflexivity)E)as(w&Out&Bounds&Len).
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
Import QN QT QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QN Qbc QeH.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeH.
Import Parameters SourceSemantics.
Import QJ.
Import alignment.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeH.
Import Parameters SourceSemantics.
End Qed8.
Module Qed9.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qa09 QeH.
Import Parameters SourceSemantics.
Import QQ QaA Qdyv QaHZ QaHa Qmz Qb5 Qyf.
Import extra.
Import QbY Qe3 Qap QaNG Qed8 Qdyw QJ Qaj QaEU Qad Qae.
Lemma YlwG {F} key sh f args tail a b(s:state 64 F) (post:panSem.v 64 ->state 64 F ->Prop) :mapped s -> (forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->QJ.entry_call s f args body ls ret ->let entry:=set_locals ls(dec_clock s)in Qb5.Ybr entry body a/\ forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) ->post v u) -> (forall(u:state 64 F)v,mapped u ->post v u ->Qb5.Ybr(set_var key v(set_locals(locals s)u))tail b) ->Qb5.Ybr s(DecCall key sh f args tail) (YF(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _)eqn:Ar;[|injection W as<-;lia];destruct(clock s=?0)eqn:Tick;[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaD YF callee_body entry)as[j J];rewrite J in W;lazymatch entry with set_locals ?ls _=>assert(Site:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|];split;[unfold lookup_code;rewrite(proj1 M),L,Ar;reflexivity|apply N.eqb_neq;exact Tick]);destruct(call ps body ret ls eq_refl Site)as[paid returns]end;pose proof(paid res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
clear Ar Args Tick.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(YaD YF tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(cont u _ mid(returns _ _ R)o final z T good H)end.
injection W as<-;lia.
Qed.
  Lemma YlwH {F}(s:state 64 F)tab keys nodes order cap n:sourceBase<=w2n tab ->2*n+2<=cap ->YKO s tab keys nodes order cap 0 ->(exists j:N,cap=2^j) ->n<=1048575.
Proof.
intros Low Enough Index(j&Pow).
destruct Index as[(_&_& (( (A&B&C) &D&E&_) &_))|(pos&next&_&Bound&_)];[|lia].
change(w2n order+(cap+1)*8<=2952790016)in C.
change(2701131776<=w2n tab)in Low.
destruct(N.lt_ge_cases j 22)as[L|H].
- assert(2^j<=2^21)by(apply N.pow_le_mono_r;lia);lia.
- assert(2^22<=2^j)by(apply N.pow_le_mono_r;lia);lia.
Qed.
Theorem YlwI {F}(s:state 64 F)tab n:mapped s ->Yn s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->Ya s(strlit "n")(n2w n) ->n<1073741824 ->Ybr s(Yh guestFn_nodedb_build)returning_price.
Proof.
intros M Hp Range Al Nn Small r t k E Nt W;change(k<=db_count_price 1048575);unfold db_count_price.
apply(YpU(strlit "cap")One(panLang.Const(n2w 4)) (Seq YRg Ya6E)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-;set(en:=set_var(strlit "cap")(ValWord(n2w 4))s).
intros fin0 out0 k0;refine(YyC YRg Ya6E en _ _ _ _ out0 fin0 k0).
- intros o u h;exact(@Yc2e F en o u h M).
- intros mid Made;pose proof(YI _ en _ _ Made M)as Mm.
destruct(YlwF en mid n ltac:(unfold en;apply Yat;[discriminate|exact Nn])ltac:(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Small Made)as(cap&Cp&Bounds&Pow&Fixed).
pose proof(Ygj(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H))YRg eq_refl en mid None(proj1 M)Made)as Data.
pose proof(f_equal snd Data)as G;change(globals mid=globals s)in G.
assert(Ptr:Yn mid tab)by(unfold Yn;rewrite G;exact Hp).
apply(YlwG _ _ _ _ db_iter _ _ mid(fun _ _=>n<=1048575));[exact Mm| |].
+intros ps b sh ls D(vs&Args&Look&_);split.
*intros o u h;exact(Yc2j _ _ _ _ 163065 D eq_refl(set_locals ls(dec_clock mid))o u h Mm).
*intros v u Call;cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst b ls sh.
lazymatch type of Call with evaluate(_,?entry)=_=>set(c:=entry)in*end.
destruct(YcQN c u tab n cap v Mm Ptr Range Al eq_refl eq_refl Bounds Call)as(_& (keys&nodes&order&Index) &_).
exact(YlwH u tab keys nodes order cap n(proj1 Range) (proj1 Bounds)Index Pow).
+intros u val Mu Bound o z h Run Ok Work.
pose proof(counted_database_iter(set_var(strlit "t")val(set_locals(locals mid)u)) (n2w n)Mu ltac:(apply Yat;[discriminate|exact Fixed])o z h Run Ok Work)as Cost.
rewrite w2n_n2w,N.mod_small in Cost by(change(n<18446744073709551616);lia).
refine(N.le_trans _ _ _ Cost _);unfold db_iter_price,counted_database_work;repeat apply N.add_le_mono_l.
apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,Bound.
Qed.
End Qed9.
Module QedA.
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
Import Qa0B.
Import Parameters SourceSemantics.
Import QQ QaZ QaA Qb5 Qdyw QZ QUo Qc8 QJ Qa0B.
Definition witness_database_args off:=[Ykf(strlit "si")off;Ykf(strlit "si")(off+8)].
Import Qed9 Qdyw QaNK.
Import alignment.
Theorem YlwJ {F}(s:state 64 F)si off n p ls rt high st pad out:Yse s high st pad out ->mapped s ->Ya s(strlit "si")si ->Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))p returning_price.
Proof.
intros((tab&fp&sp& (Hp&_) &Base&Limit&A0&B0&C0&Al&_) & (hp&Ptr&End&Cap) &St&Pad&Out)M Si Cell Small(vs&Args&Look&Fuel);rewrite Hp in Ptr;injection Ptr as<-;apply aligned_iff in Al;cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(Ykf(strlit "si")off))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(Ykf(strlit "si")(off+8)))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yhi _ _ _ B)as(count& ->).
pose proof(Ym0 _ _ _ _(Ybh _ _ _(n2w(off+8))Si)B)as Match.
change(Yj s si(off+8)=panSem.Word count)in Match;rewrite Cell in Match;injection Match as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;destruct(_&&_)%bool in Look;[injection Look as P L T;subst p ls rt|discriminate].
lazymatch goal with|- Qb5.Ybr ?entry _ _=>set(en:=entry)in*end.
assert(Count:Ya en(strlit "n")(n2w n))by reflexivity.
exact(YlwI en tab n M Hp(conj Base Cap)Al Count Small).
Qed.
End QedA.
Module QedB.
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
Import Qa0B.
Import Parameters SourceSemantics.
Import QQ QaZ QaA Qaa Qb5 QZ QJ Qa0B QaND.
Import alignment.
Import QaNK QaNL Qbo Qav Qed7 Qdyw QgX QbE Qaf QedA.
Lemma witness_step {F}(s u:state 64 F)off key q si n high st pad out:mapped s ->Yse s high st pad out ->Ya s(strlit "si")si ->Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s Ylw7 u ->Ybr u Ylw7 returning_price \/exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\ reached q(set_var key ret(set_locals(locals s)t))Ylw7 u.
Proof.
intros M W Si Cell Small At.
destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(a&x&Edge&Tail)];[discriminate Bad|].
pose proof(YfB _ _ _ _(proj1 M)Edge)as Cx.
inversion Edge;subst.
- left;match goal with H:QJ.entry_call _ _ _ ?pc ?ls ?rt|-_=>pose proof(YlwJ s si off n pc ls rt high st pad out W M Si Cell Small H)as Cost;destruct H as(v&A&Look&_);unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate]end.
rewrite<-(YlwC _ _ Cx Tail);exact Cost.
- right;do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem YlwK {F}(s u:state 64 F)si n m high st pad out:mapped s ->Yse s high st pad out ->Ya s(strlit "si")si ->Yj s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+72<=high ->high<dimword 64 ->reached(YcQH(strlit "nodedb"))s Ylw7 u ->Ybr u Ylw7 returning_price.
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path;rewrite database_bindings_shape in Path.
destruct(witness_step s u 40(strlit "nodedb")_ si n high st pad out M W Si N0 N1 Path)as[Done|(pc&ls&rt&ret&t&Site&Run&Rest)];[exact Done|].
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
destruct(YcQU s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Keep;[exact M0| |];rewrite Yo by lia;lia. }
destruct(witness_step b u 56(strlit "codedb")_ si m high st pad out Mb Wb Sib Code M1 Rest)as[Done|(q&ls2&rt2&rv&last&Call&End&Tail)];[exact Done|].
destruct YlwB as(_&_&_&Closed&_&Off&Hit).
pose proof(YJ _ _(proj1 Mb)_ _ Rest)as Cu.
pose proof(YI _ _ _ _ End Mb)as Ml.
lazymatch type of Tail with reached _ ?x _ _=>pose proof(YaS _ _ Closed _ x _ _(proj1 Ml)Off Tail);congruence end.
Qed.
End QedB.
Module QedC.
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
Import QN QT Qaa QaN QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj Qah Qaw QaZ QKd.
Local Opaque guestAst evaluate_decls.
Import Qan QaUx Qed4 QaNK QT2 Qah Qaw QaND Qkj QaW7 QdV QbX Qecl QedB Qed7 Qdyw Qed5 QJ.
Theorem early_price input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->declaredGasLimit input<=200000000 ->Yb0 QG.entry_call(set_clock k s0)Ylw7 returning_price.
Proof.
intros D Gas u r t w Visit Mu Run Good Work.
set(start:=set_clock k s0)in*.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(YlwD start u(proj1 Map)Visit)as(caller&Entry&Rest).
destruct(Qecl.transaction_array_heap start caller db_bindings Map(Yab _ _ _ D)eq_refl Entry)as(array&Arr&_).
destruct(Qed4.Ylw3 input ctxt s0 k db_bindings caller array D Gas Entry eq_refl Arr)as(base&b&Self&Mb&Ab&Sb&Pb&Floor&St&Pad&Order&Limit&Min&d&c&Site&Dec&Hp&Save).
pose proof(Ylw5 b caller(proj1 Mb)Self)as<-;change(reached(YcQH(strlit "nodedb"))b Ylw7 u)in Rest.
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
set(high:=N.max(w2n si+96)(w2n pl+136))in*.
assert(A:w2n si+96<=high)by apply N.le_max_l.
assert(B:w2n pl+136<=high)by apply N.le_max_r.
assert(Fit:high<dimword 64)by(destruct Floor as(h&_&U&L);change(w2n Yy)with 2952790016 in L;change(high<18446744073709551616);lia).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(YcEy(set_clock k s0)d YgX M(Yab _ _ _ D)eq_refl Site)as(out&Init&_&hp&H&Below&_).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
destruct(YcEy(set_clock k s0)b db_bindings M(Yab _ _ _ D)eq_refl Entry)as(ptr&Same&Out&_).
rewrite Init in Same;injection Same as<-.
destruct(Yc1A input ctxt s0 k d c D Site Dec)as(h&sc&Ptr&en&last&ret&_&_&_&_&_&_&_&_&_&Span&_).
unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;fold si in Span.
assert(Counts:forall name off,((name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56)) ->exists n,Yj b si(off+8)=panSem.Word(n2w n) /\n<1073741824).
{ intros name off Choice;destruct(Ycgu input ctxt s0 k d c base name off Choice D Site Dec Hp)as(n&H&Nn).
fold si in H;exists n;split;[|exact Nn];unfold Yj;rewrite Save;[exact H| |];destruct Choice as[(_& ->)|(_& ->)];rewrite Yo by lia;lia. }
destruct(Counts(strlit "st0")40(or_introl(conj eq_refl eq_refl)))as(n&N0&N1).
destruct(Counts(strlit "cd")56(or_intror(conj eq_refl eq_refl)))as(m&M0&M1).
assert(W:Yse b high Yc2 Yc1 out)by(exact(conj Ab(conj Floor(conj St(conj Pad Out))))).
exact(YlwK b u si n m high Yc2 Yc1 out Mb W Sb N0 N1 M0 M1 eq_refl eq_refl ltac:(change(2701132360<=w2n si);change(w2n YG)with 2701132496 in Order;lia)ltac:(change(2701132496<=w2n si);apply Order)ltac:(lia)ltac:(lia)Fit Rest r t w Run Good Work).
Qed.
End QedC.
Module QedD.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIH QJd QG Qbo QbE Qdtm QaIo.
Import words.
Definition towards {F} p(s:state 64 F):=exists u,reached p s YPT u.
Lemma YlwL {F} p(s:state 64 F):code s=Yi ->no_hash p=true ->towards p s ->False.
Proof.
intros M A(u&H);pose proof(YaS _ _ hash_exclusions _ _ _ _ M A H)as Off;rewrite tx_loop_body_marked in Off;discriminate.
Qed.
Lemma YlwM {F} p(s:state 64 F):towards p s ->YliY p=false ->exists q t,child_run p s q t/\towards q t.
Proof.
intros(u&H)A;destruct(Ya4 _ _ _ _ H)as[(-> &_)|(q&t&C&T)].
- rewrite tx_loop_body_marked in A;discriminate.
- exists q,t;split;[exact C|now exists u].
Qed.
Lemma YlwN {F} p q(s:state 64 F):code s=Yi ->no_hash p=true ->towards(Seq p q)s ->exists t,evaluate(p,s)=(None,t) /\towards q t.
Proof.
intros M A H;destruct(YlwM _ _ H eq_refl)as(a&t&C&T);inversion C;subst;[exfalso;exact(YlwL _ _ M A T)|eauto].
Qed.
Lemma YlwO {F} p q(s:state 64 F):code s=Yi ->no_hash q=true ->towards(Seq p q)s ->towards p s.
Proof.
intros M A H;destruct(YlwM _ _ H eq_refl)as(a&t&C&T);inversion C;subst;[exact T|exfalso;exact(YlwL _ _(YfB _ _ _ _ M C)A T)].
Qed.
Lemma dec_to {F} k sh e q root(start s:state 64 F):reached root start(Dec k sh e q)s ->towards(Dec k sh e q)s ->exists val,eval s e=Some val/\reached root start q(set_var k val s) /\towards q(set_var k val s).
Proof.
intros R H;destruct(YlwM _ _ H eq_refl)as(a&t&C&T);inversion C;subst;eexists;split;[eassumption|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]].
Qed.
Lemma YlwP {F} k sh f args q root(start s:state 64 F):code s=Yi ->outside_hash f=true ->reached root start(DecCall k sh f args q)s ->towards(DecCall k sh f args q)s ->exists vs b ls rt val z,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\reached root start q(set_var k val(set_locals(locals s)z)) /\ towards q(set_var k val(set_locals(locals s)z)).
Proof.
intros M O R H;destruct(YlwM _ _ H eq_refl)as(a&t&C&T);inversion C;subst.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;exact(YlwL _ _(YfB _ _ _ _ M C) (YeL _ _ hash_exclusions _ _ _ _ _ _ M E O)T)end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&Look&_);exists vs;do 5 eexists;split;[exact Args|split;[exact Look|split;[eapply reached_child;[exact R|eapply bound_run;exact E]|split;[eassumption|split;[reflexivity|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]]]]]]end.
Qed.
Lemma call_to {F} f args root(start s:state 64 F):reached root start(panLang.Call(Some(None,None))f args)s ->towards(panLang.Call(Some(None,None))f args)s ->exists vs b ls rt,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\towards b(set_locals ls(dec_clock s)).
Proof.
intros R H;destruct(YlwM _ _ H eq_refl)as(a&t&C&T);inversion C;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&Look&_);exists vs;do 3 eexists;split;[exact Args|split;[exact Look|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]]]end.
Qed.
End QedD.
Module QedE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qax Qa6 Qad Qaj Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import QaHl QaHm QaHn QaHq QaHu QaHv QaHt QaHw QedD.
Lemma YlwQ {F}root(start s:state 64 F)key e tail n hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->reached root start(DecCall key One(strlit "alloc")[e]tail)s ->towards(DecCall key One(strlit "alloc")[e]tail)s ->exists(b:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yac hp(n2w n)) /\w2n hp+n<=w2n(Yac hp(n2w n)) /\w2n(Yac hp(n2w n))<=w2n Yy/\ towards tail b.
Proof.
intros M H Fit Small V At E;destruct(YlwP _ _(strlit "alloc")_ _ root start s(proj1 M)eq_refl At E)as(vs&pc&ls&sh&val&z&Args&Look&_&Call&_&Here&Body).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with towards _ ?x=>exists x end;split;[exact Here|].
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit Body)).
Qed.
Lemma YLK {F}root(start s:state 64 F)key tail hp:mapped s ->Yn s hp ->reached root start(DecCall key One(strlit "heap_mark")[]tail)s ->towards(DecCall(key)One(strlit "heap_mark")[]tail)s ->exists(b:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\Yx b=Yx s/\ towards tail b.
Proof.
intros M H At E;destruct(YlwP _ _(strlit "heap_mark")_ _ root start s(proj1 M)eq_refl At E)as(vs&pc&ls&sh&val&z&Args&Look&_&Call&_&Here&Body).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YI _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yn in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with towards _ ?b=>exists b end;split;[exact Here|];split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];exact Body.
Qed.
End QedE.
Module QedF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qaj Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV QY Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIJ QaII QaIo QaIH QgJ QaIp QaIq QaIr QecY QedD QedE.
Lemma array_prefix {F} (origin start s:state 64 F)hp n:reached QG.entry_call origin payload_hash_body start ->mapped start ->reached payload_hash_body start Yc8A s ->Yn s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->towards Yc8A s->funded origin.
Proof. intros Whole M Site H Lo Hi Nw Cap E.
destruct(YLK payload_hash_body start s(strlit "m2")Yc89 hp(path_mapped _ _ _ _ M Site)H Site E)as(b&At&Mb&Lb&Db&Alloc).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(YlwQ payload_hash_body start b(strlit "roots")(Yc85 "ntx")Yc88(n*32+32)hp Mb Hb Hi ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc8B b "ntx" n Nb)At Alloc)as(c&AtC&Mc&Lc&Mem&Next&Room&Limit&Index).
destruct(dec_to _ _ _ _ payload_hash_body start c AtC Index)as(v&Zero&Inside&Body);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
exists en,n;split;[exact(QY.reached_trans _ _ _ _ _ _ Whole Inside)|split;[split;[exact Ne|exists 0;split;[lia|reflexivity]]|change(w2n Yy)with 2952790016 in Limit;lia]].
Qed.
Lemma tx_path_bound {F} root(start s:state 64 F)pl txs n:reached root start Y8d s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->towards Y8d s ->exists b,reached root start Yc8A b/\towards Yc8A b/\ Yx b=Yx s/\Ya b(strlit "txs")txs/\Ya b(strlit "ntx")(n2w n) /\ (forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;destruct(dec_to _ _ _ _ root start s Site E)as(v&Read&Here&Tail).
rewrite(Yc8C s pl 32 txs v P Tx Read)in*.
set(c:=set_var(strlit "txs")(ValWord txs)s)in*.
assert(Pc:Ya c(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(dec_to _ _ _ _ root start c Here Tail)as(v2&Read2&Inside&Body);rewrite(Yc8C c pl 40(n2w n)v2 Pc N Read2)in*.
eexists;split;[exact Inside|];split;[exact Body|];split;[reflexivity|].
split;[apply Yat;[discriminate|apply YaT]|];split;[apply YaT|].
intros k w A B H;apply Yat;[congruence|apply Yat;congruence].
Qed.
End QedF.
Module QedG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav Qaq QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhK QaN QaX Qa3 Qa6 Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qh8.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC QaS Qac QaP QaZ Qaa QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Qaa Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QoF Qfm QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHk QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID.
Definition payload_hash_body:=Yh guestFn_htr_payload.
Definition payload_chunks_body:=match payload_hash_body with Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Fixpoint skip_fields k(p:prog 64):prog 64:=match k,p with S j,Seq _ q=>skip_fields j q|_,_=>p end.
Fixpoint emit_field_prefix ops(tail:prog 64):prog 64:=match ops with[]=>tail|op::rest=>Seq(Yc5S op)(emit_field_prefix rest tail)end.
Definition payload_static_fields:=quote_fields payload_chunks_body.
Definition payload_extra_stage:=skip_fields 10 payload_chunks_body.
Example payload_static_checked:payload_chunks_body=emit_field_prefix payload_static_fields payload_extra_stage/\ forallb(field_fits 608)payload_static_fields=true/\List.length payload_static_fields=10%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QedD Qdtm QaIl QaIn.
Lemma YlwR {F} root(start:state 64 F)ch width:mapped start ->w2n ch+width<=dimword 64 -> (forall p st,reached root start p st ->Yc5T p=true ->YaK(w2n ch)(globals st)) ->forall ops,forallb(field_fits width)ops=true ->forall tail(s:state 64 F),Ya s(strlit "ch")ch ->reached root start(emit_field_prefix ops tail)s ->towards(emit_field_prefix ops tail)s ->exists u,reached root start tail u/\towards(tail)u/\locals u=locals s/\ forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Fit Obs ops;induction ops as[|op rest IH];intros Good tail s Ch At E.
- exists s;repeat split;auto.
- apply Bool.andb_true_iff in Good as(G&Next);destruct(YlwN(Yc5S op)_ _(YJ _ _(proj1 M)_ _ At)ltac:(destruct op;reflexivity)E)as(b&Call&Tail).
assert(Site:reached root start(Yc5S op)s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Obs _ _ Site(field_observed op))as(hp&H&Floor&High).
assert(L:locals b=locals s)by(destruct op;exact(proj1(YyN _ _ _ _ Call))).
destruct(IH Next tail b ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])Tail)as(u&Here&End&Lu&W).
exists u;split;[exact Here|];split;[exact End|];split;[exact(eq_trans Lu L)|].
intros a Old;rewrite(W a Old);exact(field_frame s b hp ch a width op(path_mapped _ _ _ _ M Site)H High ltac:(lia)Ch Fit Old G Call).
Qed.
Theorem YlwS {F}(start s:state 64 F)ch:mapped start ->YaK(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->reached payload_hash_body start payload_chunks_body s ->towards(payload_chunks_body)s ->exists u,reached payload_hash_body start payload_extra_stage u/\towards(payload_extra_stage)u/\ locals u=locals s/\forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Floor Fit Ch At E;destruct payload_static_checked as(Shape&Fits&_);rewrite Shape in At,E.
refine(YlwR payload_hash_body start ch 608 M Fit _ payload_static_fields Fits payload_extra_stage s Ch At E).
intros p st Path Mark;refine(YnV payload_hash_body start _(proj1 M)_ Yc5T field_writers_excluded eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem YlwT {F}(start s:state 64 F)ch pl scratch n:mapped start ->YaK(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->reached payload_hash_body start payload_extra_stage s ->towards(payload_extra_stage)s ->exists u,reached payload_hash_body start Y8d u/\towards(Y8d)u/\locals u=locals s/\ forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M Floor Sc Safe Fit Ch P Len Bound At E;destruct payload_extra_checked as(Shape&Good&_);rewrite Shape in At,E.
destruct(YlwN Yc7h _ _(YJ _ _(proj1 M)_ _ At)eq_refl E)as(z&Call&End).
assert(Here:reached payload_hash_body start Yc7h s)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(Yc7k start _ M Floor)as Obs;destruct(Obs _ _ Here eq_refl)as(hp&H&Low&Hi).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yaj _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
pose proof(Yc7l s z hp ch pl n scratch(path_mapped _ _ _ _ M Here)H Hi P Ch Len Bound(eq_trans Key Sc)Safe Fit Call)as W.
pose proof(proj1(YyN _ _ _ _ Call))as L.
destruct(YlwR payload_hash_body start ch 608 M Fit ltac:(intros p st Path Mark;apply(Obs _ _ Path);unfold Yc7j;rewrite Mark;reflexivity)Yc7i Good Y8d z ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])End)as(u&Next&Body&Lu&Rest);exists u;split;[exact Next|];split;[exact Body|];split;[exact(eq_trans Lu L)|].
intros a Old Sep;rewrite(Rest a Old);apply(W a ltac:(lia)Sep);left;rewrite Yo;lia.
Qed.
End QedG.
Module QedH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP Qaa QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Qaa Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIy QedD QedE QedG.
Theorem YlwU {F}(s:state 64 F)hp pl out scratch n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n pl+136<=w2n hp ->memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->towards payload_hash_body s ->exists u,reached payload_hash_body s Y8d u/\towards Y8d u/\ Ya u(strlit "pl")pl/\Ya u(strlit "ch")hp/\Ya u(strlit "out")out/\w2n hp+608<=dimword 64/\ forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M H Hi P O Sc Safe Gap Len Bound Run.
destruct(dec_to(strlit "raw")One(Yc7g 0)Yc8c payload_hash_body s s(reached_root _ _)Run)as(v&_&Site&Alloc).
set(b:=set_var(strlit "raw")v s)in*.
set(sz:=Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)]:exp 64).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[sz]payload_chunks_body).
destruct(YLK payload_hash_body s b(strlit "mark")alloc hp M H Site Alloc)as(a&A&Ma&La&Da&AllocRun).
assert(Ha:Yn a hp)by(unfold Yn;rewrite(f_equal snd Da:globals a=globals b);exact H).
destruct(YlwQ payload_hash_body s a(strlit "ch")sz payload_chunks_body 608 hp Ma Ha Hi ltac:(vm_compute;reflexivity)eq_refl A AllocRun)as(c&At&Mc&Lc&Mem0&_&Lim&_&Body).
assert(Mem:memory c=memory b)by exact(eq_trans Mem0(f_equal fst Da)).
assert(Fit:w2n hp+608<=dimword 64)by(pose proof(w2n_lt(Yac hp(n2w 608)));lia).
assert(Ch:Ya c(strlit "ch")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Vars:forall x w,strlit "ch"<>x ->strlit "mark"<>x ->Ya b x w ->Ya c x w).
{ intros x w X Y Z;unfold Ya;rewrite Lc,La,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact Z. }
assert(Floor:YaK(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YlwS s c hp M Floor Fit Ch At Body)as(x&AtX&Bx&Lx&Prefix).
assert(Pc:Ya c(strlit "pl")pl)by(apply(Vars(strlit "pl")pl ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact P]).
assert(Oc:Ya c(strlit "out")out)by(apply(Vars(strlit "out")out ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact O]).
assert(LenX:memory x(pl+n2w 24)%w=panSem.Word(n2w n)).
{ rewrite(Prefix(pl+n2w 24)%w ltac:(rewrite Yo;pose proof(w2n_lt hp);lia)),Mem;exact Len. }
destruct(YlwT s x hp pl scratch n M Floor Sc Safe Fit ltac:(unfold Ya;rewrite Lx;exact Ch)ltac:(unfold Ya;rewrite Lx;exact Pc)LenX Bound AtX Bx)as(u&AtU&Tail&Lu&W).
exists u;split;[exact AtU|];split;[exact Tail|].
split;[unfold Ya;rewrite Lu,Lx;exact Pc|];split;[unfold Ya;rewrite Lu,Lx;exact Ch|];split;[unfold Ya;rewrite Lu,Lx;exact Oc|].
split;[exact Fit|];intros addr Old Sep;rewrite(W _ Old Sep),(Prefix _ Old),Mem;reflexivity.
Qed.
End QedH.
Module QedI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QoF Qfm QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIJ QaII QaIo QaIH QgJ QaIp QaIq QaIr QaIs QaIt.
Import QaIv QaIw QaIx QaIy QecY Qecp QaIz QaIu QedD QedF QedH.
Lemma stage_path {F}(origin start s:state 64 F) (ch:word 64)pl txs n:reached QG.entry_call origin payload_hash_body start ->2701131776<=w2n ch ->mapped start ->YaK(w2n ch)(globals start) ->reached payload_hash_body start Y8d s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->towards Y8d s ->funded origin.
Proof.
intros Whole Lo M Floor At P Tx Count Cap E.
assert(Heap:YaK(w2n ch)(globals s)).
{ refine(YnV payload_hash_body start _(proj1 M)_ Yc8K tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(tx_path_bound payload_hash_body start s pl txs n At P Tx Count E)as(b&Inside&Run&Data&Btx&Bn&Kb).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(array_prefix origin start b hp n Whole M Inside Hb ltac:(lia)Hi Bn Cap Run).
Qed.
Theorem payload_path_funds {F}(origin s:state 64 F)hp pl out scratch:reached QG.entry_call origin payload_hash_body s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Yc8f(memory s)pl hp scratch ->towards payload_hash_body s ->funded origin.
Proof.
intros Whole Lo M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaK(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YlwU s hp pl out scratch extra M H Hi P O Sc Safe Gap Extra ExtraBound E)as(b&At&Body&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc8g s b hp scratch pl)as Cell1.
exact(stage_path origin s b hp pl txs ntx Whole Lo M Floor At Pb ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)TCap Body).
Qed.
End QedI.
Module QedJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV QY Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHk QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIJ QaII QaIo QaIH QgJ QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw QaIx QaIy QaIz QaJ0 QaLP QecY Qecq QaUo QedD QedE QedI.
Lemma path_field {F}(origin s:state 64 F)hp si pl ch scratch:reached QG.entry_call origin Yc7W s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->Yc8f(memory s)pl hp scratch ->towards Yc7W s ->funded origin.
Proof.
intros Whole Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&sh&Args&L&Edge&Run).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(Yc7Q 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(Yc7X s si 0 v pl Si Ptr Read)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with towards _ ?en=>refine(payload_path_funds origin en hp pl ch scratch Edge Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem path_request {F}(origin s:state 64 F)ch si out scratch:reached QG.entry_call origin Y1i s ->2701131776<=w2n ch ->mapped s ->Yn s ch ->w2n ch<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJ3(memory s)si ch scratch ->towards Y1i s ->funded origin.
Proof.
intros Whole Lo M H Hi Si O Sc Room(Ss&Gs&pl&rq&n&Ptr&Cnt&Cap&Rq&Sr&Gr&Table&Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq Yc7W Yc7V).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YLK Y1i s s(strlit "mark")alloc ch M H(reached_root _ _)E)as(b&Site&Mb&Lb&Db&Alloc).
assert(Hb:Yn b ch)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(YlwQ Y1i s b(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch Mb Hb Hi ltac:(vm_compute;reflexivity)ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)as(c&At&Mc&Lc&Mem&Next&Gap&High&Body).
set(next:=Yac ch(n2w 128))in*;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
pose proof(YlwO Yc7W Yc7V c(proj1 Mc)eq_refl Body)as Hash.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yaj _ _ Keys Y1i s _ _(proj1 M)eq_refl At))as K.
assert(Field:reached QG.entry_call origin Yc7W c).
{ eapply reached_child;[exact(QY.reached_trans _ _ _ _ _ _ Whole At)|apply seq_left_run]. }
exact(path_field origin c next si pl ch scratch Field ltac:(lia)Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)ltac:(lia)ltac:(rewrite Mc0;apply(YcJ1 _ _ ch);[lia|exact Inputs])Hash).
Qed.
Theorem main_path_funds {F}(origin s:state 64 F)si out hp scratch:reached QG.entry_call origin payload_hash_call s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJ3(memory s)si hp scratch ->towards payload_hash_call s ->funded origin.
Proof.
intros Whole Lo M H Hi Si O Sc Fit I E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&rt&Args&Look&Edge&Body).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(YcgQ _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with towards _ ?en=>exact(path_request origin en hp si out scratch Edge Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End QedJ.
Module QedK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qbo Qdtm.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->YliY p=true ->exists d c,reached root start YgX d/\evaluate(YgX,d)=(None,c) /\reached root start Yom c/\reached Yom c p u.
Lemma crosses_sequence a b:excludes_site YliY outside_hash a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ hash_exclusions _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:YliY(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ hash_exclusions _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ hash_exclusions q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq YgX Yom).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ hash_exclusions YgX _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|split;[eapply reached_child;[exact At|exact Edge]|exact Tail]].
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QedK.
Module QedL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV QY Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QaY QU.
Import asm.
Import Qw4.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qah Qaw Qbo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV QY Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QaY QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qah Qaw Qbo QaHf QaHi Qecm QaHg QaHh.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1l.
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
Import QN QT QU QaN QJ QQ Qad Q4L Q3t Q6z QaX Q3S QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGe QaGz QaGy QaH0 QaN Qgv QaGf QaGg Qac QMc Qad Qae QaGh QaGc QaGa QaGS Q3n Q3S QaLP.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaH4 QaH3 QMc Qw4 QaH7 QaH6 Qkj QaHf QaHC QaH9 Qah Qaw Qbo QaHk QaHj Qag QaUn QaUo Qecn QaLP QaIz QaIM Qeco.
Local Opaque guestAst evaluate_decls.
Import QaHi QaHh QaHg QaUs QaUq Qecr Qecs QecY Qaw QY.
Import QedD QedE QedJ QedK Qdtm QaIo.
Theorem decoder_path_funds input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YPT u ->funded(set_clock k s0).
Proof.
intros D Path;pose proof tx_loop_body_marked as Mark;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(QedK.main_crosses_decoder HostMemory _ start _ u YPT M Site Tail Mark)as(d&c&At&Dec&After&Suffix).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YcgO input ctxt s0 k d c D At Dec)as(base&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct(YlwQ Yom c c(strlit "root") (panLang.Const(n2w 32))hash_then_verify 32 fin Mc Hfin Cap ltac:(vm_compute;reflexivity)eq_refl(reached_root _ _) (ex_intro _ u Suffix))as(h&A&Mh&Lh&Mem&Heap&Room&Hi&Next).
assert(Rh:reached Yom c payload_hash_call h)by(eapply reached_child;[exact A|apply seq_left_run]).
pose proof(YlwO payload_hash_call Ya1l h(proj1 Mh)eq_refl Next)as Hash.
assert(Sih:Ya h(strlit "si")si)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;exact Si).
assert(Rth:Ya h(strlit "root")fin)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaj _ _ Post Yom c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
assert(Lo:2701131776<=w2n(Yac fin(n2w 32))).
{ pose proof(Ycgb start d M(Yab _ _ _ D)At)as Ad.
pose proof(Qaw.YbKq d c(path_mapped _ _ _ _ M At)Ad Dec)as Ac.
destruct(Ycge _ _ Mc Ac Rh)as(hp&fp&sp& (Hh&_) &Bound&_).
unfold Yn in Heap;rewrite Heap in Hh;injection Hh as<-;exact Bound. }
exact(main_path_funds start h si fin(Yac fin(n2w 32))scratch(reached_trans _ _ _ _ _ _ After Rh)Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac fin(n2w 32)));lia)ltac:(rewrite Mem;apply(YcgP _ _ fin);[lia|exact Layout])Hash).
Qed.
End QedL.
Module QedM.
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
Import Qe3 QT QN QQ QdP QdKR QJ QaN QdPa.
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
Import QT QQ QN QbQ QbY.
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
Import QG Qg1 QN QT QQ QJ Qah QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QdPb.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe3 QbY QT QN QQ QdW QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QdJR QJ QcL Qdtc Qdtl Qdtm Qecd Qeci Qgr Qaw Qah.
  Import Qecj Qeck QedL.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:forall u,reached QG.entry_call start YliV u ->QecY.funded start.
Lemma tx_loop_reached:Yb0 QG.entry_call start YliV QecY.fee.
Proof. intros u r t k At;exact(QecY.tx_priced start Ms Base(Fund u At)u r t k At). Qed.
Lemma payload_reached:Yb0 QG.entry_call start payload thin_payload_fee.
Proof.
refine(YVI _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=QecY.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply YdP;change(leaf_loop_fee(Ykuf YliW) (loop_part YliW)=Some price)in P.
exact(root_loop(Ykuf(site Ykue payload))_(Ykug(site Ykue payload))_ price YkuT(proj2(proj2(proj2 Ykuh)))P).
Qed.
Lemma thin_env:Yik QG.entry_call start(YaN thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaN,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct Ykv2 as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply YdP,requests_work. }
apply YdP;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Theorem path_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->Yb0 QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yab _ _ _ D)as B.
refine(YND _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B(fun u=>decoder_path_funds input ctxt s0 k u D))_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
End QedM.
Module QedN.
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
Import QG Qg1 QN QT QJ Qa3f QbX Qsl QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qgr.
Import Classical_Prop.
Import QecW Qeck.
Import QecV QbX.
Definition YlwV(p:prices)cap n:=covered_starts(fun _ _ s0 k=>limited(set_clock k s0)cap ->YanW QG.entry_call(set_clock k s0)(Y2Q p) ->Yb0 QG.entry_call(set_clock k s0)Yi5 n).
Definition full(p:prices)hashes block:=QecW.fast_attempt_rest+hashes+p Init+p Header+block.
Definition cost(p:prices)hashes block:=(1+(p Main+thin_merkle+(full p hashes block+119))).
End QedN.
Module QedO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QaA.
Import string.
Import mlstring.
Import Ast.
Import QaA QT.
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
Import QaA FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz.
Open Scope N_scope.
Import QbY QDX.
Open Scope N_scope.
Import IRPreSettled QdKk Qdnw Qfc Qf5 QdJL.
Local Opaque evaluate Yi guestAst source_work.
Import QfA.
  Definition scan_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YNO trial_text accounted 60 p[])else None.
Lemma code_port:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "get_code"))=Some(Yh guestFn_get_code).
Proof. vm_compute;reflexivity. Qed.
Definition special_row(f:mlstring):option N:=if bool_decide(f=strlit "get_code")then Some QdaE.code_price else None.
Definition scan_open:=List.map strlit["idx_start_account";"add_balance_change";"add_nonce_change";"add_code_change";"bal_ensure_account"].
Import Qdnx.
Definition account_rate:N:=3000000000000.
Definition scan_cost:=partial_quote account_rate scan_quote scan_open special_row 60 YcB.
Definition scan_fee:=Eval vm_compute in match scan_cost with Some n=>n|None=>0 end.
Print scan_fee.
Lemma scan_cost_ok:partial_quote account_rate scan_quote scan_open special_row 60 YcB=Some scan_fee.
Proof. vm_compute;reflexivity. Qed.
Section Account.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma scan_quote_ok p n:scan_quote p=Some n ->YbF 0 root start p n.
Proof.
unfold scan_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YNO _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Ys1 _ _ _ _ _ Fl),YdP;intros s r t k M E Nt W;destruct(accounted_good F)as(Nm&All).
exact(proj1(cost_sound(known(fst accounted)(snd accounted))_ 60 p s[]o(known_ok F(fst accounted)(snd accounted)Nm All)(YkgY F trial_text 60(fst accounted)(snd accounted)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Local Opaque partial_quote scan_quote account_rate scan_fee YcB.
Theorem account_settled:settled root start 0 account_rate YcB scan_fee.
Proof.
refine(YlXQ root start 0 account_rate scan_quote scan_open scan_quote_ok special_row _ 60 YcB scan_fee scan_cost_ok).
intros f ps body rt n D Fl;unfold special_row;destruct(bool_decide _)eqn:Q;[|discriminate].
apply bool_decide_spec in Q;subst f;pose proof code_port as J;rewrite D in J;injection J as ->. intros[= <-].
apply Ys1;[vm_compute;reflexivity|exact(YdP _ _ _ _ QdaE.code_budget)].
Qed.
End Account.
End QedO.
Module QedP.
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
Import QG Qg1 QaA QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR Qpc QbY.
Import Qc6 Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qaa Qao QN QQ QaA QaK QZ Qa6 QuP QbY Qab.
Import QMm QtJ.
Import Qc6 QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QJ Qe3 QhC QaR Qad Qo8 Qc6.
Import Classical.
Import QcL Qad QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV QZ Qgi Qcw QAm Qaa Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker Qae Qad.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QQ QdP QG5 QAZ QBo QgA Qac Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN Qay QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qaq Qdu Qc6 QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QTw QnM.
Import Qdes.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Qad QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qae Qbb.
Import Qaa Qad QbIX Qbb QAd Q87 Qdc1 QQz Qae QQ.
Import Parameters.
Import HostMemory.
Import Qat QT QQ Qac QJ Qab QnN QN QaT QaL Qau Qkr QmN Qo9 QaK QZ Qae QTw Qa0 QW2 Qbk QbA QAb Qnr QiX Qfc Qad QdP.
Import QcK QCL Qar QnM Q4q QQz.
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
Import QG Qg1 QaA QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR Qpc QbY.
Import Qc6 Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qaa Qao QN QQ QaA QaK QZ Qa6 QuP QbY Qab.
Import QMm QtJ.
Import Qc6 QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QJ Qe3 QhC QaR Qad Qo8 Qc6.
Import Classical.
Import QcL Qad QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV QZ Qgi Qcw QAm Qaa Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker Qae Qad.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QQ QdP QG5 QAZ QBo QgA Qac Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN Qay QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qaq Qdu Qc6 QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QTw QnM.
Import Qdes Q4q Qdeu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdev Qdf5 Qkr QmN QAb QJ Qfc Qf5.
Import QaL Qbk Qa0 Qha QWO Qnr.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QeN QJ QN QT SiteTracker QqW QQv QQ Qbb.
Import Qp6 QbLQ Qau Qo9 QbIg Qaq Qae Qnr QaL QbA Qaa Qar QZ QaK Qac Qad Qat Qck QhH Qbs Qbh QWO Qa9 Qoq Qcy Qbk Qa0 QaT Qdp5.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
  Definition YlwW {F}(e:state 64 F)hp base c bytes r:Prop:=Yao e base c(Yq r) /\Yav r=bytes/\Ybj e hp r.
Definition YlwX {F}(e:state 64 F):Prop:=exists hp bs tx mark tcode bcode,Yn e hp/\w2n hp<=w2n Yy/\w2n tx+72<=w2n hp/\FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ Yal bs tx/\FLOOKUP(globals e)(strlit "sk_buf")=Some(ValWord(YD bs)) /\ YlwW e hp tx 40 52 mark/\(forall c k,YV mark c k ->YU(YD bs)64 c k) /\ YlwW e hp tx 48 32 tcode/\YlwW e hp bs 48 32 bcode.
Lemma YlwY {F}(s t:state 64 F)hp r:Ybj s hp r ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Ybj t hp r.
Proof.
intros(R1&R2&R3&R4)M D B;split;[exact R1|split;[exact R2|split;[exact R3|]]].
exact(Yl6 s t hp hp _ _ _(table_lanes r)_ R4(N.le_refl _)R2 eq_refl D B(fun b n a _ _=>f_equal(fun m=>m a)M)).
Qed.
Lemma YlwZ {F}(s t:state 64 F)hp base c bytes r:YlwW s hp base c bytes r ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YlwW t hp base c bytes r.
Proof.
intros((Dm&Cl) &W&R)M D B;split;[split;[now rewrite D|unfold Yj in*;now rewrite M]|split;[exact W|exact(YlwY s t hp r R M D B)]].
Qed.
Lemma Ylwa {F}(s t:state 64 F):YlwX s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YlwX t.
Proof.
intros(hp&bs&tx&mark&tc&bc&H&Cap&Room&Bs&Ts&O&Sk&T1&Aw&T2&T3)M G D B.
exists hp,bs,tx,mark,tc,bc;split;[unfold Yn in*;now rewrite G|split;[exact Cap|split;[exact Room|]]].
split;[now rewrite G|split;[now rewrite G|split;[exact O|split;[now rewrite G|]]]].
split;[exact(YlwZ s t _ _ _ _ _ T1 M D B)|split;[exact Aw|split;[exact(YlwZ s t _ _ _ _ _ T2 M D B)|exact(YlwZ s t _ _ _ _ _ T3 M D B)]]].
Qed.
Theorem Ylwb {F}(e:state 64 F)bs pl rows n bo arr tx log builder:Ya2 e bs pl rows n bo arr tx log builder ->Yal bs tx ->FLOOKUP(globals e)(strlit "sk_buf")=Some(ValWord(YD bs)) ->YlwX e.
Proof.
intros(hp&old&fresh&H&Al&Cap&_&Room&Bs&Ts&Bl&Tx&_& (Rd&_) &_)O Sk.
destruct(Ybo e tx tx_rows fresh(Build_record_table 40 52 56 8)Tx ltac:(cbn;tauto))as(p1&mark&q1&W1& (S1&B1&_)).
destruct(Ybo e tx tx_rows fresh(Build_record_table 48 32 32 8)Tx ltac:(cbn;tauto))as(p2&tc&q2&W2& (S2&B2&_)).
destruct(Ybo e bs(block_rows++[YaJ])old(Build_record_table 48 32 32 32)Bl ltac:(cbn;tauto))as(p3&bc&q3&W3& (S3&B3&_)).
assert(I1:List.In mark(old++fresh))by(apply List.in_or_app;right;rewrite W1;apply List.in_or_app;right;now left).
assert(I2:List.In tc(old++fresh))by(apply List.in_or_app;right;rewrite W2;apply List.in_or_app;right;now left).
assert(I3:List.In bc(old++fresh))by(apply List.in_or_app;left;rewrite W3;apply List.in_or_app;right;now left).
exists hp,bs,tx,mark,tc,bc;split;[exact H|split;[exact Cap|split;[exact Room|split;[exact Bs|split;[exact Ts|split;[exact O|split;[exact Sk|]]]]]]].
split;[exact(conj S1(conj B1(YaQ e hp mark(proj1(Rd mark I1)))))|split;[|split;[exact(conj S2(conj B2(YaQ e hp tc(proj1(Rd tc I2)))))|exact(conj S3(conj B3(YaQ e hp bc(proj1(Rd bc I3)))))]]].
intros c k J;exact(proj2(Rd mark I1)_ _ c k(active_key_region bs pl rows n bo arr tx log builder)J).
Qed.
Theorem Ylwc {F}(s u:state 64 F)q args b ls rt:mapped s ->YlwX s ->lreach getc s q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,YIb(set_locals ls(dec_clock u))hp r.
Proof.
intros M(hp&bs&tx&target&tc&bc&H&Cap&Room&Bs&Ts&O&Sk& (Slot&Bt& (Base&Width&Wide&Live)) &Away&_)At Here Enter.
set(buf:=YD bs)in*;pose proof(proj2 O)as Gap;change(YD bs)with buf in Gap.
destruct(YfpW s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia)At Here)as(-> &K&G&D&B&Write).
destruct Here as(_& <-).
assert(SlotU:Yao u tx 40(Yq target)).
{ destruct Slot as(Dom&Cell);split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Cell|right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
destruct(Yds u _ _ b ls rt _ _ _ 0%nat(strlit "t")(YcPd(strlit "ts")40) (proj1 Mu)Enter Yfgx eq_refl eq_refl)as(tab&_&Rd&Tab).
rewrite(Y8r u(strlit "ts")tx 40 _ ltac:(rewrite G;exact Ts)SlotU)in Rd;injection Rd as<-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(Yn u hp);unfold Yn;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 s _ hp hp _ _ _(table_lanes target)_ Live(N.le_refl _)Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away c n Seg);unfold YA in Cell;unfold YU in Away;lia.
Qed.
Lemma Ylwd {F}(e u:state 64 F):mapped e ->YlwX e ->reached getc e setb u ->set_ok u.
Proof.
intros M R At.
destruct(YlKo getc e u(proj1 M)(proj1 set_scopes)At)as(c&x&args&b&ls&rt&L&Here&En& ->).
exact(Ylwc e x c args b ls rt M R L Here En).
Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Local Opaque call_table.
Lemma Ylwe {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->YlwX u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->YcR lean_rate(set_locals ls(dec_clock u))b QdUn.get_60.
Proof.
intros M H(hp&bs&tx&mark&tc&bc&Hp&Cap&_&Bs&Ts&_&_&_&_&T2&T3)Kk En.
assert(Sel:exists base target,FLOOKUP(globals u)k=Some(ValWord base) /\YlwW u hp base 48 32 target)by(destruct Kk as[->| ->];[exists tx,tc|exists bs,bc];(split;assumption)).
destruct Sel as(base&target&Gk& ((_&Cl) &Wd&Rd)).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
rewrite Cl in Cell;injection Cell as<-.
set(en:=set_locals ls(dec_clock u)).
refine(QdUn.YW0 lean_rate en hp target _(H:has_heap en)).
split;[exact M|split;[exact T|split;[exact Hp|split;[exact Cap|exact(YlwY u en hp target Rd eq_refl eq_refl eq_refl)]]]].
Qed.
Theorem Ylwf {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->YlwX e) ->Ybx lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->YcR lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YjG _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-YcR _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(YeA _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(YEE lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YGJ root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(Ylwa s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply Ykc;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUn.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Yxy;[exact Me|intros b ls rt En;exact(Ylwe en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(Ylwa en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply Ykc;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUn.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Ykc.
- apply alive_call;[exact M2|intros b ls rt En;exact(Ylwe en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply Ykc;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Theorem Ylwg {F}(e:state 64 F):mapped e ->has_heap e ->YlwX e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->YcR lean_rate e getc code_fee.
Proof.
intros M H R(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
refine(Ylwf getc e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(Ylwd e u M R Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(Yp7 getc e e2(proj2 own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
End QedP.
Module QedQ.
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
Import QN QT Qa6 QlW QQ Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ Qac Qag.
Import list.
Import QN QT Qbb QfC Qab QaP QQ QJ Qeg.
Import panSem.
Import QfA QbJ QJ QaX QQ QaA QT QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import Qag QQ QJ QN QT Qbs QaI QaX Qac QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import alist.
Import Qch QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qes Qbq.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qjc Qh8.
Import QN1 QKQ Qat QQm Qau Qbs QN QT QJ Qag QQ QaX Qac QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QaX.
Import QN1 Qb0z QQ QaI Qfx Qac QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QaA Qbs QhK QcYT QcYU QT QQ QaI Qac QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Q8L Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 QcY8 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qch QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1 Qpc.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QpM QSX Qvv QyQ QaR QfC Qa3.
Import Qes Qbq.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qag Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx QvN.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O Qbq.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QR0 QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qch Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qag Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac.
Import QR0 QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC Qbq QLr Qes Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qjc Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb Qac Qag.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ Qch QCy Qcw QAm QbLX QcZO QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QkH.
Import Qag Qch Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QT.
Import Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QkI Qab Qac QgA QfJ QmF QgG Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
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
Import Qg1 Qsd Qht QoW Qmo QSD.
Import Qun.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF Q8A.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo Qsf QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qjc Qh8.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qac Qdr Qab QaP QT Qag QQ QJ QN QEx Qau Qiq Qat QaT QDo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QJ QN QT QQ Qac QbX QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QEx QbQ5 Qc4 Qke Qpc Qao1 Qdr QqC QJ Qab QQ QN QT Qac QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R Qrv QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 QdDy Qag QdES QdEo QdFk.
Import QdFo QdBm Qpc Qau.
Import QaR Qe3 QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau Qjc QcIx QcJ1 QdEo QcJb.
Import QdDc QdFo QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QA2 QuM Qp5 Qjf Qe7 Qes Qe3 Qbq QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QN Qf1 QZh.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import Qch SiteTracker QiQ.
Import QJ Qac Qeg Qab QaN Qjc Qag QT.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA QTP Qa7 Qau QQ QdVU Qc6 QcL QEu QdVP QdVQ QdVV QdVX.
Import extra.
Import Qdr QBq Qdon Qdoo Qdop Qdoq Qkr Qxu Qdor.
Import Qjc SiteTracker Qdos.
Import Qag QdoE QEu IRPreSettled QdoH.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qdp2 Qdov Qdp4.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation asb:=YcB.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Import Qdp2 Qdp6 QedP.
  Definition Ylwh {F}(y:state 64 F):Prop:=(exists acc records,YlYs y acc records) /\YlwX y/\Yzy(globals y).
Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->Ylwh y.
Lemma site_state c z ls:lreach asb x c z ->let y:=set_locals ls(dec_clock z)in mapped z/\mapped y/\(exists acc records,YlYs y acc records) /\YlwX y/\Yzy(globals y).
Proof.
intros L y;pose proof(path_mapped _ _ _ _ Mx(Yaa _ _ _ _ L))as Mz;destruct(Facts c z L)as((acc&records&T) &Cr&Al).
split;[exact Mz|split;[exact Mz|split;[|split]]].
- exists acc,records;exact(YlYt z y acc records eq_refl T).
- exact(Ylwa z y Cr eq_refl eq_refl eq_refl eq_refl).
- exact Al.
Qed.
Local Abbreviation rate:=YIK.
Local Opaque list_quote YIK one_rate short_ok arena_check YlXY.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->Yzy(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(YlZT p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlZ4 asb x one_rate YIK p n b 8(list_quote_ok asb x p n Qq)YlZv Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance YlYh.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(YlYj _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change YlYh.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(YlYj _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(YlYm _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(YeC drop s t r ltac:(vm_compute;reflexivity)M H E(YTe r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yap _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,Yru;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YlZK(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(YlZQ c args(Qch.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(YlYr _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc Qdp5.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YlZK(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(Ylwg _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
  Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(Qdp5.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl6o;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact(YlZt asb x) |assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Local Opaque Qdou.site_quote Qdny.scan_quote YIK row_fee YcB row_site.
Theorem Ylwi {F}(x:state 64 F):mapped x ->(forall q y,lreach asb x q y ->Ylwh y) ->settled asb x 0 YIK asb row_fee.
Proof.
intros Mx Facts.
exact(Qdou.YlZ3 asb x 0 YIK Qdny.scan_quote row_open(Qdny.scan_quote_ok asb x)(fun _=>None)(no_rows asb x)row_site(row_site_ok x Mx Facts)60 asb row_fee row_cost_ok).
Qed.
End QedQ.
Module QedR.
Import QWV Qv6 QWt QXi Qha QW1 QaBZ QYa Qc5 Qms Qhi Qgq Qjs Qj0 Qh8 QlP Qnk QnZ Qn0 Qnl QdZ QoE Qp2 QyK Qyw.
Import SiteTracker QiQ.
Import QJ Qaf Qeg Qab QaN QT.
Import QaP ProtectedGlobal Qfj.
Import Qlr QaT.
Import QZA Qoq Qa0 Qbk Qa7 Qau QayV QdVU QcL QdVP QdVQ QdVV QdVX.
Import extra.
Import Qdr QB2 QBq Qdoo Qdop Qdoq Qkr Qxu Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qb6W QazN Qat Qkb QfA Qp8 QT QAg Qauv Qc4D Qc4Q Qc4E QdZ Qb8H Qaf QJ Qab QN Qau Qay QaT Qeg QlW.
Import SiteTracker.
Import QbZv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QaT Qbk QJ Qaf Qab QT QN Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qez QEx.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKS QOS.
Import SourceSemantics.
Import QXN QXT QjH QcQ.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QYb QXU QcQ QW9 Qeg Qkb QEx QUh QF9 QfA Qat QeP QZs QCx QY0 QZt.
Import alignment.
Import QYS QZw QT0 QZx QWW Qay Qdr Qju.
Import Qj0 QN QT QJ Qaf Qeg QWR QaT Qa0 QEx QfA QaN Qkb Qab QY0 QF9 QrI QeP QCx QeW QdId QdQn.
Open Scope N_scope.
Lemma timed_account_calls {F} lower root(s:state 64 F)P:code s=Yi ->YkN8 lower root s P(YuC YOU) ->YkN8 lower root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Cut Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Cut Live). }
unfold YuC in Reader;apply existsb_exists in Reader as(name&In&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name[strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:Yl fin=Yl en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YF5(Yh guestFn_htab_item)eq_refl en fin _(YJ _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(Y0T en fin _(YJ _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YF5(Yh guestFn_u256_eq)eq_refl en fin _(YJ _ _ C _ _ Visit)Ev).
Qed.
Import SiteTracker QbZv Qdop Qdom Qp2 QdVQ Qr1.
Open Scope N_scope.
  Example writers_checked:checked_frame_control(fun _=>false)account_scan_writer YcB=true.
Proof. vm_compute;reflexivity. Qed.
End QedR.
Module QedS.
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
Import QT QN QJ QbX Qai Qc4 Qbg QY QG.
Import alignment.
Import QVQ QaR QaJ QaX QaV Q5u QaN Qaq.
Import words alignment.
Import SourceSemantics.
Import QaJ QbX QqP QiG Qck Qat QeW QHG QaN QG QT QN QJ QbT Qaf Qai Qof QUp QaP Qhi Qeg QcA Qkb Qhl Qj0 QY QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT Qan QqC Qai Qaf QJ QN Qau QG.
Import HostMemory.
Import Qa7 QaP Qgl Qab Qw9 QiG Qaf QaN QbO QJ QN QG Q1Q Qtm QDb Qmi QzZ QGd QY QOy QMq QaJ Qbg QaV QfD QAM QI2 QfA QZ4 QaT Qau QdIa QCH QdIm QcU Qh6 Qai QcA QbT QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qai Qgl Qe7 QaJ QfA QcN QcO Qgr Qu7 QxI QdJ6.
Import panSem.
Import panProps.
Import QT QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QZ4 QcL QcA QbT QdPr.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe.
Import QxI QdJ6 QdJ4 QdJ3 QdJ0 QcO QcN Qfe Qdq QdQ5 QdTg QdTh QdaA.
Import SiteTracker Qu7.
Import Qdom Qdoy Qdoz QY Qaq Qbg QG QbT QcA Qgl Qkb QfA QZ4 QaV Qab QdIa QdJ5 QdPr QdQ4 Qai QN QT QJ Qaf.
Import Parameters.
Import Qbg QG QY QaV Qan.
Import option.
Import Qat QtL.
Import alist.
Import QcR.
Import ffi.
Import QKQ.
Import QYx QSx.
Import QY3 SiteTracker QdES.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI QqP QbX QN QT Qaf QJ QaJ Qdr Qab QaP QEx Qau Qck Qiq Qat QG QY Qa7 Qai QaT QDo QqC Qbg.
Import QeW QtL QPI QZD QU1 QdFz QdET Qh6 QY QcU Qkb QdFn Qaq QdEo QOS QdQq QdQr QdQp QdQs QdIm QdIa QaV Qbg Qat2 Qaf QcA QbT QdSM QdSN QdSO QdSQ Qab QL7 Qck QdPr QZ4 QfA.
Import SiteTracker Qu7.
Import QqP QEx QdQm Qdoy Qdom Qdos QedP QedQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Example wd_start_cut:forallb(cut_entry merge_mark start_mark Ys6)(functions guestAst)=true/\ Yft merge_mark start_mark Ys6 wb=true/\ Yft merge_mark start_mark Ys6 YjU=false/\ forallb(fun p=>true)(YeI merge_mark wb)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_start_sites:exists n,YeI merge_mark wb=List.repeat Yba n.
Proof. exists 4%nat;vm_compute;reflexivity. Qed.
Theorem Ylwj {F}(sys st:state 64 F):code sys=Yi ->reached wb sys YjU st ->exists inc b,reached wb sys Yba inc/\reached Yba inc Ybp b/\ Yl b=Yl inc/\reached Ybp b YjU st/\Yl st=Yl b.
Proof.
intros C R;destruct wd_start_cut as(Closed&Root&Bad&_);destruct wd_start_sites as(many&Only);destruct start_site_marks as(_&N1&N2).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yba)as ->by(exact(List.repeat_spec _ _ _ In1)).
pose proof(YJ _ _ C _ _ Seen)as Ci.
destruct(YNi _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YjU=Yba)in E;rewrite<-E in N1;rewrite start_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct start_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Yba inc Ybp b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YlZ8 t st q(YlZ7 _ _ _ Cb Et)Xq Later). }
destruct(YNi _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YjU=Ybp)in E;rewrite<-E in N2;rewrite start_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybp b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
rewrite E2 in In4,Enter2;change(Yh guestFn_update_builder_from_tx)with YjU in In4,Enter2.
pose proof(YlZ9 c st Cb In4)as ->.
exists inc,b;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact Enter2|reflexivity]]]].
Qed.
Theorem Ylwk input ctxt s0 k high u inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yfx start(high+1) ->reached QG.entry_call start wb u ->reached wb u Yba inc ->high+1<=clock inc ->exists s idx w buf pins directory floor bo arr pl rows n nibu cell,reached QG.entry_call start wb s/\reached wb s withdrawal_merge inc/\w2n YG<=w2n cell/\w2n cell+8<=w2n(w_bs w) /\w2n nibu+64<=w2n cell/\ withdrawal_tables inc bo arr idx w/\system_builder_geometry inc(w_bs w)(w_ts w)arr buf floor/\ Ya2 inc(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ Yv2 inc(w_ts w)pins/\map fst pins=[24;32;48] /\ withdrawal_scan_catalog inc(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\ FLOOKUP(globals inc)YaF=Some(ValWord nibu) /\w2n nibu+64<=floor/\w2n YG<=floor.
Proof.
intros D start U0 P0 Seeds Txs At Path Cut.
pose proof(Yay _ _ _ _ Path)as T4.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YkBC start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(Yk71 bb(strlit "process_withdrawals")YiG caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(Yay _ _ _ _(Yaa _ _ _ _ R1))as T5.
destruct(Yk53 input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk5B input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")YiG caller args(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1&_&_&_&_&Sw&Low&Sp&_) &_)_ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached YiG caller wb(set_locals ls(dec_clock caller))).
{ unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(YkzJ input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs(reached_trans _ _ _ _ _ _ Ent Path)ltac:(lia)Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)as(s&idx&w&buf&pins&directory&floor&Root&To&Eq&Facts).
exists s,idx,w,buf,pins,directory,floor,bo,arr,pl,rows,n,nib,cell.
split;[exact Root|split;[exact To|split;[exact Sw|split;[rewrite Eq;exact Low|split;[exact NibC|exact Facts]]]]].
Qed.
Definition Ylwl {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard YcB first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(YcB,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach YcB(dec_clock hd)q y ->Ylwh y.
Definition Ylwm {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YjU s(While outer_guard YcB)u ->Yl u=Yl s ->Ylwl lower u.
Lemma Ylwn {F} c(y:state 64 F):Ylwh(YdX c y) ->Ylwh y.
Proof. intros((acc&records&T) &R&A);split;[exists acc,records;exact(YlYt(YdX c y)y acc records eq_refl T)|split;[exact(Ylwa(YdX c y)y R eq_refl eq_refl eq_refl eq_refl)|exact A]]. Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
End Facts.
End QedS.
Module QedT.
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
Import QU QT Qap QQ QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QiW Qyf.
Import QlF QJ QY Qe3 Qap Qbq Qas QhC QaR Qo8.
Import Classical.
Import Qv2 QVH Qasb QaN QfA QCT QZ4 QcL Qac QdPm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKl QdPr.
Import HostMemory.
Import Qgr IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QGR QedQ QedS Qdom.
Local Abbreviation row_fee:=Qdp6.row_fee.
Local Abbreviation YIK:=Qdp4.YIK.
Definition counted_price m tail:N:=YF YjU+(YF YTy+(YF YNU+(YF Y86+ (1+((account_row_price+YF account_loop+(YF account_loop+row_fee)*m)+tail))))).
Import Qa5h Qy4 Qyf Qbq QhC Qdss.
Lemma loop_arena {F}:@YaD3 F account_loop.
Proof. exact(YvQ _ Yatk account_loop ltac:(vm_compute;reflexivity)). Qed.
Definition Ylwo:=Eval vm_compute in counted_price(YCl 24)wd_tail_cost.
Print Ylwo.
Local Opaque Qdp6.row_fee Qdp4.YIK account_row_price.
Theorem builder_paid {F} root(start s:state 64 F):count_at_site root start YNU(strlit "aw") (YCl 24) ->YkMI root start 0 ->reached root start YjU s ->mapped s ->has_heap s ->Y7 s ->Ylwm 0 s ->Yeh YIK s YjU Ylwo.
Proof.
intros Ac Out At M H A Known.
change Ylwo with(counted_price(YCl 24)wd_tail_cost);unfold counted_price.
pose proof(reached_root YjU s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YF YjU)with(YF(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YTy))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YTy in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
set(z:=set_var(strlit "aw")w y)in*.
destruct(Ac z(reached_trans _ _ _ _ _ _ At R2)M A)as(acc&m&Az&Cz&Bound).
replace(YF YNU)with(YF(Dec(strlit "cap")One(Ye5Y(strlit "aw"))Y86))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YJY z _ acc m c Az Cz Vc)as ->.
rewrite Ykvx in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Y0K YIK u _ _ _(Qdp3.YlZW YIK account_row_price YjU s u(strlit "i")(strlit "cap")YcB row_fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Ys1 YIK _ _ _ _ Ykvw(YdP _ _ _ _(account_row_work F)))_(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+intros st gv rr tt kk Rows Mt Ht Test NZ Fuel Run Nm Wk.
pose proof(Known u(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl st Rows gv rr tt Test NZ Fuel Run Nm(N.le_0_l _))as Facts.
exact(proj1(Ylwi(dec_clock st)Mt Facts(dec_clock st)tt rr kk(reached_root _ _)Mt Ht Run ltac:(destruct Nm as[->| ->];reflexivity)Wk)).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.add_le_mono_l,N.mul_le_mono_l;exact Bound.
- intros q Eq Hq.
pose proof(reached_trans _ _ _ _ _ _ At(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq)))as Rq.
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbH)u)(seq_right_run _ _ _ _ Eq)))as Mq.
pose proof(loop_arena u q None Mu A Eq I)as Aq.
refine(QiX.YBm _ _ _ _ _ Mq Hq _);[vm_compute;reflexivity|].
intros rr tt kk;unfold wd_tail_cost;rewrite storage_tail_shape in Rq|-*.
eapply(YZY _ _ _ _ _ _ _ _ _ _ _ Rq);intros vv VV Rc t res j.
exact(YkMS root start 0 Out _ res t j(conj Rc Aq)Mq).
Qed.
End QedT.
Module QedU.
Import QaX QaCl.
Import Qe7 QfA QX9 QdJ9 Qgr QbX QdJ8 QdJA Qjf.
Import ProtectedGlobal QaA QbY.
Import Qa7 Qau QT QQ QN Qhi Qab QaT QJ Qaf QY Qeg.
Import SiteTracker.
Import Qiq QaP.
Import Qac.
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
Import Qaf Qab QaN QaX QaP Qau QaCl Qac.
Import QN QT QJ Qe7 QfA QX9 QdJ9 Qgr.
Import QbX QdJ8 QdJA Qjf QY FrameIterationWork QG.
Import QQ ProtectedGlobal QaA QbY.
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
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaP.
Import Qac.
Import QG QbJ QaN.
Import Qb5.
  Import Qasb.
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
Import QeN Qb9O QwS Q0M QdL8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbJ QdLD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YBI:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXj QdPI QdL8 QdLD QdXg QdXh QdXl QdQu QdQw QL7 Qck.
  Theorem Ylwp {F}(initial x:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial merge_program x ->Yh1 x hp owns bs ts arr old others ->outer_entries x 0 ->Yb0 merge_program x YBI(union_allowance inner_limit).
Proof.
intros M At T Empty;pose proof(YJ _ _(proj1 M)_ _ At)as Cx.
intros u res t k Ru Mu;pose proof(reached_trans _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(Ykii x YBI u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)];[exfalso;exact(Ykim x u L)|].
assert(Ns:Ykin site=true)by(destruct site;try reflexivity;contradiction).
destruct(direct_credits initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|(y&Ry&_&Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Empty _ _(reached_trans _ _ _ _ _ _ Ry Re)Ev)as(n& -> &Le).
destruct(QeN.lreach_first _ _ _ _ Lw)as[(-> &_)|(p6&u6&E6&_)];[contradiction|].
assert(Z:n=n2w 0)by(rewrite<-(n2w_w2n n);f_equal;lia);subst n.
inversion E6;subst;match goal with H:eval _(Cmp _ _ _)=Some(ValWord ?w),W:?w<>_|-_=>apply W;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;injection H as<-;reflexivity end.
Qed.
Definition Ylwq:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)0.
Lemma Ylwr:priced_merge(union_allowance inner_limit)0=Ylwq.
Proof. vm_compute;reflexivity. Qed.
Print Ylwq.
Theorem Ylws {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:mapped initial ->reached QG.entry_call initial merge_program x ->Ya2 x bs pl rows n bo arr tx log builder ->Yqh x ->Qb5.Ybr x merge_program Ylwq.
Proof.
intros M A Tables Empty.
destruct(YkzV x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(Ykzc initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
rewrite<-Ylwr.
exact(priced_merge_work x(union_allowance inner_limit)0(path_mapped _ _ _ _ M A) (Ylwp initial x hp _ bs tx _ old fresh M A Top Zero)Zero).
Qed.
End QedU.
Module QedV.
Import QWV Qv6 QWt QXi Qha QW1 QaBZ QYa Qc5 Qms Qai Qhi Qgq QcA QY Qjs Qj0 Qh8 QlP Qnk QnZ Qn0 Qnl QdZ QoE Qp2 QyK Qyw.
Import SiteTracker QiQ.
Import QJ Qaf Qac Qew Qeg Qab QaN Qag QT QU.
Import QaP ProtectedGlobal Qfj.
Import Qcy Qlr QaT.
Import QZA Qcv Qoq QTP Qa0 Qbk QaK QZ Qa7 Qau Qae QQ QayV QdVU Qc6 QcL QdVP QdVQ QdVV QdVX.
Import extra.
Import Qdr QB2 QBq Qdoo Qdop Qdoq Qkr Qxu Qay.
Import Qc4B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qc4I QW2 Qb6W QazN Qih Qew Qat Qkb QfA Qp8 QZ QT Qag Qc4F Qb7Z Qc4H QU Qan Qah QAg Qauv Qc4D Qc4Q Qc4E Qc4C QdL QQ QcR Qac Qai QdZ Qb8H Qaf QJ QaW Qab QcTW Qawi QY Qau QG Qay QaT QfD QcA QbT Qae QPY Qeg QlW.
Import SiteTracker.
Import QbZv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 QaK Qae Qa0 Qde QbA QaT Qbk Qck QZ QQ QG QJ Qaf QY Qab Qac QU QT Qag Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qez QEx.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKS QOS.
Import SourceSemantics.
Import QXN QXT QjH QcQ Qai Qan QcR Qah QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QYb QXU QcQ QW9 QVJ QVv Qew Qeg QbT QcA Qkb QEx Qai Qag QUh QF9 QfA QZv Qat QUH QZs QCx QY0 QL7 QZt.
Import alignment.
Import Qxa QYS QZw QT0 QZx QPY Qcv Qcy QWW Qay Qdr QfN Qie Qeo Qju.
Import Qj0 QT QJ Qaf QU QY QZ Qar7 QaK Qarw QL7 Qeg QWR QaT Qa0 QEx Qag QfA QaN Qkb QcA Qab QY0 QF9 QCx Qf2 QeW QdId QdQn.
Open Scope N_scope.
Import SiteTracker QbZv QdL Qih QaW QedP Qdop Qdom QCF Qp2 QdVQ Qr1 QVv.
Import Qc4G Qew QedR QedQ QdpG.
Open Scope N_scope.
  Definition Ylwt {F}(y:state 64 F):Prop:=Ylwh y/\index_site y.
Theorem Ylwu input ctxt s0 k body en b first hd w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached Yba en Ybp b ->Yl b=Yl en ->reached Ybp b(While outer_guard YcB)first ->Yl first=Yl b ->rows_from outer_guard YcB first hd ->Ya2 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yv2 en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->forall wg r0 v0,eval hd outer_guard=Some(ValWord wg) ->wg<>n2w 0 ->clock hd<>0 ->evaluate(YcB,dec_clock hd)=(r0,v0) ->(r0=None \/r0=Some panSem.Continue) ->lower<=clock v0 ->forall q y,lreach YcB(dec_clock hd)q y ->Ylwt y.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B B0 Here Entry Rows Group Pin Catalog NibFloor SpongeFloor wg r0 v0 Gg Nzg Ckg Evg Contg Late qz yz Lb.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YJ _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(YJ _ _ C _ _ B)as Cb.
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybo en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yao b tx 16(Yq item))by(change(Yao(Yl b)tx 16(Yq item));rewrite B0;exact Slot).
assert(Peer:YR8 en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)by(intros[];reflexivity).
destruct(Y8Z en bo arr idx w W(YMr input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YD bs))in KeyLow.
change(w2n(YD bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YD bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YD bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya2 y bs pl rows n bo arr tx log builder/\Yv2 y tx pins/\ YR8 y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Writers:forall x,reached Ybp b YcB x ->Q(Yl x) ->YkN8 lower YcB x Q(YuC YOU)).
{ intros x It Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeAn b x tx(Yq item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YJ _ _ Cb _ _ It)as Cx.
intros f vs cmd ls rt Check Lookup u result v Visit Run WriterTime(Gu&Pu&Present&Cell&Current).
unfold YuC in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\YpS h parts records zones more rs zs/\ YcV result top directory more rs zs/\Ymj result top bs pl rows n bo arr tx log builder more rs zs/\ Ya2 result bs pl rows n bo arr tx log builder/\ Yrm result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFs tx cell pins a ->memory result a=memory u a) /\YLX u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMr input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeBP u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeB0 input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeBF u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(YkzK input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P WriterTime B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YOU map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Ysk).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Ysk List.In];tauto. }
refine(YeCQ start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yab _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeCz start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yq q=Yq item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yq item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Ye9S x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya8 x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye45 u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(Ye9F h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeD0 h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
assert(Step:forall x out r,reached Ybp b YcB x ->evaluate(YcB,x)=(r,out) ->YYv r ->lower<=clock out ->Q(Yl x) ->Q(Yl out)).
{ intros x out r It Body Good Time Init;pose proof(YJ _ _ Cb _ _ It)as Cx.
exact(checked_timed_frame lower YcB x Q Cx(fun _=>false)account_scan_writer(timed_account_calls lower _ x Q Cx(Writers x It Init))ltac:(intros q0 X;discriminate X)YcB writers_checked x out r(reached_root _ _)Body Good Time Init). }
set(YHu:=While outer_guard YcB)in*.
assert(Prefix:forall a c,rows_from a c first hd ->lower<=clock hd ->a=outer_guard ->c=YcB ->Q(Yl hd) /\reached YHu first YHu hd).
{ clear Rows Gg Ckg Evg Late Lb;intros a c Rs;induction Rs as[|x y' r w1 Rs IH G Nz Ck B1 Cont];intros Cut -> ->;[exact(conj Start(reached_root _ _))|].
pose proof(evaluate_clock _ _ _ _ B1)as Tick;change(clock(dec_clock x))with(clock x-1)in Tick.
destruct(IH ltac:(lia)eq_refl eq_refl)as(Ix&Rx).
assert(It:reached YHu first YcB(dec_clock x))by(eapply reached_child;[exact Rx|exact(while_body_run _ _ _ _ G Nz Ck)]).
split;[|eapply reached_child;[exact Rx|exact(while_next_run _ _ _ _ _ _ G Nz Ck B1 Cont)]].
exact(Step(dec_clock x)y' r(reached_trans _ _ _ _ _ _ Here It)B1 ltac:(destruct Cont as[-> | ->];exact Logic.I)Cut Ix). }
pose proof(evaluate_clock _ _ _ _ Evg)as Tick;change(clock(dec_clock hd))with(clock hd-1)in Tick.
destruct(Prefix _ _ Rows ltac:(lia)eq_refl eq_refl)as(Ih&Rh).
set(x:=dec_clock hd)in*.
assert(It:reached YHu first YcB x)by(eapply reached_child;[exact Rh|exact(while_body_run _ _ _ _ Gg Nzg Ckg)]).
pose proof(reached_trans _ _ _ _ _ _ Here It)as Ax.
pose proof(YJ _ _ Cb _ _ Ax)as Cx.
assert(TimeAll:forall p u,reached YcB x p u ->lower<=clock(snd(evaluate(p,u)))).
{ intros p u R;pose proof(YaP _ _ _ _ R)as T;rewrite Evg in T;cbn[snd]in T;lia. }
pose proof(timed_account_calls lower _ x Q Cx(Writers x Ax Ih))as Timed.
assert(Calls:YlG YcB x Q account_scan_writer).
{ intros site caller f args cmd ls rt At0 Call Allowed Enter z v Run Prev.
pose proof(YeS YcB x site caller f args cmd ls rt(Yaa _ _ _ _ At0)Call Enter)as In0.
destruct Enter as(vs&_&Look&_);rewrite(Yda _ _ _ _ Cx At0)in Look.
pose proof(TimeAll _ _ In0)as T;rewrite Run in T;cbn[snd]in T.
exact(Timed f vs cmd ls rt Allowed Look _ z v In0 Run T Prev). }
assert(Qy:Q(Yl yz)).
{ destruct(YgTA YcB x Q Cx(fun _=>false)account_scan_writer Calls(fun p Bad=>ltac:(discriminate Bad))writers_checked Ih qz yz Lb)as[(Py&_)|(p' &y' &Bad&_)];[exact Py|discriminate Bad]. }
pose proof(reached_trans _ _ _ _ _ _ B(reached_trans _ _ _ _ _ _ Ax(Yaa _ _ _ _ Lb)))as Ay.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ ToMerge Ay))as My.
destruct Qy as(Gy&_&_&_&Catalogy).
change(Ya2 yz bs pl rows n bo arr tx log builder)in Gy.
destruct(withdrawal_scan_catalog_frame(Yl yz)yz bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId yz))Catalogy)as(hp&segments&records&zones&Dir&_).
split;[split;[|split]|].
- destruct Dir as(_&Acc&_&_&Index&Lists).
assert(Ix:YY0 yz hp directory segments records).
{ destruct Index as[Empty|(Owned&Rws)];[left;exact Empty|right;split;[exact Owned|]].
refine(Ybmf yz directory _ _ _ _ Rws).
intros v Fv;exact(Fv yz(fun _ _ _ _ _=>eq_refl)). }
exists directory,records;split;[exact Acc|split;[exact(Yl7G yz hp directory _ _ My Ix)|split]].
+destruct Ix as[(ks&ns&ord&half&_&_&Empty&_)|(Owned&Rws)];[left;exact Empty|exact(Ybmd yz directory hp 20 24 _ _ Owned Rws)].
+intros ad Rad k1.
destruct(catalog_lists _ _ _ _ _ Lists ad Rad k1)as(l&data&used&cap&Fld&Vec&Used&_&_&_&Before1&Span&_).
exists l,used;split;[exact Fld|exists data,cap;exact(conj Vec(conj Used(conj Before1 Span)))].
- destruct(YMr input ctxt s0 k body _ yz D Root(reached_trans _ _ _ _ _ _ At Ay))as(bs' &Name&Key).
pose proof Gy as(hq&_&_&_&_&_&_&_&BsU&_).
change(FLOOKUP(globals yz)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
exact(Ylwb yz bs pl rows n bo arr tx log builder Gy(conj KeyLow KeyEnd)Key).
- destruct Gy as(hq&_&_&Hq&Al&_);exact(ex_intro _ hq(conj Hq Al)).
- destruct(withdrawal_scan_catalog_frame(Yl yz)yz bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId yz))Catalogy)as(hr&sg&rc&zn&Dr&_&Ix&_).
destruct Gy as(hq&old1&fresh1&Hq&_&_&_&_&_&_&Bl1&Tx1&_&Gr1&_).
destruct(Ix hq old1 fresh1 Hq Bl1 Tx1 Gr1)as(r1&Nm1&Sz1&_&Rd1&_&Ap1&_).
assert(Ky:FLOOKUP(globals yz)Ybt=Some(ValWord buf)).
{ assert(KBb:FLOOKUP(globals b)Ybt=Some(ValWord buf))by(change(FLOOKUP(globals(Yl b))Ybt=Some(ValWord buf));rewrite B0;exact KB).
rewrite(proj2(Yaj _ _(proj1 builder_key_checks)Ybp b _ _ Cb account_scan_key_scope(reached_trans _ _ _ _ _ _ Ax(Yaa _ _ _ _ Lb))));exact KBb. }
exists hq,r1,buf;split;[exact Hq|split;[exact Ky|split;[pose proof(w2n_lt tx);lia|split;[exact Nm1|split;[exact Sz1|split;[exact Rd1|]]]]]].
intros c0 n0 Seg;apply or_comm;exact(Ap1 buf 64 c0 n0(conj eq_refl eq_refl)Seg).
Qed.
End QedV.
Module QedW.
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
Import QT QN QJ QbX Qc4 QY QG.
Import alignment.
Import QVQ QaR QaJ QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QaJ QbX QiG Qat QHG QaN QG QT QN QJ Qaf Qof QUp QaP QcH Qhi Qeg Qhl Qj0 QY QBb QaI Qab Qaw Qao Qfp.
Import finite_map alist.
Import QT QqC Qaf QJ QN Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG Qaf QaN QbO QJ QN QG Q1Q Qtm QDb Qmi QzZ QGd Qaw QY QOy QMq QaJ QfD QAM QfA QZ4 QaT Qau QdIa QCH QdIm QcU Qh6 QbV QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qaw QcH Qb6 Qe7 QaJ QbV QfA QcN QcO Qgr Qu7 QxI QdJ6.
Import panSem.
Import panProps.
Import QT QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QZ4 QcL QdPr.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe.
Import QxI QdJ6 QdJ4 QdJ3 QdJ0 QcO QcN Qfe Qdq QdQ5 QdTg QdTh QdaA.
Import SiteTracker Qu7.
Import Qdom Qdoz Qdp0 QY QG QfA QZ4 Qab QdIa QdJ5 QdPr QdQ4 QN QT QJ Qaf.
Import Parameters.
Import QG QY Qaw.
Import option.
Import Qat QtL.
Import alist.
Import ffi.
Import QKQ.
Import QYx.
Import QY3 SiteTracker QdES.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI QbX QN QT Qaf QJ QaJ Qdr Qab QaP QEx Qau Qiq Qat QG QY Qa7 QaT QDo QqC.
Import QtL QPI QZD QU1 QdFz QdET Qh6 QY QcU QdFn QdEo QOS QdQq QdQr QdQp QdQs QdIm QdIa Qaf QdSM QdSN QdSO QdSQ Qab QL7 QdPr QZ4 QfA.
Import SiteTracker Qu7.
Import QEx QdQm Qdp0 Qdom.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Import QedS QdpG QedV.
  Definition Ylwv {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard YcB first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(YcB,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach YcB(dec_clock hd)q y ->Ylwt y.
Definition Ylww {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YjU s(While outer_guard YcB)u ->Yl u=Yl s ->Ylwv lower u.
Lemma Ylwx {F} c(y:state 64 F):Ylwt(YdX c y) ->Ylwt y.
Proof. intros(A&B);exact(conj(Ylwn c y A)(YlaG c y B)). Qed.
Lemma Ylwy {F} c(s:state 64 F):Ylww c(YdX c s) ->Ylww 0 s.
Proof.
intros H u R E hd Rows w r v G Nz Ck Ev Cont _ q y L.
apply(Ylwx c).
refine(H(YdX c u)(Yju c _ _ _ _ R)E(YdX c hd)(more_rows c _ _ _ _ Rows)w r(YdX c v)_ Nz _ _ Cont _ q _ _).
- unfold YdX;rewrite eval_set_clock;exact G.
- unfold YdX;cbn;lia.
- rewrite YkMW by exact Ck;apply Y1F;[exact Ev|destruct Cont as[-> | ->];discriminate].
- unfold YdX;cbn;lia.
- rewrite YkMW by exact Ck;exact(YlZD c _ _ _ _ L).
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem Ylwz:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)wb sys ->reached wb sys YjU s ->Ylww 0 s).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yju 2 _ _ _ _ Root)as R1;pose proof(Yju 2 _ _ _ _ At)as R2.
apply(Ylwy 2 s);change(YdX 2(set_clock k s0))with(set_clock(k+2)s0)in R1.
set(sys1:=YdX 2 sys)in*;set(s1:=YdX 2 s)in*.
intros fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Time:2<=clock fh)by(pose proof(YlYN _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
destruct(Ylwj sys1 s1(YJ _ _(proj1 M)_ _ R1)R2)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(Ylwk input ctxt s0(k+2)(0+1)sys1 inc D U1 P1 Seeds Txs R1 Route ltac:(lia))as(body&idx&w&buf&pins&directory&floor&bo&arr&pl&rows&n&nib&cell&Rb&To&Low&Sp&NibC&W& [KB _ _ Arr Al Hi _] &Group&Pin&Off&Catalog&Nib&NibFloor&SpongeFloor).
exact(Ylwu input ctxt s0(k+2)body inc b fh hd w pl rows n bo arr idx buf cell pins nib(0+1)directory floor D Rb To W KB Arr Al Hi Low Sp Nib NibC Off U1 P1 Build Frame Visit Entry Rs Group Pin Catalog NibFloor SpongeFloor ww rr vv Gg Nz Ck Ev Cont ltac:(lia)).
Qed.
End Facts.
End QedW.
Module QedX.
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
Import QG Qg1 QaA QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ QaA Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 QcL Qwz QJ.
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
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QQ QdP QG5 QAZ QBo QgA Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QTw QnM.
Import Qdes.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ.
Import Parameters.
Import HostMemory.
Import Qat QT QQ QJ Qab QnN QN QaT Qau Qkr QmN QTw QW2 QAb Qnr QiX Qfc QdP.
Import QcK QCL QnM Q4q QQz.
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
Import QG Qg1 QaA QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ QaA Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 QcL Qwz QJ.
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
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QQ QdP QG5 QAZ QBo QgA Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QTw QnM.
Import Qdes Q4q Qdeu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdev Qdf5 Qkr QmN QAb QJ Qfc Qf5.
Import Qha QWO Qnr.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QeN QJ QN QT SiteTracker QqW QQv QQ Qbb.
Import Qau QbIg Qnr Qat Qbs Qbh QWO QaT QedP Qdpo.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
  Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Local Opaque call_table.
Lemma Ylx0 {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->YlwX u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->YcR lean_rate(set_locals ls(dec_clock u))b QdUn.get_60.
Proof.
intros M H(hp&bs&tx&mark&tc&bc&Hp&Cap&_&Bs&Ts&_&_&_&_&T2&T3)Kk En.
assert(Sel:exists base target,FLOOKUP(globals u)k=Some(ValWord base) /\YlwW u hp base 48 32 target)by(destruct Kk as[->| ->];[exists tx,tc|exists bs,bc];(split;assumption)).
destruct Sel as(base&target&Gk& ((_&Cl) &Wd&Rd)).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
rewrite Cl in Cell;injection Cell as<-.
set(en:=set_locals ls(dec_clock u)).
refine(QdUn.YW0 lean_rate en hp target _(H:has_heap en)).
split;[exact M|split;[exact T|split;[exact Hp|split;[exact Cap|exact(YlwY u en hp target Rd eq_refl eq_refl eq_refl)]]]].
Qed.
Theorem Ylx1 {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->YlwX e) ->Ybx lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->YcR lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YjG _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-YcR _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(YeA _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(YEE lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YGJ root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(Ylwa s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply Ykc;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUn.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Yxy;[exact Me|intros b ls rt En;exact(Ylx0 en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(Ylwa en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply Ykc;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUn.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Ykc.
- apply alive_call;[exact M2|intros b ls rt En;exact(Ylx0 en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply Ykc;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Theorem Ylx2 {F}(e:state 64 F):mapped e ->has_heap e ->YlwX e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->YcR lean_rate e getc code_fee.
Proof.
intros M H R(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
refine(Ylx1 getc e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(Ylwd e u M R Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(Yp7 getc e e2(proj2 own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
End QedX.
Module QedY.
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
Import QN QT Qa6 QlW QQ Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ Qac Qag.
Import list.
Import QN QT Qbb QfC Qab QaP QQ QJ Qeg.
Import panSem.
Import QfA QbJ QJ QaX QQ QaA QT QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import Qag QQ QJ QN QT Qbs QaI QaX Qac QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import alist.
Import Qch QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qes Qbq.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qjc Qh8.
Import QN1 QKQ Qat QQm Qau Qbs QN QT QJ Qag QQ QaX Qac QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QaX.
Import QN1 QZY Qb0z QQ QaI Qfx Qac QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QaA Qbs QhK QcYT QcYU QT QQ QaI Qac QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Q8L Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 QcY8 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qch QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1 Qpc.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QpM QSX Qvv QyQ QaR QfC Qa3.
Import Qes Qbq.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qag Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx QvN.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O Qbq.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QR0 QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qch Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qag Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac.
Import QR0 QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC Qbq QLr Qes Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qjc Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb Qac Qag.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ Qch QCy Qcw QAm QbLX QcZO QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QkH.
Import Qag Qch Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QT.
Import Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QkI Qab Qac QgA QfJ QmF QgG Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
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
Import Qnv Qg1 Qsd Qht QoW Qmo QSD.
Import Qun.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF Q8A.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo Qsf QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qjc Qh8.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qac Qdr Qab QaP QT Qag QQ QJ QN QEx Qau Qiq Qat QaT QDo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QJ QN QT QQ Qac QbX QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QEx QbQ5 Qc4 Qke Qpc Qao1 Qdr QqC QJ Qab QQ QN QT Qac QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R Qrv QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 QdDy Qag QdES QdEo QdFk.
Import QdFo QdBm Qpc Qau.
Import QaR Qe3 QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau Qjc QcIx QcJ1 QdEo QcJb.
Import QdDc QdFo QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QA2 QuM Qp5 Qjf Qe7 Qes Qe3 Qbq QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QN Qf1 QZh.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import Qch SiteTracker QiQ.
Import QJ Qac Qeg Qab QaN Qjc Qag QT.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA QTP Qa7 Qau QQ QdVU Qc6 QcL QEu QdVP QdVQ QdVV QdVX.
Import extra.
Import Qdr QBq Qdon Qdoo Qdop Qdoq Qkr Qxu Qdor.
Import Qjc SiteTracker Qdos.
Import Qag QdoE QEu IRPreSettled QdoH.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qdp2 Qdov Qdpn.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Local Abbreviation asb:=YcB.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Import Qdp2 Qdpq QedP QedQ QdpG Qdpn Qdpp QedX.
  Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->Ylwh y.
Hypothesis Sites:forall q y,lreach asb x q y ->index_site y.
Lemma site_state c z ls:lreach asb x c z ->let y:=set_locals ls(dec_clock z)in mapped z/\mapped y/\(exists acc records,YlYs y acc records) /\YlwX y/\Yzy(globals y).
Proof.
intros L y;pose proof(path_mapped _ _ _ _ Mx(Yaa _ _ _ _ L))as Mz;destruct(Facts c z L)as((acc&records&T) &Cr&Al).
split;[exact Mz|split;[exact Mz|split;[|split]]].
- exists acc,records;exact(YlYt z y acc records eq_refl T).
- exact(Ylwa z y Cr eq_refl eq_refl eq_refl eq_refl).
- exact Al.
Qed.
Local Abbreviation rate:=least_rate.
Local Opaque list_quote least_rate one_rate short_ok arena_check YlXY.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->Yzy(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(YlZT p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlZ4 asb x one_rate least_rate p n b 8(list_quote_ok asb x p n Qq)YlbM Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance YlYh.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(YlYj _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change YlYh.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(YlYj _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(YlYm _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(YeC drop s t r ltac:(vm_compute;reflexivity)M H E(YTe r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yap _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,Yru;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YlZK(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(YlZQ c args(Qch.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(YlYr _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc Qdpo.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YlZK(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(Ylx2 _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
Local Abbreviation startb:=(Yh guestFn_idx_start_account).
Lemma start_row:settled asb x 0 rate startb YlbH.
Proof.
apply(YlbJ asb x least_rate(N.le_refl _));intros s R.
destruct(YlZK(strlit "idx_start_account")startb _ x s start_closed start_scope(proj1 start_own)(proj2 start_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
exact(YlbL z _(Sites c z L)eq_refl eq_refl eq_refl eq_refl).
Qed.
  Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(Qdpo.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl6o;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact start_row|assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Local Opaque Qdou.site_quote Qdny.scan_quote least_rate row_fee YcB row_site.
Theorem Ylx3 {F}(x:state 64 F):mapped x ->(forall q y,lreach asb x q y ->Ylwh y/\index_site y) ->settled asb x 0 least_rate asb row_fee.
Proof.
intros Mx Facts.
exact(Qdou.YlZ3 asb x 0 least_rate Qdny.scan_quote row_open(Qdny.scan_quote_ok asb x)(fun _=>None)(no_rows asb x)row_site(row_site_ok x Mx(fun q y L=>proj1(Facts q y L))(fun q y L=>proj2(Facts q y L)))60 asb row_fee row_cost_ok).
Qed.
Lemma Ylx4 {F}(x:state 64 F)C:least_rate<=C ->mapped x ->(forall q y,lreach asb x q y ->Ylwh y/\index_site y) ->settled asb x 0 C asb row_fee.
Proof.
intros Le Mx Facts.
pose proof(YlZ5 asb x least_rate C asb row_fee 0(Ylx3 x Mx Facts)(Yl4y asb QGR.Ykvw)Le)as Z.
rewrite N.mul_0_r,N.sub_0_r in Z;exact Z.
Qed.
End QedY.
Module QedZ.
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
Import QU QT Qap QQ QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QiW Qyf.
Import QlF QJ QY Qe3 Qap Qbq Qas QhC QaR Qo8.
Import Classical.
Import Qv2 QVH Qasb QaN QfA QCT QZ4 QcL Qac QdPm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKl QdPr.
Import HostMemory.
Import Qgr IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QedW QedY.
  Import QGR Qdom.
Local Abbreviation row_fee:=Qdpq.row_fee.
Definition Ylx5 m tail:N:=YF YjU+(YF YTy+(YF YNU+(YF Y86+ (1+((account_row_price+YF account_loop+(YF account_loop+row_fee)*m)+tail))))).
Import Qa5h Qy4 Qyf Qbq QhC Qdss.
Lemma loop_arena {F}:@YaD3 F account_loop.
Proof. exact(YvQ _ Yatk account_loop ltac:(vm_compute;reflexivity)). Qed.
Definition Ylx6:=Eval vm_compute in Ylx5(YCl 24)wd_tail_cost.
Print Ylx6.
Local Opaque Qdpq.row_fee Qdpn.least_rate account_row_price.
Theorem Ylx7 {F}(C:N)root(start s:state 64 F):Qdpn.least_rate<=C ->count_at_site root start YNU(strlit "aw") (YCl 24) ->YkMI root start 0 ->reached root start YjU s ->mapped s ->has_heap s ->Y7 s ->Ylww 0 s ->Yeh C s YjU Ylx6.
Proof.
intros LeC Ac Out At M H A Known.
change Ylx6 with(Ylx5(YCl 24)wd_tail_cost);unfold Ylx5.
pose proof(reached_root YjU s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YF YjU)with(YF(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YTy))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YTy in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
set(z:=set_var(strlit "aw")w y)in*.
destruct(Ac z(reached_trans _ _ _ _ _ _ At R2)M A)as(acc&m&Az&Cz&Bound).
replace(YF YNU)with(YF(Dec(strlit "cap")One(Ye5Y(strlit "aw"))Y86))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YJY z _ acc m c Az Cz Vc)as ->.
rewrite Ykvx in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Y0K C u _ _ _(Qdp3.YlZW C account_row_price YjU s u(strlit "i")(strlit "cap")YcB row_fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Ys1 C _ _ _ _ Ykvw(YdP _ _ _ _(account_row_work F)))_(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+intros st gv rr tt kk Rows Mt Ht Test NZ Fuel Run Nm Wk.
pose proof(Known u(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl st Rows gv rr tt Test NZ Fuel Run Nm(N.le_0_l _))as Facts.
exact(proj1(Ylx4(dec_clock st)C LeC Mt Facts(dec_clock st)tt rr kk(reached_root _ _)Mt Ht Run ltac:(destruct Nm as[->| ->];reflexivity)Wk)).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.add_le_mono_l,N.mul_le_mono_l;exact Bound.
- intros q Eq Hq.
pose proof(reached_trans _ _ _ _ _ _ At(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq)))as Rq.
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbH)u)(seq_right_run _ _ _ _ Eq)))as Mq.
pose proof(loop_arena u q None Mu A Eq I)as Aq.
refine(QiX.YBm _ _ _ _ _ Mq Hq _);[vm_compute;reflexivity|].
intros rr tt kk;unfold wd_tail_cost;rewrite storage_tail_shape in Rq|-*.
eapply(YZY _ _ _ _ _ _ _ _ _ _ _ Rq);intros vv VV Rc t res j.
exact(YkMS root start 0 Out _ res t j(conj Rc Aq)Mq).
Qed.
End QedZ.
Module Qeda.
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
Import QT Qb5 Qap QQ QN QbY QaA.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 Qb5.
Import QlF QJ Qe3 Qap Qas QhC QaR Qo8.
Import Classical.
Import Qv2 QVH Qasb QaN QfA QZ4 QcL QdPm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKl QdPr.
Import HostMemory.
Import Qgr IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QGR QedO.
Definition counted_price m tail:N:=YF YjU+(YF YTy+(YF YNU+(YF Y86+ (1+((account_row_price+YF account_loop+(YF account_loop+scan_fee)*m)+tail))))).
Import Qy4 QhC.
Import QedT Qgl Qdso QDX.
Local Abbreviation low_fee:=QedU.Ylwq.
Local Opaque QedU.Ylwq.
Local Abbreviation account_low:=QedZ.Ylx6.
Local Opaque QedZ.Ylx6.
Definition Ylx8:=6+account_low+low_fee.
Lemma Ylx9 {F} root(start:state 64 F)C:YbF C root start(panLang.Return(panLang.Const(n2w 0)))2.
Proof.
apply Ys1;[vm_compute;reflexivity|].
intros s r t k R M E Nt W;rewrite YaW in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate.
Qed.
Theorem YlxA {F} root(start:state 64 F)C:Qdpn.least_rate<=C ->count_at_site root start YNU(strlit "aw") (YCl 24) ->YkMI root start 0 -> (forall st,reached root start merge_program st ->Ybr st merge_program low_fee) -> (forall st,reached root start Yih st ->Y7 st) -> (forall st,reached root start YjU st ->QedW.Ylww 0 st) ->YbF C root start Yih Ylx8.
Proof.
intros Big Ac Out Merge Arena Known s R M H.
pose proof(Arena _ R)as A.
unfold Yih,Yh in R|-*;cbn[guestFn_incorporate_tx_into_block body]in R|-*.
refine(QiX.at_seq C _ _ _(1+(account_low+0)) (1+((1+(low_fee+0))+2))_ _).
- refine(QiX.at_call C _ _ _ _ account_low 0 M H _ _ _);[|reflexivity|intros;discriminate].
intros b ls rt En.
pose proof(called_run(Some(None,None))_ _ _ _ _ _ En)as Run.
pose proof(YxX _ _ _ _ _ _ YjU M En ltac:(vm_compute;reflexivity))as Body;subst b.
exact(QedZ.Ylx7 C root start _ Big Ac Out(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run)M H A(Known _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run))).
- intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Eu))as Ru.
pose proof(YI _ _ _ _ Eu M)as Mu.
refine(QiX.at_seq C _ _ _(1+(low_fee+0))2 _ _).
+refine(QiX.at_call C _ _ _ _ low_fee 0 Mu Hu _ _ _);[|reflexivity|intros;discriminate].
intros b ls rt En.
pose proof(called_run(Some(None,None))_ _ _ _ _ _ En)as Run.
pose proof(YxX _ _ _ _ _ _ merge_program Mu En ltac:(vm_compute;reflexivity))as Body;subst b.
refine(QiX.YBm C(set_locals ls(dec_clock u))merge_program low_fee _ Mu Hu _);[vm_compute;reflexivity|].
exact(Merge _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))Run)).
+intros t Et Ht.
exact(Ylx9 root start C t(reached_child _ _ _ _ _ _ Ru(seq_right_run _ _ _ _ Et))(YI _ _ _ _ Et Mu)Ht).
Qed.
End Qeda.
Module Qedb.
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
Import QT QN QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QCJ.
Import QJ Qe3 QhC QaR Qo8.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import QcL.
Section Rate.
Context {F:Type} (C:N).
End Rate.
End Qedb.
Module Qedc.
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
Import QdW Qfc Qii Qf5 QnI QkB QJ QQ QN QT QdpI QaA Qap.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG QzE.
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
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd QuX Qm9 QI2 QXZ QMq QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt Qcrs QOJ QtM QSE Qcsn Qcsh Que QFD QzS QkH.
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
Import QN QQ QaN Qpl QcU QJ Qab QzE Q9y QEe QVT Q7T Qrv QtM QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD QkH QCf Qd3m Qd3l Qd69 Qd3d Qd2d Q81 Qd9E Qd9F Qd9G Qd9H QSV QUF Q6e Qd0f Qd9C Qd3a Qd94 Qd9I QdBc QdBd QdC0 QdCB QdCC QdDZ Qfg QdDa Qwh.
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
Import Q7H Q2M QKZ Qc3e QkH QUK QzE Q6c Q97 QSV.
Import Qbs QER QaP Qdr QQ QN QaT Qau Qat Qab ProtectedGlobal QT Q7R Q6X QaN QD1 Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 Qh6 QdDZ Qd9F QdDa QUF QdOi QdOm QdOn QJ Qap QaA Qc6 QcL Qwz QDX QdOo QbY.
Import finite_map alist.
Import Qap QQ Qc6 QcL QDX QdVx.
Import QdpH Qkr QiX Qfc Qki.
Import Qdpi Qdpj Qdpk Qf5.
Import Qdpl QkB Qdsq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation creditb:=(Yh guestFn_create_ether).
Definition credit_rate:N:=1590000000000.
Definition YlxB:prog 64:=match creditb with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YlxC:=(strlit "destroy_storage",8000000000000)::Qdpl.miss_rows.
Definition YlxD:N:=Qdpl.miss_fee.
Definition rest_quote:=Eval vm_compute in QdpK.wd_cost YlxC YlxB.
Definition YlxE:N:=Eval vm_compute in match rest_quote with Some n=>n|None=>0 end.
Print Qdpl.miss_fee.
Print YlxE.
Print Ylab.
Lemma YlxF:QdpK.wd_cost YlxC YlxB=Some YlxE.
Proof. vm_compute;reflexivity. Qed.
Lemma YlxG:Ylab+YlxE+30<=credit_rate*56.
Proof. vm_compute;discriminate. Qed.
Lemma YlxH:YlxD+YlxE+30<=credit_rate*112.
Proof. vm_compute;discriminate. Qed.
Lemma YlxI:exists a1,creditb=DecCall(strlit "a")One(strlit "get_account")a1 YlxB/\(forall q,YF(DecCall(strlit "a")One(strlit "get_account")a1 q:prog 64)<=20) /\QEu.taken 60 YlxB=Some 56.
Proof. eexists;split;[vm_compute;reflexivity|split;[intro q;vm_compute;discriminate|vm_compute;reflexivity]]. Qed.
Section Credit.
Context(s:S).
Hypothesis M:mapped s.
Hypothesis Quick:YlaX creditb s.
Lemma YlxJ:List.Forall(Ya9 creditb s)YlxC.
Proof.
constructor;[|constructor;[|constructor;[|constructor;[|apply QdiG.decoder_given]]]].
- intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(Quick u At r t k).
- refine(Yeq creditb s "record_pre_state_read" _ _ _(YdP _ _ _ _ Qdpm.Ylas));vm_compute;reflexivity.
- refine(Yeq creditb s "decode_account_from_leaf" _ _ _(YdP _ _ _ _(@QdhX.account_price _)));vm_compute;reflexivity.
- refine(Yeq creditb s "htab_set" _ _ _(YdP _ _ _ _(QdVM.YVW _)));vm_compute;reflexivity.
Qed.
Lemma YlxK:Yb0 creditb s Y9P YlxD.
Proof.
pose proof YlxJ as G;unfold YlxC in G;inversion G as[|? ? _ G1];subst.
exact(QdpK.wd_cost_sound creditb s Qdpl.miss_rows Y9P YlxD G1 Qdpl.miss_checked).
Qed.
Lemma YlxL:Yb0 creditb s YlxB YlxE.
Proof. exact(QdpK.wd_cost_sound creditb s YlxC YlxB YlxE YlxJ YlxF). Qed.
End Credit.
Theorem YlxM(s z:S)v k:mapped s ->has_heap s ->YlaX creditb s ->evaluate(creditb,s)=(Some(panSem.Return v),z) ->source_work YF creditb s=Some k ->k+credit_rate*room z<=credit_rate*room s/\has_heap z.
Proof.
intros M H Quick E W.
destruct(YeC creditb s z _ ltac:(vm_compute;reflexivity)M H E eq_refl)as(_&Hz0);split;[|exact Hz0].
destruct YlxI as(a1&Shape&Sa&Tk).
pose proof(reached_root creditb s)as Root;rewrite Shape in E,W;rewrite Shape in Root at 2.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&Step&Work).
destruct(Work k W)as(jg&jr&Jg&Jr& ->).
pose proof(Yl8x s _ _ body ls rt Y9P M En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Rg:reached creditb s Y9P(set_locals ls(dec_clock s)))by exact(reached_child _ _ _ _ _ _ Root(bound_run _ _ _ _ _ s _ ls rt En)).
pose proof(YlxK s Quick _ _ _ _ Rg Me B ltac:(discriminate)Jg)as Miss.
pose proof(Ylak _ x w jg Me H B Jg)as Sp;change(room(set_locals ls(dec_clock s)))with(room s)in Sp.
destruct(YeC Y9P _ x _ ltac:(vm_compute;reflexivity)Me H B eq_refl)as(R2&Hx);change(room(set_locals ls(dec_clock s)))with(room s)in R2.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "a")w(set_locals(locals s)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R2,Sp.
pose proof(YlxL s Quick _ _ _ _(reached_child _ _ _ _ _ _ Root Step)Mx Q ltac:(discriminate)Jr)as Rest.
destruct(QEu.Yl55 60 YlxB 56 Tk en y _ Mx Hx Q eq_refl)as(Take&_).
pose proof(Sa YlxB)as Sb.
rewrite(Yl8v y z T).
pose proof YlxG as A1;pose proof YlxH as A2.
set(st:=YF _)in*;clearbody st.
clear -Rest Miss Sp Take R2 Sb A1 A2.
destruct Sp as[Hit|New].
- assert(X:credit_rate*(room y+56)<=credit_rate*room s)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in X;lia.
- assert(X:credit_rate*(room y+112)<=credit_rate*room s)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in X;lia.
Qed.
End Qedc.
Module Qedd.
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
Import QQ.
Import SourceSemantics.
Import lemmas.
Import Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QYr QSx QY3.
Import QZk.
Import QPI QYG QOS QZu QZj QfD QZJ QUI Qvt QqP QbX QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qma QQ Qc0 QJ QN QEx Qau Qiq Qat Qa7 QaT QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QZD QZc.
Import QU1 QdIa.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrc sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQm QdR5 QdR4 SiteTracker QqW QeN QbP0.
Import Qeda QkB QdSV Qdsq Qap QdXI QEu QcL Qc0.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Definition wd_rates:=[(strlit "create_ether",wd_credit_price)].
Definition wd_iter_rate:N:=wd_credit_price+796.
Definition wd_end_rate:N:=Ylx8+4.
Example wd_rates_ok:wd_cost wd_rates withdrawal_iteration=Some wd_iter_rate/\ wd_cost wd_rates Qc0.fresh_tx_call=Some 3706.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque wd_cost.
Theorem wd_parts {F} root(start:state 64 F):Yb0 root start credit_body wd_credit_price ->Yb0 root start withdrawal_iteration wd_iter_rate/\ Yb0 root start Qc0.fresh_tx_call 3706.
Proof.
intros Credit.
assert(G:List.Forall(Ya9 root start)wd_rates).
{ constructor.
- intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-;exact Credit.
- constructor. }
destruct wd_rates_ok as(A&C).
split;[exact(wd_cost_sound _ _ _ _ _ G A)|exact(wd_cost_sound _ _ _ _ _ G C)].
Qed.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+ ((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+ ((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+((YF(While withdrawal_guard withdrawal_iteration)+wd_iter_rate)+wd_end_rate)))))).
Lemma YlxN {F}:@takes F withdrawal_iteration 56.
Proof. exact(Yl55 40 withdrawal_iteration 56 ltac:(vm_compute;reflexivity)). Qed.
Import QdpI Qedc.
Import IRPreSettled.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition it_amt:prog 64:=match withdrawal_iteration with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition it_wei:prog 64:=match it_amt with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition it_do:prog 64:=match it_wei with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YlxO:prog 64:=match it_do with Seq _ q=>q|_=>panLang.Skip end.
Definition it_mul:prog 64:=Yh guestFn_u256_mul.
Lemma YlxP: (exists k sh e,withdrawal_iteration=Dec k sh e it_amt) /\(exists k sh e,it_amt=Dec k sh e it_wei) /\ (exists k sh a,it_wei=DecCall k sh(strlit "u256_mul")a it_do) /\(exists a,it_do=Seq(panLang.Call(Some(None,None))(strlit "create_ether")a)YlxO/\ YF(panLang.Call(Some(None,None))(strlit "create_ether")a:prog 64)<=500).
Proof.
split;[eexists _,_,_;vm_compute;reflexivity|split;[eexists _,_,_;vm_compute;reflexivity|split;[eexists _,_,_;vm_compute;reflexivity|]]].
eexists;split;[vm_compute;reflexivity|vm_compute;discriminate].
Qed.
Lemma YlxQ:YF withdrawal_iteration<=500/\YF it_amt<=500/\YF it_wei<=500.
Proof. repeat split;vm_compute;discriminate. Qed.
Definition YlxR:=Eval vm_compute in wd_cost wd_rates YlxO.
Definition YlxS:N:=Eval vm_compute in match YlxR with Some n=>n|None=>0 end.
Lemma YlxT:wd_cost wd_rates it_mul=Some 707/\wd_cost wd_rates YlxO=Some YlxS/\floor_ok it_mul=true/\floor_ok YlxO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition round_fee:N:=10000.
Local Opaque it_amt it_wei it_do YlxO it_mul withdrawal_iteration.
Section Round.
Context(root:prog 64)(start:S).
Hypothesis Credit:Yb0 root start credit_body wd_credit_price.
Hypothesis Cheap:forall st,reached root start credit_body st ->YlaX credit_body st.
Lemma YlxU:List.Forall(Ya9 root start)wd_rates.
Proof.
constructor;[|constructor].
intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-;exact Credit.
Qed.
Lemma YlxV p n:floor_ok p=true ->wd_cost wd_rates p=Some n ->settled root start credit_rate 0 p n.
Proof.
intros Fl Q;pose proof(Yl6h root start credit_rate 0 p n 0(Ys1 credit_rate _ _ _ _ Fl(wd_cost_sound _ _ _ _ _ YlxU Q)) (Yl4y p Fl))as X.
rewrite N.mul_0_r,N.sub_0_r in X;exact X.
Qed.
Lemma YlxW args:returned root start credit_rate 0(strlit "create_ether")args 0.
Proof.
intros s body ls rt z v j Re M H En B J.
pose proof(QDX.YxX s "create_ether" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
pose proof(YlxM(set_locals ls(dec_clock s))z v j M H(Cheap _ Re)B J)as X.
rewrite N.add_0_r,N.add_0_l;exact X.
Qed.
Lemma YlxX args n:floor_ok it_mul=true ->wd_cost wd_rates it_mul=Some n ->returned root start credit_rate 0(strlit "u256_mul")args n.
Proof.
intros Fl Q;apply Yl6o;intros ps body rt D.
assert(E:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "u256_mul"))=Some it_mul)by(vm_compute;reflexivity).
rewrite D in E;injection E as ->;exact(YlxV _ _ Fl Q).
Qed.
Lemma YlxY:settled root start credit_rate 0 withdrawal_iteration round_fee.
Proof.
destruct YlxP as((k1&h1&e1&S1) & (k2&h2&e2&S2) & (k3&h3&a3&S3) & (a4&S4&L4)).
destruct YlxQ as(L1&L2&L3);destruct YlxT as(Q1&Q2&F1&F2).
assert(P4:settled root start credit_rate 0 it_do(1+((YF(panLang.Call(Some(None,None))(strlit "create_ether")a4:prog 64)+0)+YlxS))).
{ rewrite S4;apply Yl6m;[|exact(YlxV _ _ F2 Q2)].
apply Yl6r;[apply YlxW|reflexivity|exact Logic.I]. }
assert(P3:settled root start credit_rate 0 it_wei(YF it_wei+(707+(1+((YF(panLang.Call(Some(None,None))(strlit "create_ether")a4:prog 64)+0)+YlxS))))).
{ rewrite S3;apply Yl6q;[exact(YlxX _ _ F1 Q1)|exact P4]. }
pose proof(Yl6l root start credit_rate 0 k2 h2 e2 it_wei _ P3)as P2;rewrite<-S2 in P2.
pose proof(Yl6l root start credit_rate 0 k1 h1 e1 it_amt _ P2)as P1;rewrite<-S1 in P1.
intros s t r k Re M H E Sr W;destruct(P1 s t r k Re M H E Sr W)as(X&Y);split;[|exact Y].
unfold round_fee;assert(Ln:YlxS<=500)by(vm_compute;discriminate);clear -Ln X L1 L2 L3 L4;lia.
Qed.
End Round.
  Import QT QQ QN QbY QaA.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QaO QhC QaR Qo8 Qc6 QcL QEu.
Theorem YlxZ {F} C root(start:state 64 F)g body price d: (forall s u r j,reached root start body s ->mapped s ->has_heap s ->evaluate(body,s)=(r,u) ->settles r=true ->source_work YF body s=Some j ->YF(While g body)+j+C*room u<=C*room s) ->YbF C root start body price ->Yb0 root start body price -> @takes F body d ->0<d ->YbF C root start(While g body) (YF(While g body)+price).
Proof.
intros Round Pay Flat Step Pos s Re M H.
remember(room s)as n eqn:I;revert s I Re M H.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I Re M H r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(YaD YF body(dec_clock s))as[j J].
pose proof(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))as Rb.
destruct(Pay(dec_clock s)Rb M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Step(dec_clock s)u _ M H B eq_refl)as[Adv Hu];change(room(dec_clock s))with(room s)in Adv;pose proof(Round(dec_clock s)u _ j Rb M H B eq_refl J)as Free;change(room(dec_clock s))with(room s)in Free;assert(smaller:room u<n)by lia;destruct(YaD YF(While g body)u)as[h Hw];destruct(IH _ smaller u eq_refl(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[lia|exact Y2].
Qed.
Lemma Ylxa:YF(While withdrawal_guard withdrawal_iteration)+round_fee<=(Qdpn.least_rate-credit_rate)*56.
Proof. vm_compute;discriminate. Qed.
Theorem Ylxb(s:S)C:Qdpn.least_rate<=C ->Yb0 wb s(Yh guestFn_create_ether)wd_credit_price -> (forall st,reached wb s(Yh guestFn_create_ether)st ->YlaX(Yh guestFn_create_ether)st) ->YbF C wb s(Yh guestFn_incorporate_tx_into_block)Ylx8 ->YbF C wb s wb withdrawal_cost.
Proof.
intros Big Credit Cheap Inc.
destruct(wd_parts wb s Credit)as(Iter&FreshWork).
assert(Loop:YbF C wb s(While withdrawal_guard withdrawal_iteration) (YF(While withdrawal_guard withdrawal_iteration)+wd_iter_rate)).
{ refine(YlxZ C _ _ _ _ wd_iter_rate 56 _(Ys1 C _ _ _ _ _ Iter)Iter YlxN _).
- intros x u r j Rx Mx Hx Ex Sx Jx.
destruct(YlxY wb s Credit Cheap x u r j Rx Mx Hx Ex Sx Jx)as(P&_).
destruct(YlxN x u r Mx Hx Ex Sx)as(T&_).
pose proof Ylxa as Fit.
assert(credit_rate<=Qdpn.least_rate)by(vm_compute;discriminate).
assert(T1:(C-credit_rate)*(room u+56)<=(C-credit_rate)*room x)by(apply N.mul_le_mono_l;exact T).
assert(T2:(Qdpn.least_rate-credit_rate)*56<=(C-credit_rate)*56)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_l in T1;rewrite N.add_0_r in P.
replace C with((C-credit_rate)+credit_rate)at 1 2 by lia;rewrite !N.mul_add_distr_r;lia.
- vm_compute;reflexivity.
- vm_compute;reflexivity. }
assert(Head:YbF C wb s Qc0.fresh_tx_call 3706)by(apply Ys1;[vm_compute;reflexivity|exact FreshWork]).
assert(Tail:YbF C wb s wtail wd_end_rate).
{ unfold wtail;refine(paid_seq C _ _ _ _(1+(Ylx8+0))2 _(Ylx9 _ _ C)).
refine(paid_call C _ _ _ _ _ Ylx8 0 _ _ _);[|reflexivity|intros;discriminate].
intros ps p sh Lookup;rewrite YkzH in Lookup;injection Lookup as<- <- <-;exact Inc. }
unfold withdrawal_cost;unfold Yh;cbn[guestFn_process_withdrawals panLang.body].
apply paid_seq;[exact Head|].
apply paid_dec,paid_dec,paid_dec,paid_seq;[exact Loop|exact Tail].
Qed.
Eval vm_compute in withdrawal_cost.
End Qedd.
Module Qede.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qaw QcH Qb6 Qgl Qe7 QbV QiW QfA QcN QcO Qgr Qu7 QxI QX9 Q6P.
Open Scope N_scope.
Import QcU QbV.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YEG Yte Yih.
Import QdQq QdQr QdQp QdIm QdIa QdQm Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQt Qab QQ.
Import Qdt0 QdR7 QdR9 QdFz QdFn QdEo QU1 Qcb QgN Qac SiteTracker QqP Qaq.
Import QdpI.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem Ylxc:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->forall st,reached wb sys(Yh guestFn_create_ether)st ->YlaX(Yh guestFn_create_ether)st).
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi YcE)(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k((D&Un) &Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yju 2 _ _ _ _ Root)as R.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(Ykzq input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Ye7 in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Ygb(set_clock k s0)M0 B(Ygc _(proj1 M0)Sites0))as(U0&P0).
destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkBC _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&At&Site&Enter&Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)YiG caller)by exact(reached_trans _ _ _ _ _ _ Rb(Yaa _ _ _ _ At)).
assert(Body:reached YiG caller wb sys).
{ rewrite Eq;unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yl sys=Yl caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(YdX 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yl caller=Yl(YdX 2 sys))by exact(eq_sym Frame).
intros st Path.
destruct(Ykzp sys st C Path)as(en&locals&ret&L&Ent& ->).
exact(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl(Yx4 _ _ _ _ _ _ _ _ _ Ms Back Prior) (YnZ _ _ _ Back Link)L locals ret Ent).
Qed.
End Facts.
End Qede.
Module Qedf.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw QcH Qb6 Qgl Qe7 QbV QiW QfA QcN QcO Qgr Qu7 QxI QX9 Q6P.
Open Scope N_scope.
Import QcU QbV.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YEG Yte Yih.
Import QdQq QdQr QdQp QdIm QdIa QdQm QaV Qbg Qat2 Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQt QCx QdL8 Qab QL7 Qck Qb5.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem withdrawal_merge_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->forall st,reached wb sys merge_program st ->Ybr st merge_program QedU.Ylwq).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yju 2 _ _ _ _ Root)as R.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
intros st At;pose proof(Yju 2 _ _ _ _ At)as Path.
destruct wd_merge_cut as(Closed&Base&Bad&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Path)as(p&inc&Mark&Seen&After).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as E;destruct wd_prep_cut as(_&_&_&Only);rewrite Only in E.
assert(p=withdrawal_merge)as ->by(destruct E as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(YkzT inc _(YJ _ _ C _ _ Seen)After)as(b&t&Build&Frame&Run&Same&Cl).
destruct(YeAA b t(YJ _ _(YJ _ _ C _ _ Seen)_ _ Build)Run)as(first&z&Visit&Entry&Loop&Tail&Keep&last&ret&T&F&Time).
assert(Tz:0+1+1<=clock z)by(pose proof(evaluate_clock _ _ _ _ T);unfold YdX in Cl;cbn[clock set_clock]in Cl;lia).
destruct(YkzO input ctxt s0(k+2) (0+1)_ _ _ _ _ D U1 P1 Seeds Txs R Seen Build Frame Visit Entry Loop Tz)as(Empty&bs&pl&rows&n&bo&arr&tx&log&builder&Group).
assert(Sf:Yl st=Yl z)by exact(eq_trans Same(Keep Empty)).
apply(QedU.Ylws(set_clock k s0)st bs pl rows n bo arr tx log builder M(reached_trans _ _ _ _ _ _ Root At)).
- change(Ya2(Yl st)bs pl rows n bo arr tx log builder);rewrite Sf;exact Group.
- change(Yqh(Yl st));rewrite Sf;exact Empty.
Qed.
End Facts.
End Qedf.
Module Qedg.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ QY Qaw QcH Qb6 Qgl Qe7 QiW QfA QcN QcO Qgr QyP QxI QX9 Q6P.
Open Scope N_scope.
Import QcU.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YEG Yte Yih.
Import QdQq QdQr QdQp QdIm QdIa QdQm.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQt Qab.
Import QdR6 QdR7 QdR9 QdFz QdFn QdEo QU1 SiteTracker.
Import Qedd QcL QfM.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Import Qdt1 QdSR Qedf QdSQ Qeda Qedd.
Theorem Ylxd C:Qdpn.least_rate<=C ->YAy C wb Qedd.withdrawal_cost.
Proof.
intro Big.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi YcE) (Yae _ _(Yae _ _(Yl1t YcE YeR)(Yl1u YcE YeR)) (Yae _ _(QedW.Ylwz YcE YeR)(Yae _ _(withdrawal_create_price YcE YeR)(Yae _ _(Qede.Ylxc YcE YeR)(withdrawal_merge_price YcE YeR))))))) .
intros input ctxt s0 k((D&Un) & (Counts&Accounts) &Known&Price&Cheap&Merge)sys Root Ms Heap.
unfold start_setup in D;pose proof(Yab _ _ _ D)as B.
unfold Ye7 in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Ygb(set_clock k s0)M0 B(Ygc _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
assert(Budget:YbF C wb sys(Yh guestFn_incorporate_tx_into_block)Ylx8).
{ refine(YlxA wb sys C Big(Accounts sys Root)Out(Merge sys Root)_(fun st At=>Known sys st Root At)).
intros x At;exact(YkME(set_clock k s0)x 0 M0 B U0 P0(reached_trans _ _ _ _ _ _ Root At)(N.le_0_l _)). }
exact(Ylxb sys C Big(Price sys Root) (Cheap sys Root)Budget sys(reached_root _ _)Ms Heap).
Qed.
End Facts.
End Qedg.
Module Qedh.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX Qsl QJ Qjf Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QG QdSa QdSi QdSj Qdvz.
  Import Qdw2 QcL QbX Qb2 Qgr QdzB QdPV.
Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition Ylxe:=strlit "process_withdrawals".
Definition item c a d w(p:prog 64):=match p with|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YF p+(a+0))else if bool_decide(f=request_name)then Some(YF p+(d+0))else if bool_decide(f=Ylxe)then Some(YF p+(w+0))else ordinary c p|_=>ordinary c p end.
Section Tail.
Variable last_price w:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=match fuel,p with|O,_=>Some last_price|Datatypes.S j,Seq(While _ _)q=>YiW 1(Yog(Some b)(pool c a b d j q)) |Datatypes.S j,Seq l q=>YiW 1(Yog(item c a d w l)(pool c a b d j q)) |Datatypes.S j,Dec _ _ _ q=>YiW(YF p)(pool c a b d j q) |_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Yb0 QG.entry_call start YvU bloom_call_price.
Hypothesis Calls:YanW QG.entry_call start c.
Hypothesis Sys:YbF C QG.entry_call start YvC a.
Hypothesis Req:YbF C QG.entry_call start request_program d.
Hypothesis Wd:YbF C QG.entry_call start(Yh guestFn_process_withdrawals)w.
Hypothesis Tx:YbF C QG.entry_call start Yen b.
Definition enough p v:=forall n,v=Some n ->YbF C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply Ys1;[exact Fl|exact(YlqS start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d w p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R.
2:{ destruct(bool_decide(m=Ylxe))eqn:WdEq;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in WdEq;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi Ylxe=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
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
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YvC,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->Qebi.finish_paid C QG.entry_call start p n.
Hypothesis Done:Qebi.finish_paid C QG.entry_call start QdsX.YGp last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(YiW 1(Yog x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(Qebi.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(Qebi.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq Yen q)(pool c a b d(Datatypes.S j) (Seq Yen q)).
Proof. intro Q;refine(seq_ok Yen q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma end_done:terminal QdsX.YGp(pool c a b d O QdsX.YGp).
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
End Qedh.
Module Qedi.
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
Import Qau Qa7 QaP QaN QJ Qab Qad Qw9 QiG QzE.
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
Import Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qaw QuX Qm9 QI2 QXZ QOy QMq Qb2 Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS.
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
Import QG QN QaN Qb2 QcU QJ Qab QzE Q9y QEe QVT Q7T Qrv Qaw QcvD QcvE QAv QIC QUE Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD QCf Qd3m Qd3l Qd69 Qd3d Qd2d Q81 Qd9E Qd9F Qd9G Qd9H Q6e Qd0f Qd9C Qd3a Qd94 Qd9I QdBc QdBd QdC0 QdCB QdCC QdDZ Qfg QdDa Qwh.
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
Import QzE.
Import Qbs QaP Qdr QG QN QJ QaT Qau Qat Qab Qad ProtectedGlobal Qaw QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qb2 Qlf QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 Qgj QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 QcN QcO Qdq Qfe QdDZ Qd9F QcH Qb6 QdDa QdPT QdOn QdOo QdOm QdOr QcL QfM QdPH Qgr QdPO QbX QdPU QdSY QdW1 QdWl Qwz QdWt Qc6 QdWv QdqI QdW7 QOK QtJ Qeaw QebG QebI QebJ QebT Qdnc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QmH Qebe QdzB QdzC QdzD Qdw2 Qdzr QdSj Qdvz Qb2 QdPV Qc6 Qgr QcO Qdq Qfe Qsl Qebf QcL.
Import Classical_Prop.
Import QtU.
Lemma Ylxf:QdT0.covered_exit_facts_late 17.
Proof.
refine(Ybn _ _ _(Qdzr.covered_exit_facts_hold YcE YeR)).
intros input ctxt s0 k E T b last At Visit Time.
destruct(E T b last At Visit Time)as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&A&B&C&D&G&F&H&I&J&Small&R).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,data,m,cap.
exact(conj A(conj B(conj C(conj D(conj G(conj F(conj H(conj I(conj J R))))))))).
Qed.
Definition fixed:N:=QecG.YlvJ.
Definition last p:=Qec9.allowance fixed(Y2Q p).
Import QecM.
Definition Ylxg:=match YaO with Seq(panLang.Call _ _ args)_=>args|_=>[]end.
Definition remainder:=match YaO with Seq _ q=>q|_=>panLang.Skip end.
Lemma Ylxh:YaO=Seq(panLang.Call(Some(None,None)) (strlit "process_unchecked_system_transaction")Ylxg)remainder.
Proof. reflexivity. Qed.
Import QecV QedN.
Definition Ylxi(p:prices)cap n:=covered_starts(fun _ _ s0 k=> (cap=234880305 \/limited(set_clock k s0)cap) ->YanW QG.entry_call(set_clock k s0)(Y2Q p) ->Yb0 QG.entry_call(set_clock k s0)Yi5 n).
Theorem Ylxj(Ready:Qdsn.YlhD) (p:prices)cap rate a b d k spent total: (forall cost,region_quote Qec8.YlvI silent(Qebw.known_env cost)QdsX.YGp=Some(open_value cost(fixed,Qec9.final_sites))) ->2000000000000<=rate ->YAy rate YvC a ->YAy rate Yen b ->YAy rate request_program d ->Qedh.pool(last p)Qedd.withdrawal_cost(Y2Q p)a b d 15%nat YaO=Some k ->k+rate*cap<=spent ->1000<=spent ->region_quote(from_beacon spent)silent block_known Yi5=Some total ->Ylxi p cap total.
Proof.
intros Final Big S T Req Price SmallCap Gap Head.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi(Yae _ _ YcE(Qedg.Ylxd YcE YeR rate ltac:(unfold Qdpn.least_rate;lia)))) (Yae _ _(QeaC.covered_bloom_call_late 17 ltac:(lia) (Qdzt.covered_exit_facts_hold YcE YeR)) (Yae _ _(Yae _ _(QecE.YlvW 17 ltac:(lia)Ylxf)S) (Yae _ _ T(Yae _ _ Req(Yae _ _ Qebp.Ylue(Yae _ _ QdrK.sharp_set(Yae _ _ QdrK.sharp_root(Qdsn.state_root_low Ready)))))))))).
intros input ctxt s0 r((D&Facts&Wd) &CheapBloom& (Hash&System) &Rows&Request&TailPrices&SetCost&RootCost&Z)Limit Calls.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
assert(Bloom:Yb0 QG.entry_call(set_clock r s0)YvU bloom_call_price).
{ intros a0 z v j At Map E Nt W;refine(N.le_trans _ _ _(CheapBloom a0 z v j At Map E Nt W)_);vm_compute;discriminate. }
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock r s0)M B(Ygc _(proj1 M)Sites))as(U&P).
refine(priced_head _ _ _ _ Head).
intros u z v j At Mu E Nt W.
destruct(YluV(set_clock r s0)u M B U P At)as(H&Cap).
rename Rows into Loop.
pose proof(Qec9.YlvN fixed Final(set_clock r s0) (Y2Q p)M Hash CheapBloom Calls SetCost RootCost(fun s=>QecL.Ylve input ctxt s0 r s D Sites)TailPrices Z rate ltac:(lia))as Done.
destruct(classic(exists sys,reached QG.entry_call(set_clock r s0)YvC sys))as[(sys&Reach)|Absent].
2:{ rewrite Ylxh in At,E,W.
pose proof(QecQ.Ylvg _ _ _ _ _ _ _ _ QdJ8.YkPa Absent u z v j At Mu E Nt W)as X.
refine(N.le_trans _ _ _ X(N.le_trans _ _ _ _ Gap));vm_compute;discriminate. }
assert(Reduced:room u<=cap).
{ destruct Limit as[->|Limit];[|exact(Limit u At)].
destruct(QecM.journal_floor input ctxt s0 r sys 0 D Reach(N.le_0_l _)U P u At)as((hp&Ph&Low&High)&Size).
rewrite(Yv7 u hp Ph High);change(w2n Yy)with 2952790016;lia. }
pose proof(Qedh.pool_ok(last p)Qedd.withdrawal_cost(set_clock r s0) (Y2Q p)rate a b d M Bloom Calls System Request Wd Loop Done k Price)as Run.
pose proof(Run u At Mu H z v j E Nt W)as X.
exact(N.le_trans _ _ _(N.le_trans _ _ _ X(proj1(N.add_le_mono_l _ _ k) (N.mul_le_mono_l _ _ rate Reduced)))SmallCap).
Qed.
Lemma Ylxk p cap n:Ylxi p cap n ->YlwV p cap n.
Proof. intro H;refine(Ybn _ _ _ H);intros i c s k J L;exact(J(or_intror L)). Qed.
Lemma Ylxl p n:Ylxi p 234880305 n ->YlqU p n.
Proof. intro H;refine(Ybn _ _ _ H);intros i c s k J;exact(J(or_introl eq_refl)). Qed.
End Qedi.
Module Qedj.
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
Import QN QT.
Open Scope N_scope.
Import QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6.
Import Qa0a Qap QaA QbY Qe3 QaR Qbu QdW QhL QdZV QdZq QdZs Qdtp Qdtq QdrQ Qdvj.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Import Qc6 QcL QdW4 Qdqq Qdtr Qdvm Qdvo.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QsF QBL QB1 QDW QEM QdJC QdJB QoU QdIn QdZV QdZq QdZs Qdqq Qdtp QdJo QdW3 Qdtr QdW.
  Section Credit.
Context {F:Type}.
Local Abbreviation paid C:=(YRE C 0).
  Lemma bind_credit C dear key sh f args q b(s:state 64 F): (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->@Yb9 F YF body dear) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall vs body ls rt v z j,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YF body(set_locals ls(dec_clock s))=Some j ->mapped z ->has_heap z ->exists rest,paid C(set_var key v(set_locals(locals s)z))q rest/\j+rest+C*room z<=b+C*room s) ->dear<=b ->mapped s ->has_heap s ->paid C s(DecCall key sh f args q) (YF(DecCall key sh f args q)+b).
Proof.
intros P Ok Q Cap M H r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YeC _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:@Yb9 F YF body dear).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body(set_locals ls(dec_clock s))_ _ _ M Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z j ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact Bd|reflexivity])J Mz Y)as(rest&Qr&Cr);destruct(Qr o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
  Definition Ylxm:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall a n w' k,w2n n<=Yhb ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Definition Ylxn(count:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\w2n count<=Yhb.
Theorem Ylxo:@spec_ok F(strlit "rlp_list_to_slices")Ylxm.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)(QdrQ.YleD)eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;try solve[apply Hx].
all:match goal with Sz:w2n ?n<=Ykt _ _ _|-goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yhb)by(eapply N.le_trans;[exact Sz|apply YkNT;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(Ye0(Ylxn n))end.
{ eexists _,_,_,_,_;split;[reflexivity|exact Bn]. }
intros l u c(o&i&arr&q&le& -> &Ln);reduce;look;tests;try solve[apply Hx].
all:try solve[apply Hr;assumption].
all:eexists _,_,_,_,_;split;[reflexivity|exact Ln].
Qed.
  Lemma Ylxp(c z:state 64 F)vs v:mapped c ->has_heap c ->locals c=FEMPTY|++list.ZIP([strlit "p";strlit "len"],vs) ->List.map(shape_of(a:=64))vs=[One;One] ->evaluate(Yh guestFn_rlp_list_to_slices,c)=(Some(panSem.Return v),z) ->exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\w2n n<=Yhb/\room z+16*w2n n<=room c.
Proof.
intros M H L Sh E;destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh.
pose proof(YEC _ c)as W;lazymatch type of W with YNT _ ?w=>set(w0:=w)in W end.
destruct(YaD YF(Yh guestFn_rlp_list_to_slices)c)as[k K].
destruct(Ylxo _ _ _ QdrQ.YleD c _[ValWord p;ValWord len] (fun _=>True)(fun v _ _=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\w2n n<=Yhb)M W L eq_refl(conj(fun _=>Logic.I)(fun a n w' k Hn=>ex_intro _ a(ex_intro _ n(conj eq_refl Hn))))_ _ _ E ltac:(discriminate)K)as(w1&W1&a&n& -> &Few).
destruct(Yl9a F _ _ _ QdrQ.YleD c _[ValWord p;ValWord len] (fun _=>True) (fun v w' _=>forall a n:word 64,v=panSem.RStruct[ValWord a;ValWord n] ->space w'+w2n(n*n2w 16)%w<=space w0)M W L eq_refl(conj(fun _=>Logic.I)(conj(proj1(YkYt c _ W)H)(fun v w' k _ _ Q=>Q)))_ _ _ E ltac:(discriminate)K)as(w2&W2&Q).
exists a,n;split;[reflexivity|split;[exact Few|]].
pose proof(Q a n eq_refl)as Q1;rewrite<-(YkYs z _ W2),<-(YkYs c _ W)in Q1.
assert(Size:w2n(n*n2w 16)%w=16*w2n n).
{ change(w2n n<=31104957928)in Few;unfold word_mul;change(w2n(n2w 16:word 64))with 16;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
rewrite Size in Q1;exact Q1.
Qed.
End Credit.
Check @Ylxp.
End Qedj.
Module Qedk.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi2 QYB QdB ProtectedGlobal.
Import Q7U QWH Qa6.
Import Qa0a QcFu Qap QaA QbY Qe3 QaR Qbu QdW QdZV QdZq QdZs Qdtp Qdtq QdrQ Qdvj.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Import Qc6 QcL QdW4 Qdqq Qdtr Qdvm Qdvn Qdvo.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QsF QBL QB1 QDW QEM QdJC QdJB QoU QdIn QdZV QdZq QdZs Qdqq Qdtp QdJo QdW3 Qdtr QdW Qedj.
  Definition entry_rate:N:=Eval vm_compute in(YF(While Yb96 YGX)+record_step)/72+1.
Section Records.
Context {F:Type}.
Local Abbreviation paid:=(YRE entry_rate 0).
Local Abbreviation loop:=(While Yb96 YGX).
Definition loop_steps:N:=YF loop.
Lemma Ylxq:loop_steps+record_step<=entry_rate*72.
Proof. vm_compute;discriminate. Qed.
Lemma below_count(s:state 64 F)i arr cnt v:Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s Yb96=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Proof.
intros I Lst G Nz;unfold Yb96,YDT in G;cbn[eval]in G;rewrite I,Lst in G;cbn[ValWord asm.word_cmp]in G.
change(Some(ValWord(if word_lo i cnt then n2w 1 else n2w 0))=Some(ValWord v))in G;rewrite word_lo_w2n in G.
destruct(N.ltb_spec(w2n i)(w2n cnt));[assumption|injection G as<-;contradiction].
Qed.
Local Opaque entry_rate record_step.
Section Body.
Variable guard:exp 64.
Variable body:prog 64.
Hypothesis Below:forall(s:state 64 F)i arr cnt v,Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Hypothesis Work:@Yb9 F YF body record_step.
Hypothesis Shrinks:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(body,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+32<=room s.
Hypothesis Fl:floor_ok body=true.
Hypothesis Ex:ordinary_or_raise body=true.
Hypothesis St:nested_stride(strlit "i")body=Some 1.
Hypothesis Fr:QaO.framed(strlit "lst")body=true.
Hypothesis Fits:YF(While guard body)+record_step<=entry_rate*72.
Theorem Ylxr arr cnt m:forall(s:state 64 F)i,mapped s ->has_heap s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n cnt<=w2n i+m ->paid s(While guard body) (2*YF(While guard body)+record_step+entry_rate*(40*m)).
Proof.
induction m as[|m IH]using N.peano_ind;intros s i M H I L Left r t k E good W;unfold spare.
all:assert(Zero:forall r0:option(panSem.result 64),spare 0 r0=0)by(intros[[]|];reflexivity).
all:change(match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>0|_=>0 end)with(spare 0 r);rewrite Zero.
all:rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
all:pose proof(evaluate_eqn(While guard body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
all:destruct(eval s guard)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
all:destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
all:assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
all:pose proof(Below s i arr cnt v I L G Nz)as Lt.
{ lia. }
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(YaD YF body(dec_clock s))as[j J].
pose proof(Work(dec_clock s)_ _ _ M B nt J)as Pay.
pose proof(YeC body(dec_clock s)u res Fl M H B)as Low;change(room(dec_clock s))with(room s)in Low.
rewrite<-YaW,J in W.
pose proof(YuF body Ex _ _ _ B)as Exit.
destruct res as[res|].
- destruct res;cbn[QfC.YaBc]in Exit;try contradiction;cbn[YkU]in W;injection W as<-;injection E0 as -> ->;(split;[cbn[owed resumes];try(destruct(Low eq_refl)as(Low1&_);apply(N.mul_le_mono_l _ _ entry_rate)in Low1);lia|first[discriminate|intros _;exact(proj2(Low eq_refl))]]).
- cbn[YkU]in W;destruct(YaD YF(While guard body)u)as[h Hw].
pose proof(Shrinks(dec_clock s)None u M H B(or_introl eq_refl))as Smaller;change(room(dec_clock s))with(room s)in Smaller.
assert(Iu:Ya u(strlit "i")(i+n2w 1)%w).
{ pose proof(YhZ(strlit "i")body 1 St(dec_clock s)i I)as Next;rewrite B in Next;exact Next. }
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt])).
{ rewrite(QaO.Ybf _ body Fr _ _ _ B Logic.I);exact L. }
assert(Ei:w2n(i+n2w 1)%w=w2n i+1)by(apply YXE;pose proof(Ykd cnt);lia).
destruct(IH u _(YI _ _ _ _ B M)(proj2(Low eq_refl))Iu Lu ltac:(rewrite Ei;lia)_ _ _(eq_sym E0)good Hw)as(X&Y).
rewrite Zero in X;rewrite Hw in W;injection W as<-;split;[|exact Y].
assert(entry_rate*(room u+32)<=entry_rate*room s)by(apply N.mul_le_mono_l;exact Smaller).
replace(40*N.succ m)with(40*m+40)by lia;rewrite N.mul_add_distr_l in*;lia.
Qed.
End Body.
Theorem Ylxs arr cnt m:forall(s:state 64 F)i,mapped s ->has_heap s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n cnt<=w2n i+m ->paid s loop(2*loop_steps+record_step+entry_rate*(40*m)).
Proof.
refine(Ylxr Yb96 YGX below_count(record_work F) (Yl9i F)_ _ _ _ Ylxq arr cnt m).
all:vm_compute;reflexivity.
Qed.
Lemma Ylxt(s:state 64 F):mapped s ->has_heap s ->paid s YTM(YF YTM).
Proof.
intros M H;apply Ylke;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
unfold YTM in*;rewrite YaW in W0;cbn[work_layer]in W0;injection W0 as<-;lia.
Qed.
Definition loop_flat:N:=20+(1+((2*loop_steps+record_step)+YF YTM)).
Definition Ylxu:N:=20+(84+loop_flat).
Definition list_flat:N:=100+(slices_cost+Ylxu).
Local Opaque slices_cost.
Theorem Ylxv(s:state 64 F):mapped s ->has_heap s ->paid s(Yh guestFn_decode_access_list)list_flat.
Proof.
intros M H;change(Yh guestFn_decode_access_list)with(Ylkm YGX 24);unfold Ylkm,Ylkl.
refine(Y3O _ _ _ _ _ _(bind_credit entry_rate slices_cost(strlit "lst")_ _ _ _(slices_cost+Ylxu)s _ _ _(N.le_add_r _ _)M H)_); [| | |unfold list_flat;assert(YF(Ylkm YGX 24)<=100)as Q by(vm_compute;discriminate);unfold Ylkm,Ylkl in Q;lia].
- intros ps b rt D;rewrite slices_lookup in D;injection D as<- <- <-;exact(slices_price F).
- vm_compute;reflexivity.
- intros vs b ls rt sl mid j A L Call J Mm Hm;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call,J end.
pose proof(slices_price F c0 _ _ _ M Call ltac:(discriminate)J)as Pj.
assert(Sh:List.map(shape_of(a:=64))vs=[One;One]).
{ cbn[extra.OPT_MMAP]in A;destruct(eval s _)as[v1|]in A;[|discriminate A];destruct(eval s _)as[v2|]in A;[|discriminate A];injection A as<-;apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape;inversion Shape as[|? ? ? ? S1 R1];inversion R1 as[|? ? ? ? S2 R2];cbn in S1,S2;cbn[List.map];rewrite<-S1,<-S2;reflexivity. }
destruct(Ylxp c0 mid vs sl M H eq_refl Sh Call)as(a&n& -> &Few&Sm);change(room c0)with(room s)in Sm.
exists(Ylxu+entry_rate*(16*w2n n));split;[|assert(entry_rate*(room mid+16*w2n n)<=entry_rate*room s)by(apply N.mul_le_mono_l;exact Sm);rewrite N.mul_add_distr_l in*;lia].
lazymatch goal with|-YRE _ _ ?st _ _=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(proj1 Mm).
assert(Cnt:eval bound YDT=Some(ValWord n))by(unfold bound,YDT;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n*n2w 24)%w=24*w2n n).
{ change(w2n n<=31104957928)in Few;unfold word_mul;change(w2n(n2w 24:word 64))with 24;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
refine(Y3O _ _ _ _ _ _(bind_credit entry_rate 84(strlit "recs")_ _ _ _(84+loop_flat+entry_rate*(16*w2n n))bound _ _ _ ltac:(lia)Mm Hm)_); [| | |unfold Ylxu;assert(YF(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YDT;panLang.Const(n2w 24)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq loop YTM)))<=20)by(vm_compute;discriminate);lia].
+exact Ylkq.
+vm_compute;reflexivity.
+intros vs2 b ls2 rt rv z j2 A2 L2 Alloc J2 Mz Hz;cbn[extra.OPT_MMAP eval]in A2;rewrite Cnt in A2;injection A2 as<-.
rewrite C in L2;unfold lookup_code in L2;rewrite YkYx in L2;destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(c1:=st)in Alloc,J2 end.
pose proof(Ylkq _ _ _ YkYx c1 _ _ _ Mm Alloc ltac:(discriminate)J2)as Pj2.
assert(N1:Ya c1(strlit "n")(n*n2w 24)%w)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(alloc_takes c1 z _ rv Mm Hm N1 Alloc)as(Tk&_);change(room c1)with(room mid)in Tk;rewrite Size in Tk.
exists(loop_flat+entry_rate*(40*w2n n));split;[|assert(entry_rate*(room z+24*w2n n)<=entry_rate*room mid)by(apply N.mul_le_mono_l;exact Tk);change(room bound)with(room mid);replace(40*w2n n)with(24*w2n n+16*w2n n)by lia;rewrite !N.mul_add_distr_l in*;lia].
lazymatch goal with|-YRE _ _ ?st _ _=>set(st1:=st)in*end.
refine(Y3O _ _ _ _ _ _(Ylkh entry_rate 0 _ _ _ _(1+((2*loop_steps+record_step+entry_rate*(40*w2n n))+YF YTM))st1 _ Mz Hz)_); [|unfold loop_flat;assert(YF(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq loop YTM))<=20)by(vm_compute;discriminate);lia].
intros v V;cbn[eval]in V;injection V as<-.
lazymatch goal with|-YRE _ _ ?st _ _=>set(entry:=st)in*end.
refine(seq_here entry_rate 0 loop YTM _ _ entry _ _ Mz Hz).
*refine(Ylxs a n(w2n n)entry(n2w 0)Mz Hz _ _ ltac:(lia)).
-- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- unfold entry,st1,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
*intros u _ Mu Hu;exact(Ylxt u Mu Hu).
Qed.
Theorem records_ready root(start:state 64 F):YbF entry_rate root start(Yh guestFn_decode_access_list)list_flat.
Proof.
intros s _ M H r t k E Nt W;destruct(Ylxv s M H r t k E Nt W)as(X&Y);split;[|exact Y].
destruct r as[[]|];cbn[spare]in X;lia.
Qed.
End Records.
Definition Ylxw:=Eval vm_compute in list_flat.
Print entry_rate. Print Ylxw.
End Qedk.
Module Qedl.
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
Import QaR Qe3 QaA QbY Qap QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB QoU QdIn QdZV QdZq QdZs Qdqq Qdtp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qbe QbQ Qdtq QJ QmH QfV Qxz QoO Qc6 QcL Qwz QdJo Qdtr QdW4 QdIq QdJj Qa4y QdW5 Qdts QdQj QdQk QfM QdJn.
  Local Open Scope hol_string_scope.
Import QdZs Qdqq Qdtp Qdtq Qdtr Qdts.
Definition decode_rate:N:=Eval vm_compute in Qedk.entry_rate.
Definition Ylxx:=YkYF|+ (strlit "tx_scalar_u256",field_cost) |+ (strlit "tx_scalar_word",field_cost) |+ (strlit "rlp_item",item_cost) |+ (strlit "rlp_list_to_slices",slices_cost) |+ (strlit "decode_blob_hashes",hashes_price).
Definition reader_names:=List.map strlit["rlp_decode_fully";"tx_fixed_bytes";"tx_list_item";"tx_bytes_item";"tx_to_item";"tx_scalar_item"].
Definition list_prices:=YaN(List.fold_left YkNf reader_names Ylxx).
Definition loop_marks(n:N) (p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Definition grants_flat:N:=Eval vm_compute in 2*YF(While grants_test grants_round)+grant_step.
Definition loop_quote C l n p:=Qwz.paid_quote C(YmK list_prices 0)list_prices(Ybu l) (loop_marks n)400%nat p.
Definition known(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition records_paid:N:=Eval vm_compute in Qedk.Ylxw.
Definition grants_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)).
Definition rlp_rates:=[(strlit "decode_access_list",records_paid);(strlit "decode_authorizations",grants_paid)].
Definition rlp_paid:N:=Eval vm_compute in known(loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)).
Definition wrapper_quote l:=rate_quote(YmK list_prices 0)list_prices(Ybu l)400%nat(Yh guestFn_decode_transaction).
Definition transaction_paid:N:=Eval vm_compute in known(wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]).
Definition scan_known:N:=Eval vm_compute in scan_price.
Definition versioned_test:=fst Yam1.
Definition versioned_round:=snd Yam1.
Definition round_paid:N:=Eval vm_compute in known(loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round).
Definition round_rate:N:=Eval vm_compute in(YF(While versioned_test versioned_round)+round_paid)/400+1.
Definition rounds_flat:N:=Eval vm_compute in 2*YF(While versioned_test versioned_round)+round_paid.
Definition hashes_rate:N:=Eval vm_compute in decode_rate+round_rate.
Definition hashes_flat:N:=Eval vm_compute in known(loop_quote hashes_rate[]rounds_flat YAk).
Local Opaque list_prices.
Lemma list_prices_sound F:@Ydp F list_prices.
Proof.
Local Transparent list_prices.
unfold list_prices;apply YkNi;unfold Ylxx.
refine(YlN _ _ _ _ _ _ _ hashes_decl(hashes_work F)).
refine(YlN _ _ _ _ _ _ _ slices_decl(slices_price F)).
refine(YlN _ _ _ _ _ _ _ item_decl(item_price F)).
refine(YlN _ _ _ _ _ _ _ scalar_word_decl(word_work F)).
exact(YlN _ _ _ _ _ _(YkYG F)scalar_wide_decl(wide_work F)).
Qed.
Local Opaque list_prices.
Strategy expand[loop_quote wrapper_quote].
Example round_floors:floor_ok records_round=true/\floor_ok grants_round=true/\floor_ok versioned_round=true/\floor_ok Yl9r=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Ykf0:True/\YF(While grants_test grants_round)+grant_step<=decode_rate*96/\ YF(While versioned_test versioned_round)+round_paid<=round_rate*400.
Proof. repeat split;vm_compute;discriminate. Qed.
Example quotes_checked:True/\ loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)=Some grants_paid/\ loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)=Some rlp_paid/\ wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]=Some transaction_paid/\ loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round=Some round_paid/\ loop_quote hashes_rate[]rounds_flat YAk=Some hashes_flat.
Proof. Local Transparent list_prices. vm_compute;repeat split;reflexivity. Qed.
Local Opaque list_prices.
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma list_env:Yik root start list_prices.
Proof. intros f ps body sh n D Q;exact(YdP _ _ _ _(list_prices_sound F _ _ _ _ _ D Q)). Qed.
Lemma loop_quote_ok C l n p k q:Ycu C root start(Ybu l) ->marked_regions(loop_marks n)p=[(q,n)] \/marked_regions(loop_marks n)p=[] ->YbF C root start q n ->loop_quote C l n p=Some k ->YbF C root start p k.
Proof.
intros Rt Rg Q E;refine(Qwz.paid_quote_ok C _ _ _ _ root start(fun p n H=>YUn _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;destruct Rg as[Rg|Rg];rewrite Rg in In;[destruct In as[Eq|[]];injection Eq as<- <-;exact Q|destruct In].
Qed.
Lemma paid_unmarked C l n p k:Ycu C root start(Ybu l) ->marked_regions(loop_marks n)p=[] ->loop_quote C l n p=Some k ->YbF C root start p k.
Proof.
intros Rt Rg E;refine(Qwz.paid_quote_ok C _ _ _ _ root start(fun p n H=>YUn _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;rewrite Rg in In;destruct In.
Qed.
Lemma grants_loop_paid:YbF decode_rate root start(While grants_test grants_round)grants_flat.
Proof.
refine(YkYq 0 decode_rate 96 root start grants_test grants_round grant_step(proj1(proj2 round_floors))ltac:(lia) (Ys1 0 root start grants_round grant_step(proj1(proj2 round_floors)) (YdP _ _ _ _(grant_work F))) (proj1(proj2 Ykf0))_).
intros s v r u _ M H _ _ E R;exact(Yl9j F(dec_clock s)r u M H E R).
Qed.
Lemma records_ok:YbF decode_rate root start(Yh guestFn_decode_access_list)records_paid.
Proof.
assert(Er:decode_rate=Qedk.entry_rate)by(vm_compute;reflexivity).
assert(Ef:records_paid=Qedk.list_flat)by(vm_compute;reflexivity).
rewrite Er,Ef;exact(Qedk.records_ready root start).
Qed.
Lemma grants_ok:YbF decode_rate root start(Yh guestFn_decode_authorizations)grants_paid.
Proof. exact(loop_quote_ok decode_rate[]grants_flat(Yh guestFn_decode_authorizations)grants_paid(While grants_test grants_round) (no_rate _ _ _) (or_introl eq_refl)grants_loop_paid(proj1(proj2 quotes_checked))). Qed.
Lemma rlp_ok:YbF decode_rate root start(Yh guestFn_decode_transaction_rlp)rlp_paid.
Proof.
assert(Rt:Ycu decode_rate root start(Ybu rlp_rates))by exact(YkYo _ _ _ _ _ _ _ _ _ access_decl(YkYo _ _ _ _ _ _ _ _ _ authorizations_decl(no_rate _ _ _)grants_ok)records_ok).
refine(paid_unmarked decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)rlp_paid Rt eq_refl(proj1(proj2(proj2 quotes_checked)))).
Qed.
Lemma transaction_rlp_decl:Yj1(strlit "decode_transaction_rlp") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_transaction_rlp)One.
Proof. Local Transparent Yi guestAst. look_up. Qed.
Local Opaque Yi guestAst.
Lemma transaction_ok:YbF decode_rate root start(Yh guestFn_decode_transaction)transaction_paid.
Proof.
refine(YkUr decode_rate _ _ _ root start(fun p n H=>YUn _ _ _ 0 list_env p n H)list_env(YkYo _ _ _ _ _ _ _ _ _ transaction_rlp_decl(no_rate _ _ _)rlp_ok)400%nat _ _(proj1(proj2(proj2(proj2 quotes_checked))))).
Qed.
Lemma round_ok:YbF decode_rate root start versioned_round round_paid.
Proof.
refine(loop_quote_ok decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round round_paid Yl9r(YkYo _ _ _ _ _ _ _ _ _ transaction_decl(no_rate _ _ _)transaction_ok) (or_introl eq_refl) (Ys1 _ root start Yl9r scan_known(proj2(proj2(proj2 round_floors))) (YdP _ _ _ _ _)) (proj1(proj2(proj2(proj2(proj2 quotes_checked)))))).
pose proof(Yl9z F)as H;change scan_price with scan_known in H;exact H.
Qed.
Lemma grows_room(s u:state 64 F):has_heap s ->has_heap u ->YTK(globals u)+400<=YTK(globals s) ->room u+400<=room s.
Proof.
intros(a&h&H&_&U)(b&g&G&_&V);unfold YTK;rewrite H,G;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)U),(proj2(N.leb_le _ _)V),(Yv7 s h H U),(Yv7 u g G V);lia.
Qed.
Lemma rounds_ok:YbF hashes_rate root start(While versioned_test versioned_round)rounds_flat.
Proof.
refine(YkYq decode_rate round_rate 400 root start versioned_test versioned_round round_paid(proj1(proj2(proj2 round_floors)))ltac:(lia)round_ok(proj2(proj2 Ykf0))_).
intros s v r u _ M H _ _ E R.
destruct(YeC versioned_round(dec_clock s)u r(proj1(proj2(proj2 round_floors)))M H E ltac:(destruct R as[->| ->];reflexivity))as(_&Hu).
exact(grows_room s u H Hu(Ykz0(dec_clock s)u r R(proj1 M)E)).
Qed.
Theorem hashes_ok:YbF hashes_rate root start YAk hashes_flat.
Proof. exact(loop_quote_ok hashes_rate[]rounds_flat YAk hashes_flat(While versioned_test versioned_round) (no_rate _ _ _) (or_introl eq_refl)rounds_ok(proj2(proj2(proj2(proj2(proj2 quotes_checked)))))). Qed.
End Paid.
Print hashes_rate. Print hashes_flat.
Print decode_rate. Print transaction_paid. Check @transaction_ok.
End Qedl.
Module Qedm.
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
Import Qtm Qmi QzZ QMq QSE Que.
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
Import QG QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qfg.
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
Import Qbs QaP Qdr QG QJ QaT Qau Qat Qab ProtectedGlobal QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY Qro QaR.
Import QaX Q5u QVQ Qb13 QdOn QdOo QdOm QdOr QcL QdPH Qgr QbX QdPU Qeaw Qeaz.
Import ListNotations. Open Scope N_scope.
Import QebG.
Lemma Ylxy C(start:state 64 HostMemory.HostMemory):YksE QG.entry_call start QebG.tx_loops ->YbF C QG.entry_call start QdOn.warm_loop QebG.warm_price.
Proof.
intros L. refine(Ys1 C _ _ _ _ _ _);[vm_compute;reflexivity|].
unfold YksE in L. rewrite List.Forall_forall in L.
apply(L(warm_mark,QebG.warm_price)).
- unfold QebG.tx_loops. do 5 right. left;reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma Ylxz C(start:state 64 HostMemory.HostMemory):YksE QG.entry_call start QebG.tx_loops ->YbF C QG.entry_call start QdOn.YkqV QebG.slots_price.
Proof.
intros L. refine(Ys1 C _ _ _ _ _ _);[vm_compute;reflexivity|].
unfold YksE in L. rewrite List.Forall_forall in L.
apply(L(YkqQ,QebG.slots_price)).
- unfold QebG.tx_loops. do 6 right. left;reflexivity.
- vm_compute;reflexivity.
Qed.
End Qedm.
Module Qedn.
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
Import Qg1 Qap QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao Qap Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QbY Qap QT QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QaI Qap.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qdu QcL.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QAb.
Import Qxu Qder Q2v QnM Qnr QTw.
Import Qap QbY QT QaR QfC QJ QdW Qii QnI Qgr QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QAb Q2v QdfS Q4q.
Import QdgF Qdes Q4q QdgG QdgJ QWF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QAb Qww QJ Qfc Qf5 QdgN Qdeu QdgR QdgO QdgK QdgS QWO QdgL QWF QdgW QdgY Qdeq QdgZ Qdhc.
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
Import Qg1 Qap QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao Qap Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QbY Qap QT QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QaI Qap.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qdu QcL.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QSo.
Import Q7D.
Import Qap QbY QT QaR QfC QJ QdW Qii QnI Qgr QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QAb Q2v QdfS Q4q Qxu Qder.
Import QdgG.
Import QdgK QdgS Qdhd.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjo Qdjb Qdjp Qdjk QdUn Qdjc Qdjd QdgL QdgN QWF Qdhg QWO Qkr.
Import Qdjq.
Import Qdjq QeaZ Qeac.
  Local Abbreviation storb:=(Yh guestFn_stor_lookup).
Local Abbreviation hasb:=(Yh guestFn_htab_has).
Local Abbreviation isb:=(Yh guestFn_is_warm_storage_key).
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Local Abbreviation loadb:=(Yh guestFn_op_sload).
Local Abbreviation wskb:=(Yh guestFn_warm_storage_key).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation jsetb:=(Yh guestFn_jset).
Local Abbreviation putb:=(Yh guestFn_set_storage).
Local Abbreviation top:=(0,18446744073709551615).
Definition Yly0:YbU:=(strlit "stor_lookup",([top;top;top],both_fee)).
Definition Yly1:YbU:=Eval vm_compute in(strlit "get_storage_original",([top;top],sub_fee(strlit "get_storage_original") [top;top] (with_rows[has_row;Yly0;rec_row;world_row]))).
Definition Yly2:option N:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in lwalk lean_rate T X P(with_rows[Yly0;rec_row;world_row] (low_high T X P))200[]get_tail.
Definition warm_tail:N:=Eval vm_compute in match Yly2 with Some n=>n|None=>0 end.
Definition Yly3:N:=Eval vm_compute in YF getb+(key_fee+(1+(mark_fee+warm_tail))).
Definition Yly4:YbU:=(strlit "get_storage",([top;top],Yly3)).
Definition Yly5:YbU:=Eval vm_compute in(strlit "op_sstore",([],sub_fee(strlit "op_sstore") [] (with_rows[test_row;key_row;Yly1;put_look_row;Yly4]))).
Definition Yly6:YbU:=Eval vm_compute in(strlit "op_sload",([],sub_fee(strlit "op_sload") [] (with_rows[test_row;key_row;Yly4;push_row]))).
Print both_fee. Print Yly1. Print Yly3. Print Yly5. Print Yly6.
End Qedn.
Module Qedo.
Import Q9d Qtf QMW Qda QZa Qa7 QfA.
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
Import QcC Qat QfA QT QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QAj QfD Qae Q6M QWK Qlr QaT Qbk QDo.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqC.
Import QJw.
Import Qcj3.
Import Q3w Q3J Q2Q Q29 QuX Q9x QZA Qc9O.
Import QaI Qfp Qom QrT QaYA QOS QasP Qva Qke Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qgj QgU QasI Qe3 QaR Qqm QaZt QiY QaY7 Qsu QO2 QPC Q8C Qcw QaoF.
Import Q6v Q2P Qci0 QN3 Q9d Qtf.
Import QZa.
Import QJv Qqx QrH QQy QGZ QRy QBi Q6M QDo Qci1.
Import Qm9 QA8 QcC.
Import Qhl Qb7Q.
Import Qb7S.
Import QQm Qars QBq QatT QaN Qbb.
Import QcI.
Import Qf1 QZh QiQ.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import QlW QaX QbJ Qb70 Qb7H Qb72.
Import Q7V Qawf QkZ Qb4A Qb4C Qb7k Qc4S Qc4T QasT Qav5.
Import Qb7n Qb8C.
Import Qc4H Qc4I.
Import Qb7Y.
Import Qb7Z Qc4V.
Import QW2 Qp8 Qeg.
Import Qc4C Qb7R QfA QfD SiteTracker.
Import Qc4E Qc4F Qc4G QfC QCx QL7.
Import Qc4Y Qcy Qfq QaK Qdr Qat QT Qiq Qab QJ QN Qae Qa7 Qlr.
Import ProtectedGlobal.
Import QaP QAj Qc4X Qc4Z QdBi QVE QdBj Qns QcjB Qcpj Qciw QdBg QdBk Qciu Qciv Q1U QS1 Qda QdBh QdBl QL9 Qmi Qn8 QWK Qb9M Qoq QaL Qau QMW QaT Qbk QdEo QcJ1 QcIx Qb9N Qp2 Q96 Qd3J Qsf QdBm QalS.
  Definition Yly7(r:S) (top bs:word 64):=exists outer,Yao r bs 32(Yq outer) /\Yav outer=20/\YaR r top outer/\ YhL r(Yq outer)(n2w(Yav outer)*n2w 8)%w(fun v=>exists q,Yq q=v/\Yav q=32/\Ybj r top q).
Theorem Yly8(sys r:S)bs tx arr w prev Inner buf P top:Yaz sys w prev ->YHe sys bs arr(Yxt bs prev)Inner ->(forall q,Inner q ->Yiwn sys arr buf P q) ->Yn sys tx ->w2n tx<=w2n top ->memaddrs r=memaddrs sys ->be r=be sys ->account_snapshot sys r bs tx ->YwH sys sys r bs tx arr ->Yly7 r top bs.
Proof.
intros Live(z&h0&previous&prior&oldOwn&oldTx&Top&Prefix&More&Prior&Floor&Dom&Byte&Slots&Kept&Each)Placed Ptr Grow Same Endian FromSys High.
pose proof Top as(_&_&_&_&_&Rows&_&Ready&_&_&Gap&_&_&KeyLo&KeyArr&_).
pose proof(Floor tx Ptr)as End.
pose proof(YUy z sys bs tx h0 previous Rows Ready Slots(fun r0 I=>Kept r0(in_or_app _ _ _(or_introl I))(Ready r0 I)))as Seed.
pose proof(Ycg z sys r bs tx Seed FromSys)as Whole.
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(YAg _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(br&Ib& ((Dz&Field) &Wb&Sb)).
destruct(proj1 Whole spec J z h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl))as(Final&KeptB).
assert(Dr:memaddrs r=memaddrs z)by congruence.
assert(Br:be r=be z)by congruence.
assert(Lift:forall q,Ycd(YV q)z r ->YaC z h0 q ->Ybj r top q).
{ intros q K Rq;pose proof(YaQ z h0 q Rq)as(Base&Key&Wide&Content);split;[exact Base|split;[exact Key|split;[exact Wide|]]].
exact(Yl6 z r h0 top _ _ _(table_lanes q)_ Content(N.le_trans _ _ _ End Grow)Key eq_refl Dr Br K). }
destruct(Prior tx End _ Field)as(Term&Tied).
exists br;split;[split;[rewrite Dr;exact Dz|exact Final]|split;[exact Wb|split;[exact(YdgX z r h0 br top(conj(YaQ z h0 br(Ready br Ib))(Tied br Ib eq_refl)) (N.le_trans _ _ _ End Grow)Dr Br KeptB)|]]].
assert(Term1:YhL z(Yq br)(n2w(Yav br)*n2w 8)%w(fun v=>YID z h0 prior v/\YAu z bs v)).
{ destruct Term as(nodes&nx&Ns&Nx&Term);exists nodes,nx;rewrite Wb;split;[exact Ns|split;[exact Nx|]].
intros i v Ri Li Vi;split;[exact(proj1(Term i v Ri Li Vi))|].
exists(Yq br),nodes,nx,i;repeat(split;[assumption|]);exact Vi. }
refine(Ybmf r _ _ _ _ _(Y5R z r h0 br _ _(Ready br Ib)Term1 Dr KeptB)).
intros v((q&I&Addr&Width&Rq) &Target);exists q;split;[exact Addr|split;[exact Width|]].
refine(Lift q _ Rq).
pose proof(YOD z sys h0 oldOwn bs oldTx arr previous prior tx w prev q Top Prefix Live More End Seed I Rq)as Clear.
rewrite<-Addr in Target;destruct(Placed q(Each q I Width Rq Target))as(Far&_).
intros c len a Seg C.
exact(eq_trans(High q Clear c len Seg(proj1(Far c len Seg))a C)(Kept q(in_or_app _ _ _(or_intror I))Rq c len a Seg C)).
Qed.
End Qedo.
