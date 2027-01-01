From Candidate Require Import ProofBatch0084 ProofBatch0093 ProofBatch0089 ProofBatch0006 ProofBatch0092 ProofBatch0036 ProofBatch0066 ProofBatch0067 ProofBatch0035 ProofBatch0026 ProofBatch0058 ProofBatch0021 ProofBatch0054 ProofBatch0010 ProofBatch0002 ProofBatch0007 ProofBatch0023 ProofBatch0022 ProofBatch0057 ProofBatch0125 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0123 ProofBatch0145 ProofBatch0134 ProofBatch0129 ProofBatch0043 ProofBatch0099 ProofBatch0059 ProofBatch0011 ProofBatch0003 ProofBatch0000 ProofBatch0034 ProofBatch0020 ProofBatch0013 ProofBatch0041 ProofBatch0019 ProofBatch0018 ProofBatch0068 ProofBatch0120 ProofBatch0154 ProofBatch0063 ProofBatch0083 ProofBatch0106 ProofBatch0098 ProofBatch0100 ProofBatch0090 ProofBatch0014 ProofBatch0091 ProofBatch0001 ProofBatch0029 ProofBatch0077 ProofBatch0024 ProofBatch0139 ProofBatch0119 ProofBatch0045 ProofBatch0126 ProofBatch0080 ProofBatch0140 ProofBatch0142 ProofBatch0122 ProofBatch0082 ProofBatch0053 ProofBatch0065 ProofBatch0039 ProofBatch0128 ProofBatch0133 ProofBatch0121 ProofBatch0116 ProofBatch0047 ProofBatch0004 ProofBatch0015 ProofBatch0009 ProofBatch0087 ProofBatch0086 ProofBatch0132 ProofBatch0155 ProofBatch0156 ProofBatch0146 ProofBatch0044 ProofBatch0061 ProofBatch0025 ProofBatch0157 ProofBatch0161 ProofBatch0175 ProofBatch0131 ProofBatch0076 ProofBatch0078 ProofBatch0055 ProofBatch0012 ProofBatch0130 ProofBatch0085 ProofBatch0136 ProofBatch0105 ProofBatch0144 ProofBatch0046 ProofBatch0017 ProofBatch0005 ProofBatch0056 ProofBatch0037 ProofBatch0032 ProofBatch0028 ProofBatch0038 ProofBatch0160 ProofBatch0062 ProofBatch0064 ProofBatch0124 ProofBatch0051 ProofBatch0073 ProofBatch0052 ProofBatch0040 ProofBatch0158 ProofBatch0103 ProofBatch0074 ProofBatch0042 ProofBatch0070 ProofBatch0118 ProofBatch0088 ProofBatch0075 ProofBatch0097 ProofBatch0102 ProofBatch0096 ProofBatch0094 ProofBatch0049 ProofBatch0060 ProofBatch0112 ProofBatch0069 ProofBatch0079 ProofBatch0117 ProofBatch0111 ProofBatch0113 ProofBatch0152 ProofBatch0104 ProofBatch0050 ProofBatch0071 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0115 ProofBatch0114 ProofBatch0135 ProofBatch0072 ProofBatch0101 ProofBatch0127 ProofBatch0137 ProofBatch0141 ProofBatch0153 ProofBatch0166 ProofBatch0173 ProofBatch0174 ProofBatch0143 ProofBatch0148 ProofBatch0149 ProofBatch0150 ProofBatch0151 ProofBatch0170 ProofBatch0159 ProofBatch0162 ProofBatch0167 ProofBatch0168 ProofBatch0165 ProofBatch0169 ProofBatch0163 ProofBatch0164 ProofBatch0109.
From InitE.Guest Require Basic Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.n_bit Require alignment words byte.
From Galette.HOL.src.coretypes Require option.
From InitE.InitE Require SourceAllocation Challenge NatE Observations SourceSemantics SubmissionModel Parameters.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require Lia List ZArith Relations FunctionalExtensionality PropExtensionality Bool.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Sorting Require Permutation.
Module Qdxp.
Import QhD QZ Qgp Qcs QzL Qap QaG QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qaw Qem QeN Qso Qwq QsZ.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz Qvr QaF QeG Qa3 Qam Qah QaQ QAa QoL QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee.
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
Import QG QAk QBO Qgr QeW QcJ QoX Qsm QzJ QN QEG QE7 QGh QGT QgB QaH Qao Qay.
Import QJ QbS FrameIterationWork Qcm.
Import QGY QaP Qzk Qfl QwT QE2 Qcc QuZ QqR QEy Qar Qa2 QFR QGU QHQ Qdx Qcz Qcg QHI QIO QrP QsJ.
Import QrP QsJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnv QdUL QdUM QdUN QWw QdUO QdUQ QdUR QdUW QdUX Qdxe Qdxi.
  Import Qdxl.
Definition money {F} dear deposit last(s:state 64 F)q:=exists n l b,Yfx s n/\frames s l/\(b=last \/b=0/\cold s) /\q=dear*n+deposit*N.of_nat l+b.
Lemma money_data {F} dear deposit last(s t:state 64 F)q:memory t=memory s ->globals t=globals s ->money dear deposit last s q ->money dear deposit last t q.
Proof.
intros Me G(n&l&b&Pn&Fs&B& ->);exists n,l,b.
split;[exact(YMr s t n G Me Pn)|split;[exact(YQE s t l Me G Fs)|split;[|reflexivity]]].
destruct B as[B|(B&C)];[left;exact B|right;split;[exact B|]].
intros ev rec A R;unfold YF in A;rewrite G in A,R;pose proof(C ev rec A R)as V;unfold YgL,Qa2.Ybw,Yl in*;rewrite Me;exact V.
Qed.
  Definition hash_split root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32] /\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
  Definition whole_bytes:=[84;85;240;245].
Definition whole_split root(start:S)rate high:=forall s t k b j,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~YbS s t k ->List.In(w2n b)whole_bytes ->YvB s t b j ->k+rate*room t<=high+rate*room s.
Theorem priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWS(set_clock(k+3)s0)1 ->Y0Q QG.entry_call start ->cheap<=dear ->five<=dear*5 ->middle<=last ->cheap<=middle ->middle+deposit<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->hash_split QG.entry_call start rate cheap ->five_split QG.entry_call start rate five ->YlmV QG.entry_call start rate five ->139+Qdxk.storage_cheap<=cheap ->139+create_cheap<=cheap ->YLp QG.entry_call start rate middle -> (forall s t j,reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->j+rate*room t<=clean+rate*room s) ->whole_split QG.entry_call start rate high ->Qdxb.paid_rounds QG.entry_call start(money dear deposit last)rate.
Proof.
intros D start Prem Pay Lm1 Lm2 Lm3 Lm4 Lm5 Lm6 Lm7 Lm8 Split Hash Five Cs Cc Medium CleanPrice Done s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(Qdxk.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Status& ->);pose proof(YHY s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Loss:forall m' g,m'+g<=c ->dear*m'+dear*g<=dear*c)by(intros m' g A;rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact A).
assert(More:deposit*N.of_nat(Datatypes.S l)=deposit*N.of_nat l+deposit)by(rewrite Nat2N.inj_succ,N.mul_succ_r;reflexivity).
assert(Stays:forall m' g Q,Yfx t m' ->frames t l ->bal=last ->m'+g<=c ->Q<=dear*g ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat l+last),Q;pose proof(Loss m' g A).
split;[exists m',l,last;auto 6|split;[lia|exact W']]. }
assert(Opens:forall m' g Q,Yfx t m' ->frames t(Datatypes.S l) ->bal=last ->m'+g<=c ->Q+deposit<=dear*g ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat(Datatypes.S l)+last),Q;pose proof(Loss m' g A).
split;[exists m',(Datatypes.S l),last;auto 6|split;[lia|exact W']]. }
assert(Stops:forall Q,frames t l ->bal=last ->cold t ->Q<=last ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros Q Fq Eb Cold B W';exists(dear*m+deposit*N.of_nat l+0),Q;pose proof(Loss m 0 ltac:(lia)).
split;[exists m,l,0;auto 7|split;[lia|exact W']]. }
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjTV 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjTS).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YOY;[exact Run|discriminate]).
assert(On:Yam Yap x=true)by(apply YS7;[exact Act|lia]).
assert(On':Yam Yap y=true)by(apply YS7;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yce x)by(rewrite Up;exact(YjTZ 3 _ _ _ _ At)).
destruct(YPY _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjWT _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YQE s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YQE y t i eq_refl eq_refl)).
destruct(Yaz YA YR(dec_clock x))as(j2&W2).
destruct(classic(YbS(dec_clock x)y j2))as[Clean|NC2].
{ destruct(Ykfj input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YCd x _ _ Fx Fa)as ->.
exists(dear*m+deposit*N.of_nat l'+last),clean;split;[exists m,l',last;pose proof(Back _ Fb);auto 6|split].
{ pose proof(Loss m 0 ltac:(lia))as Lo;rewrite Nat2N.inj_succ,N.mul_succ_r;lia. }
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(Yket 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbS(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(Ykfk 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=last).
{ destruct Status as[B|(_&C)];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YEO _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(YgL s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
assert(Arena:YZ x).
{ destruct Drops as(_&U&P&_).
exact(Yme(set_clock(k+3)s0)x Yce(1+1)Mu(Qaw.Yaa _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock s))pc)Yar=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YLh;exact Pc|].
rewrite Dx;change(Ybp(YaZ(more 3(dec_clock s)))pc)with(more 3(Ybp(YaZ(dec_clock s))pc));rewrite YLh;exact Fetch. }
pose proof(Ykfg input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yoo 3 s c Pot)j2 W2 NC2)as Level.
assert(Cheap:j+rate*room t<=cheap+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intro Low;destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- refine(Stays m 1 cheap Pm(Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Low);lia.
- pose proof(YCd x _ _ Fx Fa)as<-.
refine(Opens m2 98 cheap(YkP 3 t m2 Pm2) (Back _ Fb)Funded _ _ Low);lia. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[exact(Cheap Low)| |contradiction].
assert(Whole:List.In(w2n b)whole_bytes ->j+rate*room t<=high+rate*room s).
{ intro Wb;exact(Done _ _ _ b i Iter M Heap Run W NC Wb Op). }
assert(Which:w2n b=32 \/List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 20]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=middle+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]]].
- specialize(Mid ltac:(rewrite Read;cbn[List.In];lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Hash _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qdxo.Ylmt input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlmQ input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlmS input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yl4f input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Yl4a(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In]in In2|-*;tauto).
destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+refine(Stays m3 98 high Pm3(Back _(YjE _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in In2,Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In];destruct Which as[H|H];rewrite H;auto 6).
destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yoo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+refine(Stays m3 98 high(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+pose proof(YCd x _ _ Fx Fa)as<-.
refine(Opens m3 196 high(YkP 3 t m3 Pm3) (Back _ Fb)Funded _ _(Whole Wb));lia.
+apply Cheap.
assert(Poor':YLl(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(YrJ x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yoo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+refine(Stays m3 98 middle(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
+pose proof(YCd x _ _ Fx Fa)as<-.
refine(Opens m3 98 middle(YkP 3 t m3 Pm3) (Back _ Fb)Funded _ _ Mid);lia.
+refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
Qed.
End Qdxp.
Module Qdxq.
Import QN.
Import FrameIterationWork QJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qlx QaH Qab Qlj QcG Qm2 QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 QaC Qab Qap QgQ.
Import HostMemory.
Import QcbK QAm Qx9 QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK.
Import QcdM Qc0 Qdz Qgl QcO.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):evaluate(Yex,YaZ(dec_clock x))=(None,a) ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->evaluate(Ygx,ep)=(None,b) ->eval(YcX(dec_clock x)b(strlit "done"))Yap=eval x Yap.
Proof.
intros Sel Epi Arm.
pose proof(YeO(strlit "go") (Yex,YaZ(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeO(strlit "go") (Qdz.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeO(strlit "go") (Ygx,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcX(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcX;cbn[set_locals locals];rewrite YcMM;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yhx(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
exact Guard.
Qed.
Import Qa2.
End Qdxq.
Module Qdxr.
Import pan_commonProps.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.
Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.
Import QtX QeW QJ QcTQ QsG QcJ QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaH Qbp Qa3 QaP.
Import Qab FrameIterationWork.
Import Parameters.
Import Qap Qa2.
Import Qbu.
End Qdxr.
Module Qdxs.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT Qsx.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF.
Import words.
Import Qww QAw Qao QJ QaP Qf0 Qiu QgB Qa2 Qa3.
Import QaH Qay QbM QQ FrameIterationWork QHg.
Import QdKu Qcz Qcg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QJL Qa2.
  Import Qdxb.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (terminal rate:N).
Hypothesis Steps:Y0Q root start.
Hypothesis Rounds:Qdxb.paid_rounds root start P rate.
Hypothesis Dear:Ybt rate root start YR terminal.
  Variable rebate:state 64 F->N.
Hypothesis Final:forall s u n p,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->Yfx s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->~Ym1 u ->rebate u<=4*(n-1)+p.
Theorem refund_loop:forall n p s r t k,Yfx s n ->P s p ->has_heap s ->reached root start Yce s ->mapped s ->Ym1 s ->evaluate(Yce,s)=(r,t) ->r<>Some TimeOut ->source_work YA Yce s=Some k ->k+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Final rebate.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M On E NT W.
pose proof(Yaxy s n Pot)as Positive.
assert(Idle:forall x h,~Ym1 x ->has_heap x ->evaluate(Yce,x)=(r,t) ->source_work YA Yce x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(Ykes x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
pose proof On as(v&G&NZ).
unfold Yce in E,W;rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaO,J in W;change(YA(While Yap YR))with 4 in W.
assert(Least:4<=4*n)by lia.
assert(Stop:4+(j+0)+owed rate res u<=4+4*n+terminal+p+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YA Yce u=Some h ->evaluate(Yce,u)=(r,t) ->4+(j+h)+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Yai2 _ _ _ B)]).
assert(Next:reached root start Yce u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Ym1 u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &g&Pp&Cost&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Active Rest NT H)as(Sum&Ha);split;[|exact Ha].
lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[|exact Ha].
pose proof(Final s u n p Site M On C Pot Second Heap B Off)as Cap.
destruct(idle_loop_end u r t Off Rest)as[(-> & ->)| ->];lia. }
destruct(Yaz YA Yce u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Yai2 _ _ _ B)];change(While Yap YR)with Yce in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
End Ledger.
End Qdxs.
Module Qdxt.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT Qsx.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF.
Import words.
Import Qww QAw Qao QJ QaP Qf0 Qiu QgB Qa2 Qa3.
Import QaH Qay QbM QQ FrameIterationWork.
Import QdKu Qcz Qcg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import QdxV QdUO QdxW Qbp Qdxb Qdxs Qdxp.
Section Spend.
Context {F:Type} (root:prog 64)(start head:state 64 F)(dear deposit last terminal rate:N).
Local Definition tracked(x:state 64 F)p:=money dear deposit last x p/\ Qbp.driver_prefix head x.
Hypothesis Steps:Y0Q root start.
Hypothesis Rounds:Qdxb.paid_rounds root start(money dear deposit last)rate.
Hypothesis Dear:Ybt rate root start YR terminal.
Lemma Ylmu:Qdxb.paid_rounds root start tracked rate.
Proof using Rounds.
intros x u n p k R M A C G(B&Pre)H E On Work.
destruct(Rounds x u n p k R M A C G B H E On Work)as(q&g&Q&Pay).
exists q,g;split;[split;[exact Q|]|exact Pay]. eapply prefix_next;[exact Pre| |exact E].
destruct A as(w&Eval&NZ). unfold Yam;rewrite Eval;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
now rewrite(proj2(N.eqb_neq _ _)C).
Qed.
Variable left:state 64 F->N.
Hypothesis Close:forall s u ev,Qbp.driver_prefix head s ->reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->~Ym1 u ->left u<=liquid s ev.
Theorem Ylmv s t k n p gas:Qbp.driver_prefix head s ->Yfx s n ->money dear deposit last s p ->n<=gas+2 ->p<=dear*(gas+2)+deposit+last ->has_heap s ->reached root start Yce s ->mapped s ->Ym1 s ->evaluate(Yce,s)=(None,t) ->source_work YA Yce s=Some k ->k+rate*room t<=4+8+terminal+2*dear+deposit+last+(4+dear)*(gas-left t)+rate*room s/\has_heap t.
Proof using Steps Rounds Dear Close left.
intros Prefix Pot Q A B Heap Site M On E W.
assert(Final:forall x y m q,reached root start Yce x ->mapped x ->Ym1 x ->clock x<>0 ->Yfx x m ->tracked x q ->has_heap x ->evaluate(YR,dec_clock x)=(None,y) ->~Ym1 y -> (4+dear)*left y<=4*(m-1)+q).
{ intros x y m q R Map Run Time G(Bank&Past)Mem Step Stop.
pose proof G as(ev&rec&chain&Global&_).
pose proof(Close x y ev Past R Map Run Time Global Mem Step Stop)as Rem.
destruct Bank as(m1&l&v&Pm&_&_& ->).
pose proof(YHY _ _ _ G Pm)as<-.
assert(S:liquid x ev+1<=m).
{ destruct G as(e0&rec0&c0&E0&R0&Ch& ->).
rewrite Global in E0;injection E0 as<-.
inversion Ch;subst;unfold liquid,Yhk;cbn[List.fold_right];unfold YJa;cbn[fst snd];lia. }
nia. }
destruct(Qdxs.refund_loop root start tracked terminal rate Steps Ylmu Dear(fun y=>(4+dear)*left y)Final n p s None t k Pot(conj Q Prefix)Heap Site M On E ltac:(discriminate)W)as(S&H).
change(owed rate None t)with(rate*room t)in S;cbn beta iota in S;split;[|exact(H eq_refl)].
pose proof(N.mul_le_mono_l _ _ dear A);nia.
Qed.
End Spend.
End Qdxt.
Module Qdxu.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT Qsx.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF.
Import words.
Import Qww QAw QJ QaP Qf0 Qa2 Qa3.
Import QaH QbM FrameIterationWork.
Import Qcg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import Qbp.
End Qdxu.
Module Qdxv.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT Qsx.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF.
Import words.
Import Qww QAw QJ QaP Qf0 Qa2 Qa3.
Import QaH QbM FrameIterationWork.
Import Qcg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import Qbp.
  End Qdxv.
Module Qdxw.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ QaH.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qgr QmN.
Import QaN5 QT QN Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH.
Import SourceSemantics.
Import QbX.
Import list.
Import Parameters.
Import QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 QeW QcoQ QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Import QcyL QaX QGP.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG2.
End Qdxw.
Module Qdxx.
Import QcTO.
Import Base.
Import extra.
Import QZ QT Qj5 Qil QiK Qah QnN QmD Qn2 QbP QQ QbF QaH Qdg Qac Qai Qay Qbr QmV QjF Qna Qd8 Qaf QeW QJ Qab Qck QY QN QG Qao Qng QfP Qak QaA.
Import HostMemory.
Import BBCopy Qaw Qah Qpd QQ Qai QN Qgs QG.
Import Parameters SourceSemantics.
Import QU Qas.
Import FrameIterationWork.
Import Qa3 Qiq QmW Qkh Qab QfW Qfp Ql5 QfY Qa2 Qbp Qao Qay QaP Qjv QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qaj Qap QbJO QY QJ Qaf QG QbFD QQ QN QT QbFE Qac Qaw Qah Qak Qdg QZ QF4 Q4J Q17 QaH Qai QcK Q0u QHK QyN.
Import panSem.
Import Qbr QJ Qab QY Qaf QN QT QQ Qak QyN QvI QbP QiB QNl Qac Qdx Qap Qdg.
Import asm.
Import QY QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QyN Q0u QHK.
Import ffi.
Import lemmas.
Import QAw QZ QN QT QU Qao.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qbr QQ Qaj Qab QbP QvI QaH Qck QaA Qaf QG Qah Qak QbX.
Import list.
Import QG QbP QfF Qap QaH Qao Qay.
Import QiB Qdx QY QNl QAR Qdg QcTJ Qac QvI Qa2 Qge QsS Qzr QcTK Qd8 QfP QS8 Qacg Qcy Qai Qaw QgV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbr QvI Qaj QQ QT Qdx Qdg QN QJ Qab Qac Qaf Qak QZ QU.
Import SourceSemantics.
Import QcTD QsS QQ QG Qab Qah Qaw Qcy QeW Qai QcTN QcT5 QcyM.
Import Qg2 QtU Qpy QY.
Import Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qck QaH QG Qak Qaj.
Import asm.
Import Qaf QU QiB QaM QaX QZ Qa2 Qa7 Qaj QsS Qbe QQ QbX Qai.
Import Qa5 QcTK QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qah Qaw Qcy Qa3.
Import Qai QY QJ QaH QbP QeG Qa2.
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
Import QAw QZ QN QT QU Qao.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qbr QQ Qaj Qab QbP QvI QaH Qck QaA Qaf QG.
Import SourceSemantics.
Import Qah Qak QbX.
Import list.
Import Parameters.
Import QG QbP QfF Qap QaH Qao Qay.
Import QiB Qdx QY QNl QAR Qdg QcTJ Qac QvI Qa2 Qge QsS Qzr QcTK Qd8 QfP QS8 Qacg Qcy Qai Qaw Qa5 QU QIT QcoI Qkd QcoK QeW QcoQ QzA QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Import QAj Quf QcyL QaX QGP.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdxw.
Definition Ylmw(sys post:S)ev rec gas:=exists u work,reached Yae sys(Seq preparation prepared)u/\evaluate(preparation,u)=(None,post) /\ source_work YA preparation u=Some work/\YiQ6 u ev rec gas.
Theorem prepared_meter_tx input ctxt s0 k(sys s:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yae sys -> (forall proc msg,lower<=clock proc ->reached Yae sys Ycq proc ->Ya proc(strlit "msg")msg ->YbR6 proc msg/\Ybw proc msg 40<=budget) ->lower<=clock s ->reached Yae sys prepared s ->exists ev rec gas,Ykn ev rec[] /\gas<=budget/\Ylmw sys s ev rec gas.
Proof.
intros D start Top Fund Time Site0;pose proof(YPj start sys Top _ _ Site0)as Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
destruct(Yl1R start sys C Top s Site0)as(x&u&en&z&ret&T&Open&Enter0&Body&Kind& (msg&Msg&Arg) &Same&Back&At0&Prep);pose proof(YPj start sys Top _ _ At0)as At;pose proof(YPj start sys Top _ _ Enter0)as Enter.
destruct(Yl1S start sys C Top x msg Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as(Operand&Amount).
{ pose proof(eq_trans Same Frame)as From.
destruct(YbR7 proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybw en msg 40).
assert(Bound:gas<=budget).
{ unfold gas,Ybw,Yl;rewrite Memory;exact Amount. }
pose proof(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(Ye8 input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiQ5 en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yx v=Yx z ->YiQ6 v child rec gas).
{ intros v Eq;apply(YiQ7 v child rec gas(YAY z v _ _ _ Eq Credit)).
unfold spendable,Ybw,Yl;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(Yaz YA preparation u)as(work&W).
exists child,rec,gas;split;[exact Geo|split;[exact Bound|]].
exists u,work;exact(conj At0(conj Prep(conj W(Copy u Back)))). }
Qed.
Theorem Ylmx input ctxt s0 k lower(sys post:S)cap child rec gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower+1<=clock post ->cap<=200000000 ->YjQF start lower cap ->reached QG.entry_call start Yae sys ->Ykn child rec[] ->gas<=cap ->Ylmw sys post child rec gas ->QvI.root_credit post child rec gas/\ exists u,reached Yae sys preparation u/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord child).
Proof.
intros D start U P Cut Cap Cases Top Geo Gas(u&work&To&Prep&Work&Meter).
pose proof(YPj start sys Top _ _ To)as Ready.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(At:reached QG.entry_call start preparation u)by(exact(reached_child _ _ _ _ _ _ Ready(seq_left_run _ _ _))).
destruct Meter as((Ev&Cur&Tag) &Value&_).
split;[|exists u;split;[exact(reached_child _ _ _ _ _ _ To(seq_left_run _ _ _))|exact Ev]].
assert(Fund:QvI.root_credit u child rec gas)by(split;[exact(conj Ev(conj Cur(spill_root u child rec Tag)))|lia]).
destruct(YDx u post work(YN _ _(proj1 M)_ _ At)Prep Work)as[(Same&_)|(en&fin&ret&j&_&Same&Done&Grade&End&Price&Dom&Visit)].
- exact(YAY u post _ _ _ Same Fund).
- assert(Time:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
destruct(YcDl QG.entry_call start lower(lower+1)ltac:(lia)U P)as[U1 P1].
destruct(Yd82 input ctxt s0 k lower u D U1 P1 At Time)as(actual&R&Low).
rewrite Cur in R;injection R as<-.
destruct(Yd80 input ctxt s0 k u child lower D U1 P1 At Time Ev)as(msg&Link&Ext).
assert(L:Yl en child 112=panSem.Word msg)by(unfold Yl;rewrite(f_equal fst Same:memory en=memory u);exact Link).
pose proof(Yxt _ _ _ _ Visit)as ToDepth;rewrite Prep in ToDepth;cbn in ToDepth.
exact(YAY fin post _ _ _ End(Cases u en fin child rec msg gas ret ltac:(lia)At Time ltac:(rewrite Prep;exact Cut)Visit Same(reached_trans _ _ _ _ _ _ At Visit)ltac:(lia)Geo Low L Ext(YAY u en _ _ _ Same Fund)Done)).
Qed.
Theorem startup_grant_tx input ctxt s0 k(sys:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->Y3d start lower ->Yit start lower ->reached QG.entry_call start Yae sys ->budget<=16777216 -> (forall proc msg,lower<=clock proc ->reached Yae sys Ycq proc ->Ya proc(strlit "msg")msg ->Ybw proc msg 40<=budget) ->forall h,lower<=clock h+1 ->reached Yae sys driver h ->exists ev rec gas,gas<=budget/\ QvI.root_credit h ev rec gas/\ exists u,reached Yae sys preparation u/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev).
Proof.
intros D start U P Pack Setters Auth Sites Top MaxBudget Grant h Time Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YNg start lower M(Yaa _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcT u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YQi start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjQH input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YjQE input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(Yl1F sys h(Yl1H start sys(proj1 M)Top)Site)as(x&y&Earlier&Later&At0&Call&End);pose proof(YPj start sys Top _ _ At0)as At.
destruct(Yl1G sys x(Yl1H start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:exists ev rec gas,Ykn ev rec[] /\gas<=budget/\Ylmw sys post ev rec gas).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N;split.
- exact(proj1(Yj1e start proc msg lower M Sources Warm Deploy Child Cut(YPj start sys Top _ _ R)N)).
- exact(Grant proc msg Cut R N). }
destruct Meter as(ev&rec&gas&Geo&Cap&Setup).
destruct(Ylmx input ctxt s0 k lower sys post budget ev rec gas D U P ltac:(lia)ltac:(lia)Depth Top Geo Cap Setup)as(Fund&Link).
pose proof(YbOt z x ev rec w gas(YAY post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Ye8 input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qck.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:QvI.root_credit last ev rec gas).
{ apply(Yj1E entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(YkC x ev))as[Quiet|Busy].
- apply(YAY x t _ _ _);[|exact Launch].
exact(Yd8x x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(Yj1G e ev r))as[Q|Other].
+assert(Me:mapped e)by(change(mapped(Yj e));rewrite Frame;exact Mx).
assert(Ce:QvI.root_credit e ev rec gas)by(exact(YAY x e _ _ _(f_equal(@Yx _)Frame)Launch)).
exact(YAY e t _ _ _(Yj1H e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+pose proof(YDr _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (reached_trans _ _ _ _ _ _ Act Inside)Frame Geo Launch ltac:(lia)Busy Exit Run ltac:(lia)Other). }
exists ev,rec,gas;exact(conj Cap(conj(YAY last h _ _ _ End Final)Link)).
Qed.
End Qdxx.
Module Qdxy.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaM QJ Qda Qak QaH QN QT Qww.
Open Scope N_scope.
Definition open_mark:=YfK "child".
Definition root_open:=DecCall(strlit "child")One(strlit "frame_open") [loc "msg";Const(n2w 0)] (Seq Skip(Seq preparation prepared)).
Example Yaxq:prefix_target open_mark[strlit "msg"]Ycq=Some root_open.
Proof. reflexivity. Qed.
Local Opaque Ycq preparation prepared Yi evaluate.
Local Lemma root_lookup tab(msg:word 64)pc ls sh:FLOOKUP tab(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)) ->lookup_code tab(strlit "frame_open") [ValWord msg;ValWord(n2w 0)]=Some(pc,(ls,sh)) ->pc=Yh guestFn_frame_open/\FLOOKUP ls(strlit "msg")=Some(ValWord msg) /\FLOOKUP ls(strlit "kind")=Some(ValWord(n2w 0)).
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
Import QcTJ QfF.
End Qdxy.
Module Qdxz.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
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
Import Qgr QeW QcJ QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qdx Qcg.
Open Scope N_scope.
Import ListNotations.
Import QGP QeW.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qa2 QaH.
Import Parameters.
Import words.
End Qdxz.
Module Qdy0.
Import Qg2 QtU QbN QC3 Qpy QcZ QY.
Import QaI Qxu.
Import Qbw QHu QaJ Qap Qac Qan Qai QaT Qah Qaw Qqs Qzg Qd7 Qxd Qb5 Qag Qb3 QUd QaX QaM QQ Qkf Qg6 QqE QbB QJ QN Qae Qby Qbb Qad Qvl QER QZ6 Qb3m QTx QU2 QcHN Qab Qdv QaE QbRY Qaj QcHr QQp Qaa QZ QU.
Import panSem.
Import QzZ Qaw Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qae QhN Qau Qas QaD Qb3.
Import SourceSemantics.
Import Qai QdZ Qan QY QU Qad.
Import panProps.
Import QGI Qah QkM QPu QVe.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QfZ QQ0 QblL Qbg4 Qdl QeA Qas QT QU Qan Qah QQ QbF Qai QJ Qab Qaj QcRP QlZ Qfb QoQ Qnu QY QN Qau QG QcTn Qag Qbd QaW Qaf QkF QiM Qat Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qaj.
Import asm.
Import panLang.
Import Qaf QU QiB QaW QaM QcZ Qd7 QaX QZ Qa2 Qa7 Qg6 Qad Qaj Qaa Qbe QQ QbB QbX.
Import Parameters.
Import lemmas.
Import QqE Qkf Qbb Qvl Qaa Qxu Qzg QgG Qb9 QcoO QcoN Qzq Qagy QDM QkS QTd QcoP QzA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
  Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64), (Ybe start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\ (w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n log+YP<=w2n arr+128/\w2n arr+128<=floor) /\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\ w2n msg+176<=w2n packet/\ YEr mid bs tx log msg fence first(Yai base packet stop) /\ YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yai base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(YenU s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(Yho7 s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold YbC in*;now rewrite Gl|].
split;[apply(Yho2 s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yl in*;now rewrite Mem|].
split;[apply(YKr s t msg);[unfold Yl;now rewrite Mem|exact Loc]|].
exact(Yg43 s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
  Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->YfA YiI Y5Q YwV p=false ->reached QG.entry_call start p en ->Yg0 start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=Ypy(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry YiI creation_child_mark before_creation)(functions guestAst)=true/\ YfA YiI creation_child_mark before_creation QG.entry_call=true/\ YfA YiI creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start creation_body en ->Yg0 start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybef start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YFz deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\memory mid(msg+n2w 48)%w=memory caller(msg+n2w 48)%w.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qaw.Yaa _ _ _ D)as B.
destruct(Yj1M start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YN _ _ C _ _ W)as Cw.
pose proof(Yas _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbeN _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YKb start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yl w msg 24=Word ptr)by(unfold Yl;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj1L w caller msg ptr Cw Mw(Y38 u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:Yqk u msg).
{ apply(Ybed start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y38 u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YN5 w caller Yd9 hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yac hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YCm key(Reflected key In)w caller Yd9 hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yn in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbH _ _ _ _ At),(YbH _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yl u msg 24=Word(n2w 0)).
{ pose proof(Yj1N w caller msg Cw Mw RegionW Path)as Z;unfold Yl in*;now rewrite<-Mem. }
assert(Zero:Yl caller msg 24=Word(n2w 0)).
{ unfold Yl in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(YenC u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yak caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yen caller bs tx msg fence first(Yai base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(YdUo start w C W)as(d&Init&From).
pose proof(YN _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaf _ _ JK _ _ _ _ Codeq StableJ(reached_trans _ _ _ _ _ _ From Branch))), <-(proj2(Yaf _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiRq input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(reached_trans _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
assert(Off:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:Yg0 start deploy x).
{ destruct(range_below_output start w Ybk C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(Yho6 u caller(locals u)target bs tx msg fence first hp stop base(YN _ _ C _ _ At) (Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(YenT u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhoA u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhoB u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg43 u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
destruct(Yj1R input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(fun a=>a=(msg+n2w 48)%w)x mid val hp stop D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a ->;lia)Incl ltac:(intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YD;lia]) (conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhnx caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a ->;lia) (YgR caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact(Keep _ eq_refl)].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
  Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\ QJ.entry_call b(strlit "account_deployable")YFz deploy ls rt/\ evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yx v=Yx mid.
Proof.
intros Map Site Msg;destruct(YeX _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(YpR++[seq_first;conditional_yes;binding_tail;seq_second])YhO en creation_call v)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YV7 en u p(YN _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start Yd9 u)by(exact(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Prefix))).
rewrite(proj2 Ysu)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Ysu)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YL5 c)in Bind.
change(child_run YL5 c creation_call z)in Guard.
destruct(Ymq _ _ _ _ _ _ _ _ b c YbWY(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YL5 in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YDO Yt7 panLang.Skip,_)=(None,_) |- _=>apply YbWX in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qca.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YFz p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->memory mid(m+n2w 48)%w=memory s(m+n2w 48)%w.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(Ypy(strlit "process_message"))YfG s creation_body en ->lower<=clock s ->memory s(m+n2w 48)%w=memory en(m+n2w 48)%w.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybef start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qca.entry_body s _ _ _ _ _(YN _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybef start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbeN _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbH _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YN _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data) (eq_trans(YbH _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop& (Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_).
assert(Off:w2n(m+n2w 48)%w=w2n m+48)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
refine(Yj1T input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(fun a=>a=(m+n2w 48)%w)en s packet stop D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg _ eq_refl).
- intros a ->;lia.
- intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YD;lia].
- intros a ->;lia.
- intros a ->;lia.
Qed.
End Qdy0.
Module Qdy1.
Import Qaa Q3v.
Import Qg2 QtU Qbb QeT QbN Qg6 QHu QC3 Qpy QcZ QY.
Import Qxu Qbw QG5 Qac.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QiB QaM QcZ Qd7 QaX QZ Qa2 Qa7 Qg6 Qbe QQ QbB QbX QqE Qkf Qbb Q3v Qaa Qxu QcoG.
Import Qa5 QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaH Qbb Qaf QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY Qxu QAR QG5 Qbw Qd7 QcTJ Qac Qa2 QbB Qa5 QU QIT QeW QcoQ QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Import QAj QcyL Qxu QcoG Qg6 QaX.
Local Opaque evaluate Yi guestAst.
Import QGP QdxT Qdy0.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yae sys).
Hypothesis Sources:Ybef start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcT u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YQi start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")ptr ->Y1a s ptr.
Proof. intros T R N;exact(proj1(Yj1C start s ptr lower Map Sources(fun z=>Warm z ptr)T(YPj _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yae sys YhO wrapper) (NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=msg=base/\Ybw s msg 48=Ybw wrapper base 48.
Lemma route_low s ptr:lower<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlmF _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")msg ->Y1a s msg/\low s msg) ->reached Yae sys(Ysd(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Yl1L start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YPO _ _ _ _ _ Steps)as Earlier.
change(follows_route(YpR++[seq_first;conditional_no])YhO entry(Ysd(strlit "process_message"))last)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YN _ _(proj1 M)_ _ R)as C.
destruct(YV7 entry u p C Prefix)as(Slot& ->);apply YbSl in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Yqk entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd6d entry u _ msg C Reg Prefix(msg+n2w 48)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Ybw,Yl in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last -> (forall s m,clock last<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")m ->Y1a s m) ->reached Yae sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yae sys YhO en/\Ya en(strlit "msg")msg/\Yl last msg 48=Yl en msg 48.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Yl1L start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YPj _ _ Top _ _ At0)as At.
pose proof(YPO _ _ _ _ _ Steps)as Earlier.
change(follows_route(YpR++[seq_first;conditional_yes;binding_tail;seq_second])YhO en creation_call last)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YV7 en u p(YN _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start Yd9 u)by(exact(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Prefix))).
rewrite(proj2 Ysu)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Ysu)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YN _ _(proj1 Map)_ _ Inside)|rewrite(YbH _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YL5 c)in Bind.
change(child_run YL5 c creation_call z)in Guard.
destruct(Ymq _ _ _ _ _ _ _ _ b c YbWY(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YL5 in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YDO Yt7 panLang.Skip,_)=(None,_) |- _=>apply YbWX in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:Yqk en msg)by(exists hp,fp,sp;auto).
pose proof(Yd6d en b _ msg(YN _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 48)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yl;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yae sys YfG s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yae sys creation_body en/\Ya en(strlit "msg")msg/\Yl s msg 48=Yl en msg 48.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Yl1L start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YPj _ _ Top _ _ R0)as R.
pose proof(YPO _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YN _ _(proj1 Map)_ _ R)|rewrite(YbH _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(YnB _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtS _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj1Z _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yl;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yae sys Ycq s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Yl1M start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Yl1M start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yl en msg 48=Yl v msg 48)by(unfold Yl;now rewrite(f_equal fst State:memory en=memory v)).
unfold low,Ybw in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Ybw,Yl in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End Qdy1.
Module Qdy2.
Import Qc3z.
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
Import QT Qag QU Qan QaI QQ Qac QJ QY QN Qak Qh5.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaH QY Qab Qak Qac QaI QU Qan Qaz Qbz QaB Qgr QmN Qb8 QbY Qd5 Qa6 Qcd QdK Qe8 Qh5 QqO QXX QUX QoN QIu QT6 QkP Qqw QTd QcH4 QxA QJc QuY QGz QcIC Q2h QcID Q9n QH7 QcII QMn QcD6 QbYN QcCt QaE Qa5 QIT QcIP QkV Qyo QdZ.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import QdE7.
Definition range_payload_catalogs {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,Yk49 start pl/\YQi start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ Ybe start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs.
Theorem range_payload_for input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhrI eligible start(lower+1) ->range_payload_catalogs start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yhql input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yeiu input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(Yeix input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9u input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhnw input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(YewP input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:YgP b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YPv b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh8Z start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YYp start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tbb.
destruct(YYO input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yaf _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")YdE YpB=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yaf _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key YdE YpB=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjF,b)=(None,bret) ->lower+1<=clock bret -> (YgP b bo arr pl rows n bs ws b/\YkX b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->YgP b bo arr pl rows n bs ws bret/\YkX bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaM b YjF b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y6I input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YN _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YN _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YlK b Yja h ->evaluate(Ygk,h)=(None,hret) ->lower+1<=clock hret -> (YgP b bo arr pl rows n bs ws h/\YkX h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->YgP b bo arr pl rows n bs ws hret/\YkX hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yja h Ygk h).
{ change(reached(Seq Ygk Yhd)h Ygk h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y6I input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YN _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->lower+1<=clock init ->YgP b bo arr pl rows n bs ws init/\YkX init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhr1 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yewe b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yewb start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP b bo arr pl rows n bs ws init/\YkX init bs bo)by(intros init R;pose proof(JointAt init R(Yewb start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhqm start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YeT start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yae x ->lower+1<=clock x ->YgP b bo arr pl rows n bs ws x/\YkX x bs bo).
{ intros x Rx Tx.
exact(Yewd start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->YgP b bo arr pl rows n bs ws u ->YgP b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yewl start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yae pre ->lower+1+1<=clock pre ->YlW bo arr pl rows n bs(fun c=>c=ws)pre ->YkX pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhqq input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc&JB&Lk).
destruct(Ymg input ctxt s0 k b(lower+1)D U P Tb Rb)as(pl' &hdr' &bo' &count' &_&Nibble&Front&Payload&_).
unfold Ya in Pl,Payload;rewrite Pl in Payload;injection Payload as<-.
pose proof Cat as((_&_&PlBs&_) &_).
exists bo,arr,pl,rows,n,bs,ws,bo;split;[destruct(OriginBeaconDispatchWorld.beacon_payload_world input ctxt s0 k b(lower+1)pl D U P Rb Tb Pl)as(? & ? & ? &O);exact O|].
split;[exact Wc|split;[lia|split;[exact JB|split;[exact Nibble|split;[exact Front|lia]]]]].
Qed.
Theorem range_payload_package input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhq start(lower+1) ->range_payload_catalogs start(lower+1).
Proof.
intros D start U P Res.
refine(range_payload_for input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhS9 input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPg Yk2 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhgv input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhgc Yk2 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qdy2.
Module Qdy3.
Import Qg2 QtU QbN QC3 Qpy QcZ QY.
Import QaI Qxu.
Import Qbw QHu QaJ Qap Qac Qan Qai QaT Qah Qaw Qqs Qzg Qd7 Qxd Qb5 Qag Qb3 QUd QaX QaM QQ Qkf Qg6 QqE QbB QJ QN Qae Qby Qbb Qad Qvl QER QZ6 Qb3m QTx QU2 QcHN Qab Qdv QaE QbRY Qaj QcHr QQp Qaa QZ QU.
Import panSem.
Import QzZ Qaw Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qae QhN Qau Qas QaD Qb3.
Import SourceSemantics.
Import Qai QdZ Qan QY QU Qad.
Import panProps.
Import QGI Qah QkM QPu QVe.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QfZ QQ0 QblL Qbg4 Qdl QeA Qas QT QU Qan Qah QQ QbF Qai QJ Qab Qaj QcRP QlZ Qfb QoQ Qnu QY QN Qau QG QcTn Qag Qbd QaW Qaf QkF QiM Qat Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qaj.
Import asm.
Import panLang.
Import Qaf QU QiB QaW QaM QcZ Qd7 QaX QZ Qa2 Qa7 Qg6 Qad Qaj Qaa Qbe QQ QbB QbX.
Import Parameters.
Import lemmas.
Import QqE Qkf Qbb Qvl Qaa Qxu Qzg QgG Qb9 QcoO QcoN Qzq Qagy QDM QkS QTd QcoP QzA QdE7 Qdy2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
  Definition Ylmy(start s:S)(a:word 64):Prop:= (forall pl,Yk49 start pl ->w2n pl<=w2n a) /\ 88<=w2n a/\ (forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n a+24<=w2n bs).
Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64),Yk49 start pl/\ (Ybe start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\ (w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n log+YP<=w2n arr+128/\w2n arr+128<=floor) /\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\ w2n msg+176<=w2n packet/\ YEr mid bs tx log msg fence first(Yai base packet stop) /\ YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yai base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Origin&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Origin|].
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(YenU s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(Yho7 s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold YbC in*;now rewrite Gl|].
split;[apply(Yho2 s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yl in*;now rewrite Mem|].
split;[apply(YKr s t msg);[unfold Yl;now rewrite Mem|exact Loc]|].
exact(Yg43 s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
  Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->YfA YiI Y5Q YwV p=false ->reached QG.entry_call start p en ->Yg0 start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=Ypy(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry YiI creation_child_mark before_creation)(functions guestAst)=true/\ YfA YiI creation_child_mark before_creation QG.entry_call=true/\ YfA YiI creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start creation_body en ->Yg0 start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybef start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YFz deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\forall a,Ylmy start caller a ->memory mid a=memory caller a.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qaw.Yaa _ _ _ D)as B.
destruct(Yj1M start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YN _ _ C _ _ W)as Cw.
pose proof(Yas _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbeN _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YKb start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yl w msg 24=Word ptr)by(unfold Yl;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj1L w caller msg ptr Cw Mw(Y38 u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Origin&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:Yqk u msg).
{ apply(Ybed start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y38 u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YN5 w caller Yd9 hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yac hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YCm key(Reflected key In)w caller Yd9 hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yn in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbH _ _ _ _ At),(YbH _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yl u msg 24=Word(n2w 0)).
{ pose proof(Yj1N w caller msg Cw Mw RegionW Path)as Z;unfold Yl in*;now rewrite<-Mem. }
assert(Zero:Yl caller msg 24=Word(n2w 0)).
{ unfold Yl in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(YenC u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yak caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yen caller bs tx msg fence first(Yai base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(YdUo start w C W)as(d&Init&From).
pose proof(YN _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaf _ _ JK _ _ _ _ Codeq StableJ(reached_trans _ _ _ _ _ _ From Branch))), <-(proj2(Yaf _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiRq input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(reached_trans _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:Yg0 start deploy x).
{ destruct(range_below_output start w Ybk C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(Yho6 u caller(locals u)target bs tx msg fence first hp stop base(YN _ _ C _ _ At) (Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(YenT u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhoA u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhoB u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg43 u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
pose proof Regs as(? & ? & ? & ? &_&_&_&BX&XF&FM&_&_&Bkey&_).
destruct(Yj1R input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(Ylmy start caller)x mid val hp stop D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a(L&_);exact(L pl Origin))Incl ltac:(intros a(_&LowA&HiA);specialize(HiA bs Bkey);exists(n2w 88),(w2n bs+80-88);split;[apply Incl;left;left;right;right;right;right;right;auto|unfold YD;change(w2n(n2w 88:word 64))with 88;lia]) (conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhnx caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a(_&_&H);specialize(H bs Bkey);lia) (YgR caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact Keep].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[exact Origin|].
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
  Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\ QJ.entry_call b(strlit "account_deployable")YFz deploy ls rt/\ evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yx v=Yx mid.
Proof.
intros Map Site Msg;destruct(YeX _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(YpR++[seq_first;conditional_yes;binding_tail;seq_second])YhO en creation_call v)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YV7 en u p(YN _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start Yd9 u)by(exact(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Prefix))).
rewrite(proj2 Ysu)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Ysu)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YL5 c)in Bind.
change(child_run YL5 c creation_call z)in Guard.
destruct(Ymq _ _ _ _ _ _ _ _ b c YbWY(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YL5 in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YDO Yt7 panLang.Skip,_)=(None,_) |- _=>apply YbWX in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qca.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YFz p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->forall a,Ylmy start s a ->memory mid a=memory s a.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(Ypy(strlit "process_message"))YfG s creation_body en ->lower<=clock s ->forall a,Ylmy start en a ->memory s a=memory en a.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybef start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qca.entry_body s _ _ _ _ _(YN _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybef start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbeN _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbH _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YN _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data) (eq_trans(YbH _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Origin& (Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_&Bkey&_).
refine(Yj1T input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(Ylmy start en)en s packet stop D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg).
- intros a(L&_);exact(L pl Origin).
- intros a(_&LowA&HiA);specialize(HiA bs Bkey);exists(n2w 88),(w2n bs+80-88);split;[apply Incl;left;left;right;right;right;right;right;auto|unfold YD;change(w2n(n2w 88:word 64))with 88;lia].
- intros a(_&_&H);specialize(H bs Bkey);lia.
- intros a(_&_&H);specialize(H bs Bkey);lia.
Qed.
End Qdy3.
Module Qdy4.
Import Q3v.
Import Qg2 QtU Qbb QeT QbN Qg6 QHu QC3 Qpy QcZ QY.
Import Qxu Qbw QG5 Qac.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QiB QaM QcZ Qd7 QaX Qa2 Qa7 Qg6 Qbe QQ QbB QbX QqE Qkf Qbb Q3v Qxu QcoG.
Import Qa5 QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH Qbb Qaf QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY Qxu QAR QG5 Qbw Qd7 QcTJ Qac Qa2 QbB Qa5 QU QIT QeW QcoQ QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Import QAj QcyL Qxu QcoG Qg6 QaX.
Local Opaque evaluate Yi guestAst.
Import QGP QdxT Qdy3.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yae sys).
Hypothesis Sources:Ybef start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcT u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YQi start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")ptr ->Y1a s ptr.
Proof. intros T R N;exact(proj1(Yj1C start s ptr lower Map Sources(fun z=>Warm z ptr)T(YPj _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yae sys YhO wrapper) (NameWrap:Ya wrapper(strlit "msg")base).
Context(a:word 64) (Bound:w2n a+8<=w2n base+176) (Band:forall q u,reached Yae sys q u ->Ylmy start u a).
Definition low(s:S)msg:=msg=base/\memory s a=memory wrapper a.
Lemma route_low s ptr:lower<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlmF _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")msg ->Y1a s msg/\low s msg) ->reached Yae sys(Ysd(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Yl1L start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YPO _ _ _ _ _ Steps)as Earlier.
change(follows_route(YpR++[seq_first;conditional_no])YhO entry(Ysd(strlit "process_message"))last)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YN _ _(proj1 M)_ _ R)as C.
destruct(YV7 entry u p C Prefix)as(Slot& ->);apply YbSl in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Yqk entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd6d entry u _ msg C Reg Prefix a ltac:(rewrite(proj1 Gas);exact Bound))as Keep.
unfold low in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last -> (forall s m,clock last<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")m ->Y1a s m) ->reached Yae sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yae sys YhO en/\Ya en(strlit "msg")msg/\memory last a=memory en a.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Yl1L start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YPj _ _ Top _ _ At0)as At.
pose proof(YPO _ _ _ _ _ Steps)as Earlier.
change(follows_route(YpR++[seq_first;conditional_yes;binding_tail;seq_second])YhO en creation_call last)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YV7 en u p(YN _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start Yd9 u)by(exact(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Prefix))).
rewrite(proj2 Ysu)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Ysu)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YN _ _(proj1 Map)_ _ Inside)|rewrite(YbH _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YL5 c)in Bind.
change(child_run YL5 c creation_call z)in Guard.
destruct(Ymq _ _ _ _ _ _ _ _ b c YbWY(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YL5 in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YDO Yt7 panLang.Skip,_)=(None,_) |- _=>apply YbWX in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:Yqk en msg)by(exists hp,fp,sp;auto).
pose proof(route_low en msg ltac:(lia)At0 Me)as Gas.
pose proof(Yd6d en b _ msg(YN _ _(proj1 Map)_ _ At)Reg Prefix a ltac:(rewrite(proj1 Gas);exact Bound))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
specialize(Keep a(Band _ _(reached_trans _ _ _ _ _ _ At0(YdD _ _ _ _ _ Prefix)))).
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yae sys YfG s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yae sys creation_body en/\Ya en(strlit "msg")msg/\memory s a=memory en a.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Yl1L start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YPj _ _ Top _ _ R0)as R.
pose proof(YPO _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YN _ _(proj1 Map)_ _ R)|rewrite(YbH _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(YnB _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtS _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj1Z _ _ _ Path)Time a(Band _ _ R0))as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
exact Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yae sys Ycq s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Yl1M start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Yl1M start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Transfer).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:memory en a=memory v a)by(now rewrite(f_equal fst State:memory en=memory v)).
unfold low in*;now rewrite Cell,Cell2,Transfer.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End Qdy4.
Module Qdy5.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QLd Qb8 QT Qcb Qai QJ QeF QY QN QG QkP.
Import words.
Import QaiF QkP Qby QaH Qaz QaU Qai.
Import QN QT QJ Qaf QaM Qdc QbU QU ProtectedGlobal.
Import QG QaY QQ QY QgW QaX Qac Qah QaT Qaw Qan QeV QhI QaI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qcb Qat QfS Qa9 QbX QtT QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Qcb Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL Qas Qcb QeF Qat Qaz Qby QcC QcD Qai QN QT QJ QU QG QQ QY QaX Qac Qah QaT Qaw Qan Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qaz QaU QaI QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QY QN Qby.
Import Base.
Import Qaw Qas Qan QaM Qgk Qaf QfF Qat Qaz QU QaU Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QLd QO9 QkP QdK QLe.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QcF QcC Qcfd Qcfc Qcfb QcfT Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Qev QpH Qas Qcb QeF Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF QbU Q4c Q0O QnZ QdZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcD QTY.
Import Qx4 Qwz QiB.
Import QmD.
Import Qaz.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import QsO Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qan Qah Qaw Qlc QCF Quj QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qaf QG2 QHj QG Qd5 Qb8 QaH QT QU Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai QaU Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7 QaY.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq QfY Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import QbU Qai Qow QOD Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qan.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh Qbh1 QbF Qup QcQM Q5F QcQk QcQN Qaz QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaY QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qaf Qa3 QaP Qab QU.
Import Qap FrameIterationWork.
Import QY QeG Qcs Qjc QcG Qby QaU Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import QbU Qdc QLM QhA QaI QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS Qaz QLA QFD QdO QEC QMa QaM QgW QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qan Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QcF.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Qaw.
Import Q7l QaU QbRy Qac Qah QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb Qaf QaMp QAJ QQ QCJ Qcs QzL QaY QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv Qai QY QN QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qaf Qng QaI Qaz QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qiq Qkh Qab Qac QfW Qfp Ql5 Qan QfY Qa2 Qbp QaP Qjv Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QsO Qgr QmN QS7.
Import QcXW.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qn4 Qoz QcQK QcRB QgQ Qbu Qa2 Qrs Q1a Qlj QnZ QcSW Q0O Qne QdZ Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG QLe Q4Z.
Import QbYN QcCt Qc3z QSB Q9n QcII Qaz QkP Qh5 QTY Qcpj Q5m QSa Qcpk.
Import QbU QeN Qef QaM Qdc ProtectedGlobal QgW QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QaY Qah Qaw.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qp1 QbY Qac QaI QaU QeV QeP QdO Qab QdK Qe8 Qd5 Qlf QaQ QT QU Qcb Qan QlG QQ Qaf QJ QN QED Qat QiN Qas QG QY QqB Qai QaT QH7 Qtp Qt5 QNq QcC QcF QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U QeF QcD Qa9 Qqh QQb QpH Qev QaH QxA QXq QPz QcqK Qsj QcJ QdDq QdDt QdDu QdE4.
Import QdDt.TopKept QdDu.TopOpusRangeRequestReturn.
Import QbYN QcCt Qc3z QH7 Q9n QLe Qd5 Qc43 Qcpj Q5m QO9 QcD QpH QcF QcC QaY QaU Q4c Qc38 QaCw QbU Qaw QkP Qcb.
Import QdDt QdEL QdEO QdEB Qdvx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem beacon_low_words_hold input ctxt s0 k high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->beacon_low_words start(high+1).
Proof.
intros D start U0 P0 Seeds b sys rv fin cell Rb Wn Entry Site Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call E0 Time A0;exact(U0 p st f args bd ls sh Full R Call E0 ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Site)as Root.
assert(Tsys:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)).
assert(Tb:high+1<=clock b)by exact(N.le_trans _ _ _ Tsys(Yas _ _ _ _ Site)).
destruct(Yhnq input ctxt s0 k b sys(high+1)D Rb Site Tsys U P)as(bo&arr&pl&rows&n&bs&ws&Ws&Pl&Sw&Low&Cat).
rewrite Wn in Ws;injection Ws as<-.
destruct(YhSN input ctxt s0 k b sys(high+1)bo arr pl rows n bs cell D Rb Pl Root Entry Tsys U P Cat Sw Low)as(_&Frame&_).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yx6 b sys bo arr pl rows n bs cell Mb Frame Cat)as Prior.
pose proof(proj1(proj1 Prior))as Bs.
assert(Gs:globals sys=globals b)by exact(f_equal(fun st:state 64 HostMemory.HostMemory=>globals st)Frame).
assert(Ready:system_entry_ready start sys).
{ destruct(Yj6d input ctxt s0 k sys(high+1)D U P Root Tsys)as(b1&first&B1&F1&Fr1&Rd&_).
pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
destruct Rd as(bo1&arr1&pl1&rows1&n1&bs1&c1&Cat1&Ent1&Key1&Fit1&Same1).
assert(Eq:Yj sys=Yj first)by exact(eq_trans Frame(eq_sym Fr1)).
exists bo1,arr1,pl1,rows1,n1,bs1,c1.
split;[exact(Yx6 first sys bo1 arr1 pl1 rows1 n1 bs1 c1(path_mapped _ _ _ _ Mb F1)Eq Cat1)|].
split;[|exact(conj Key1(conj Fit1 Same1))].
change(YdM start(Yj sys)bs1 arr1);rewrite Eq;exact Ent1. }
destruct(Yj6p input ctxt s0 k b sys(high+1)D U P Rb Site Frame Tsys Ready)as(_&Seed&Index).
pose proof(Index bs Bs)as Link.
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct Ready as(bo1&arr1&pl1&rows1&n1&bs1&c1&Cat1&_&Key1&_).
pose proof(proj1(proj1 Cat1))as Bs1;rewrite Bs in Bs1;injection Bs1 as<-;exact Key1. }
assert(Bsb:FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))by exact(proj1(proj1 Cat)).
assert(Cache:YdM start sys bs arr).
{ change(YdM start(Yj sys)bs arr);rewrite Frame.
exact(YiqZ input ctxt s0 k b sys(high+1)bs arr D U P Rb Site Tsys Bsb). }
pose proof(first_launch_operand input ctxt s0 k b sys(high+1)D U P Rb Site Frame Tsys)as Miss.
destruct(QLd.placed_cache_at_beacon input ctxt s0 k sys(high+1)D Root Tsys U P)as(b0&hp&w0&bs0&bo0&item&At0&_&H&_&Bs0&Early&_&Held&_).
pose proof(YeT start b b0(proj1 M)Rb At0)as<-.
rewrite Bsb in Bs0;injection Bs0 as<-.
pose proof Held as(W0& (_&Ptr0) &_&Above&R0).
rewrite Wn in W0;injection W0 as<-.
assert(Live:forall w q,Yay sys w q ->q=item).
{ intros w q L;change(Yay(Yj sys)w q)in L;rewrite Frame in L;change(Yay b w q)in L.
destruct L as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
rewrite Wn in W;injection W as<-.
refine(Yba b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
rewrite Ptr0 in Ptr;now injection Ptr. }
destruct(Yk4H input ctxt s0 k b sys(high+1)D U P Rb Site Tsys)as(w1&bs1&_&_&W1&Bs1&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Bsb in Bs1;injection Bs1 as<-.
set(top:=w2n cell+40).
assert(TopBs:top<=w2n bs)by(unfold top;lia).
assert(TopSys:Yk3l sys top)by(intros w q L;rewrite(Live w q L);unfold top;lia).
assert(TopWs:forall w,FLOOKUP(globals sys)(strlit "ws")=Some(ValWord w) ->top<=w2n w+40).
{ intros w Now;rewrite Gs,Wn in Now;injection Now as<-;unfold top;lia. }
assert(Order:forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q).
{ intros key _ w q L c len Seg;rewrite(Live w q L)in Seg;left;exact(Early c len Seg). }
pose proof(first_top_words input ctxt s0 k b sys fin high bs pl rows n bo arr cell rv top D Rb Pl Site U0 P0 Cut Run TopBs TopSys Prior Cache KeyLo Low Miss Seeds Link Seed Order)as Kept.
destruct(YYp start b(high+1)M(Yaa _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&_).
destruct(YYO input ctxt s0 k(high+1)D U P before Rbefore ltac:(pose proof(Yas _ _ _ _ ToB);lia))as(be&hpe&Be&_).
rewrite Be in BeB.
pose proof(YhS9 input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB)as Room.
pose proof(YgPg Yk2 sys input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB Entry Root)as Band.
destruct(first_join_words top input ctxt s0 k b sys fin(high+1)bs pl rows n bo arr cell(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhgc Yk2 sys j input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB Entry Root)TopBs TopWs)as(_&_& (_&Join&_& (en&mark&Seen&Inc&Words)) &_).
pose proof(YN _ _(proj1 M)_ _ Root)as Csys.
assert(After:forall e,reached sysbody sys Yec e ->forall a,w2n YG<=w2n a ->Ybe start a ->w2n a+24<=top ->memory fin a=memory e a).
{ destruct Join as(e1&m1&last&packet&tx&log&buf&dir&floor&msg&fence&tab&stop&Seen1&Out&Inc1&Mark&Exit&Geo&_&Pk&_).
pose proof(YCf sys e1 en Csys Seen1 Seen)as ->.
rewrite Inc in Inc1;injection Inc1 as<-.
intros e At a Sa Na Fa.
pose proof(YCf sys e en Csys At Seen)as ->.
assert(Visit:reached sysbody sys Yn5 mark)by(eapply reached_child;[exact Seen|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yil _ _ _ _ Inc);exact Out).
assert(Ends:high+1<=clock last).
{ pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Mark in T;cbn[snd]in T;exact(N.le_trans _ _ _ Cut T). }
refine(eq_trans(f_equal(fun st:state 64 HostMemory.HostMemory=>memory st a)Exit:memory fin a=memory last a)_).
refine(eq_trans _(Words a(or_intror(conj Fa(conj Sa Na))))).
refine(YhQK start mark last(high+1)packet a rv M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Visit)OutM _ Ends Mark).
pose proof Prior as(_& (_&_&_&_&_&_&_&_&_&_&_&_&_&BoArr&_) &_);lia. }
intros a(Spot&_)Aw.
refine(eq_trans _(f_equal(fun st:state 64 HostMemory.HostMemory=>memory st a)Frame:memory sys a=memory b a)).
refine(low_system_return_passes_addresses input ctxt s0 k b sys fin(high+1)bs pl rows n bo arr cell rv top D Rb Pl Root Site U P Cut Run Prior KeyLo Kept(ex_intro _ en Seen)After a Spot ltac:(unfold top;lia)ltac:(unfold top in TopBs;lia)).
Qed.
End Qdy5.
Module Qdy6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qaw QaI Qai Qab QQ QG QN QT Qac QeP QlO QvG QvP Qb8 QgC Qqw Qh5 QxA Qa9 Qat QaT Q3p QCB Q38.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah Qe0 QJ SiteTracker QG QQ QN QT QY Qaw Qai.
Import QbY Qak Qac Qdc QgI QaM Qab QY6 QaQ Q0N Q0Y QkC.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QbF Qby Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3 Q6r Q6G Q5R QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QkP Qd5 Q1L QDo Qcsk Qtp Qr1 Qc4 QlG Qvy.
Import alist.
Import QeT QaA Qdi QdK Qe8 Qq9 QNp QTd QMn QnE.
Import words alignment.
Import QdO Qah Qai QQ QG QN QJ QY QaT Qat Qas Qab Qac QaQ Qaw QT QaI.
Import QaM ProtectedGlobal Qak QFu.
Import QkC QET Qh5 QeP QoN Qc4 QbY QbL.
Import extra.
Import SiteTracker QbX.
Import Qb34 Qr5 Qaw Qah QaI QdK Qp1 QlG QtR QAV QeV Qab Qh5 QaM Qas QG QN QT QJ QQ Qac QY.
Import QET Qak Qdi Qai QoN QbY Qc4 QaA QbL Qcsn Qcsl Qcss Qq2 Qcsr QyK.
Import QctO Qct7 QFH Q8W QTC Qxs Qct9 QDo QBc QX8 QBb QmO QlT Qct5 QaX QctP QyK.
Import QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v QTC Q1r QFH QcvM QyK Q0s.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qaw Qah QaI QQ Qai QJ QnE Qqw QY QN QG Qak Qac Qcsl QvG QDo Qcsn QyK QFH QX8 Qct7 QTC Qxs Q0s.
Import FunctionalExtensionality PropExtensionality.
Import Q8W Qct5 Qct8 Qct6 Qct9 QFH Qct7 QDo QctP QctO QmO QlT QcvN Qq2.
Import Qcsy Qcss QHx QzJ QbL QaI QY.
Import Lia.
Import Ast HostMemory.
Import QcJ QDo Qct6 QFH QX8 Qxs Q8W QcvP QcvQ QCD Qtp QlG Qqh Qc4 Qr1.
Import QvP Qh5 QyK.
Import QbF QUY.
Import Qsj QH1 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QoN QGg QFF QnE Qvy.
Import QqH Qqw.
Import QVg QA2 QcsJ Q7S QcsE QcsH Qcrt QW3 Qcrr QDX QGs QQk Qcs4 Qcs3 QSB Qcsy Qcss QcvN QcvO Qhv QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QaiF QkP Qby QaH Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QG QaA Qak QQ QY Qdi QgW QaX Qac Qah QaT Qaw QeV QhI QaI Qi7 QiW QeT QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qat QfS Qa9 QbX Qq9 QtT QfF Qgk Qap.
Import Qee QbM QaQ Qas Qt5.
Import SiteTracker.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL.
Import QaT.
Import QtT.
Import QbX QaX.
Import Qc4 Qq9 QaI QNI QYN Qb1F Qaw Qas QaM Qgk QfF Qat Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QkP QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QbL QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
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
Import QsO Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qah Qaw Qlc QCF Quj QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG Qd5 Qb8 QaH QT QaA Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7 Qvr.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qha QhA Qkb Qdi QzZ Qah Qaw QfF QUk QgM QbX Qq9 Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab QaA Qak.
Import Qap FrameIterationWork.
Import QY QeG Qcs Qjc QcG Qby Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj Qc4 QfS QLA QFD QdO QEC QMa QaM Qdi QgW QeV QhI Qi7 QiW QeT QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Qaw.
Import Q7l QbRy Qac Qah.
Import QPP QQh Qow Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj QaA Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak QaA Qpd Qgs QaI QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh Qab Qac QfW Qfp Ql5 Qa2 Qbp QaP Qjv Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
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
Import QsO Qgr Qsm Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q4Z Q7Y.
Import QcII QoN Qqw QkP Qh5 QbL QUh Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QgW QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah Qaw.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qak Qac QQ QN QT QJ QaI QeV QeP QdO Qab QaA Qdi QdK QaQ QED Qat QiN Qas QG QY Qai QaT Qtp Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QxA QXq QPz QcqK Qsj Qq2 Q7r Qhv QSB QTd Qvy Qe8 QMn Qd5 QnE QNp Qc4 QbY Qp1 QlG QeT QSa.
Import QQb QcqP QxA Qh5 QcqL QcqM.
Import Qc4 QAV QtR QY9 QcqI QcvS QcvU Qctd QcJ QdDs QdDt QdDu.
Import Qcpy Qq5 QcvM QPz QcqK.
Import Qa9 QaT Qat QdE8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN ProtectedGlobal.
Import Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import QTi Qyj Qsj QSa QkP QdDo Qab Qcsy Qcss QcvN QcvO Qhv QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QdEJ QdEP QG2 QHj QbL Qdvx Qdy5 QdGi QdGk.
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
Hypothesis Seeds:YbI start high.
  Theorem loop_code_seed init0:reached root start(Seq Yeb Yfs)init0 ->lower<=clock init0 ->exists b bo arr pl rows n bs cell,reached root start YaM b/\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ beacon_entered b lower/\ YHx start bo arr pl rows n bs cell/\ w2n cell+24<=w2n bs/\ low_count start b init0 bo arr pl rows n bs cell.
Proof.
intros Seen Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycd _ _ _ U0 P0)as(U&P).
pose proof(Yaa _ _ _ D)as B.
destruct(YLH start init0 M Seen)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(YtS _ _ _ _ _ b init0 systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(caller_path Yk8(Seq Yeb Yfs)init0(Seq YjF Yof)b)in Way.
destruct(YvU Yk8 _ init0 b YjF Yof eq_refl Way)as(bret&Beacon&Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(ProofBatch0142.QTi.open_binding Yk8 _ init0 bret(strlit "lasth")One Ycu7(Seq YCB Yja)eq_refl Next)as(val1&Arg&Valid&More).
destruct(YvU Yk8 _ init0 _ YCB Yja eq_refl More)as(h&Hash&History).
change(caller_path Yk8(Seq Yeb Yfs)init0(Seq Ygk Yhd)h)in History.
destruct(YvU Yk8 _ init0 h Ygk Yhd eq_refl History)as(t&Run&Tail).
assert(Rb:reached YlK b Yof bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Bh:reached YlK b Yja h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
pose proof(reached_trans _ _ _ _ _ _ At Bh)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
assert(Cut0:clock init0<=clock t)by(exact(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
destruct history_call_is_system as(args&Args).
assert(Rc:reached QG.entry_call start Ygk h).
{ eapply reached_child;[exact Rh|];change Yja with(Seq Ygk Yhd);apply seq_left_run. }
destruct(YSJ start h M Rc)as(b1&ret&B1&BeaconRun&_&FrameH&Th&_).
pose proof(YeT start b b1(proj1 M)At B1)as<-.
assert(Origin:QUh.history_cache_origin b h args).
{ split;[exact Bh|split;[exact Args|exists ret;exact(conj BeaconRun(conj Th FrameH))]]. }
pose proof Run as Run1;rewrite Args in Run1.
destruct(YbP _ _ _ _ _ Run1 Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&Tick& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mh)Fn Look)as Eq;subst pc.
set(sys:=set_locals ls(dec_clock h))in*.
assert(Entry:Yvc args h sys)by(exists vs,sysbody,ls,rt;exact(conj Vals(conj Look eq_refl))).
assert(Rsys:reached QG.entry_call start sysbody sys).
{ eapply reached_child;[exact Rc|];rewrite Args;apply called_run with(rt:=rt);exists vs;split;[exact Vals|split;[exact Look|exact(YkD _ _ _ _ Run1)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
change(clock init0<=clock mid)in Cut0.
assert(Fuel:clock h<>0)by exact(YkD _ _ _ _ Run1).
destruct(history_entry_low input ctxt s0 k high D U0 P0 Seeds(beacon_low_words_hold input ctxt s0 k high D U0 P0 Seeds)b h args ls rt vs At Origin Rh Vals Look Fuel rv mid Body ltac:(lia))as(_&Entered&bo&arr&pl&rows&n&bs&cell& (Pl&Places&Sponge&Cat) &Ws&Bs&_&Cm).
pose proof Places as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(CellBs:w2n cell+24<=w2n bs)by(destruct(Qdvx.witness_room input ctxt s0 k high D U0 P0 b cell bs At Ws Bs Entered)as(Room&_);lia).
assert(Mm:mapped mid)by exact(YI _ _ _ _ Body(path_mapped _ _ _ _ M Rsys)).
pose proof(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo mid(set_locals(locals h)mid)Mm eq_refl Cm)as Ct.
assert(Same:forall u v,mapped u/\low_count start b u bo arr pl rows n bs cell ->Yj v=Yj u ->mapped v/\low_count start b v bo arr pl rows n bs cell).
{ intros u v(Mu&Cu)E;split;[change(mapped(Yj v));now rewrite E|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo u v Mu E Cu)]. }
set(inv:=fun u:state 64 HostMemory.HostMemory=>mapped u/\low_count start b u bo arr pl rows n bs cell).
assert(Rt:reached QG.entry_call start Yhd(set_locals(locals h)mid)).
{ eapply reached_child;[exact Rh|];change Yja with(Seq Ygk Yhd);apply seq_right_run;exact Run. }
assert(First:inv init0).
{ pose proof(path_mapped _ _ _ _ M Rt)as Mt.
destruct(YvU Yk8 _ init0 _ panLang.Skip _ eq_refl Tail)as(u0&Sk&Tail1).
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(R1:reached QG.entry_call start(Seq fresh_tx_call(Seq YpM YtN))(set_locals(locals h)mid)).
{ eapply reached_child;[exact Rt|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(YvU Yk8 _ init0 _ fresh_tx_call(Seq YpM YtN)eq_refl Tail1)as(v&Fresh&Tail2).
assert(FreshAt:reached QG.entry_call start fresh_tx_call(set_locals(locals h)mid))by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail2))as Tv.
pose proof(low_count_fresh start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M B U P _ v ltac:(lia)FreshAt Fresh Ct)as Cv.
assert(R2:reached QG.entry_call start(Seq YpM YtN)v)by(eapply reached_child;[exact R1|apply seq_right_run;exact Fresh]).
pose proof(path_mapped _ _ _ _ M R2)as Mv.
destruct(YvU Yk8 _ init0 v YpM YtN eq_refl Tail2)as(w&Anc&Tail3).
pose proof(low_count_ancestor start bo arr pl rows n bs cell b CellBs BoLo KeyLo v w Mv Anc Cv)as Cw.
pose proof(YI _ _ _ _ Anc Mv)as Mw.
change(YtN)with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yeb Yfs)))in Tail3.
destruct(ProofBatch0142.QTi.open_binding Yk8 _ init0 w _ _ _ _ eq_refl Tail3)as(v1&_&_&Tail4).
destruct(ProofBatch0142.QTi.open_binding Yk8 _ init0 _ _ _ _ _ eq_refl Tail4)as(v2&_&_&Tail5).
assert(E:init0=set_var(strlit "i")v2(set_var(strlit "ptxs")v1 w)).
{ inversion Tail5;subst;first[reflexivity|match goal with H:Yk8 _=false|- _=>vm_compute in H;discriminate H end]. }
exact(Same w init0(conj Mw Cw)(f_equal Yj E)). }
exists b,bo,arr,pl,rows,n,bs,cell;exact(conj At(conj Ws(conj Bs(conj Entered(conj(conj Places(ex_intro _ b(conj At Cat)))(conj CellBs(proj2 First))))))).
Qed.
End Loop.
End Qdy6.
Module Qdy7.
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
Import Qat QJ QT QG QaX Qab Qa9 QZ Qan.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT QaoR Qai QJ Qat QG.
Import lemmas.
Import Qbo7 Qbo9 QbY Qb8 QT QfS Qai QJ Qat QG QaoR QdE6 QdE7.
Open Scope N_scope.
Import QdEB Qdds QdeT QdeW.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdeX Qdvx QdeV Qaa.
Theorem code_after_beacon input ctxt s0 k b sys lower(t:state 64 HostMemory.HostMemory)cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b body sys ->lower<=clock sys ->memaddrs t=memaddrs b ->be t=be b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals b)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals b)(strlit "bs") ->Qdvx.low_kept start cell b t ->code_db start t.
Proof.
intros D start U P Rb First Time Dom Byte Cell W B Keep.
destruct(YlMW input ctxt s0 k b sys lower D U P Rb First Time)as(ws&bs&lo&hi& (rows&CI) &Ws&Bs&Room&_&Hi&Here&_&Spot&_).
rewrite Ws in Cell;injection Cell as<-.
assert(Next:YlMQ t ws hi rows).
{ apply(YlMT b t ws hi rows CI Dom Byte).
- unfold Yl;apply Keep;[apply Spot|];rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
- intros a L H;apply Keep;[exact(Spot a L)|lia]. }
destruct Next as(tab&keys&nodes&order&cap&Link&Low&Gap&Top&Index).
exists ws,bs,tab,keys,nodes,order,cap,rows.
split;[now rewrite W|split;[now rewrite B|split;[exact Link|split;[lia|]]]].
split;[exact(proj1(Spot tab Low))|split;[|exact(conj Top(conj Gap Index))]].
assert(88<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
End Qdy7.
Module Qdy8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QlY QJ Qaw QaI Qai Qab QQ QG QN QT Qac QeP QlO QvG QvP Qb8 QgC Qh5 QxA Qa9 Qat QaT Q3p QCB Q38.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah Qe0 QJ SiteTracker QG QQ QN QT Qaw Qai.
Import QbW QbY Qak Qac Qdc QgI QaM Qab QY6 QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qbk.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QbF Qby Q26 QTg Qnu Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3 Q6r Q6G Q5R QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH Qd5 Q1L QDo Qcsk Qtp Qr1 QlG QLC.
Import alist.
Import QdK Qe8 QnE.
Import words alignment.
Import QdO Qah Qai QQ QG QN QJ QaT Qat Qas Qab Qac QaQ Qaw Qbk QT QaI.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 QeP QbY QlY QbL.
Import extra.
Import SiteTracker QbX.
Import Qb34 Qr5 Qaw Qah QaI QdK Qp1 QlG QtR QAV QeV Qab Qh5 QaM Qas QG QN QT QJ QQ Qac.
Import QET Qak Qai QbY QlY QbL Qcsn Qcsl Qcss Qq2 Qcsr QyK.
Import QctO Qct7 QFH Q8W QTC Qxs Qct9 QDo QBc QX8 QBb QmO QlT Qct5 QaX QctP QyK.
Import QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v QTC Q1r QFH QcvM QyK Q0s.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qaw Qah QaI QQ Qai QJ QnE QN QG Qak Qac Qcsl QvG QDo Qcsn QyK QFH QX8 Qct7 QTC Qxs Q0s.
Import FunctionalExtensionality PropExtensionality.
Import Q8W Qct5 Qct8 Qct6 Qct9 QFH Qct7 QDo QctP QctO QmO QlT QcvN Qq2.
Import Qcsy Qcss QHx QzJ QbL QaI.
Import Lia.
Import Ast HostMemory.
Import QcJ QDo Qct6 QFH QX8 Qxs Q8W QcvP QcvQ QCD Qtp QlG Qqh Qr1.
Import QvP Qh5 QyK.
Import QbF QUY.
Import Qsj QH1 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QGg QFF QnE.
Import QqH.
Import QVg QA2 QcsJ Q7S QcsE QcsH Qcrt QW3 Qcrr QDX QGs QQk Qcs4 Qcs3 QSB Qcsy Qcss QcvN QcvO Qhv QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QaiF Qby QaH Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QG QbW Qak QQ QgW QaX Qac Qah QaT Qaw QeV QhI QaI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qat QfS Qa9 QbX QtT QfF Qgk Qbk Qap.
Import Qee QbM QaQ Qas Qt5.
Import SiteTracker.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL.
Import QaT.
Import QtT.
Import QbX QaX.
Import QaI QNI Qb1F Qaw Qas Qbk QaM Qgk QfF Qat Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QN QG.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QbL QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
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
Import QsO Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qbk Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qah Qaw Qlc QCF Quj QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QbW QG2 QHj QG Qd5 Qb8 QaH QT Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qai Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo Quw.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab Qak.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK Qac Qbk.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QgV QbW QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QgW QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Qaw.
Import Q7l Qbk QbRy Qac Qah.
Import QPP QQh Qow Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QN Qgs QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak Qpd Qgs QaI QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab Qac QfW Qfp Ql5 Qa2 Qbp QaP Qjv Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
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
Import QsO Qgr Qsm Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q4Z Q7Y.
Import QcII Qh5 QbL Qcpk.
Import QeN Qef Qy0 QaM Qdc ProtectedGlobal QbW QgW QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah Qaw.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qak Qac QQ QN QT QJ QaI QeV QeP QdO Qab QdK QaQ QED Qat QiN Qas QG Qai QaT Qtp Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QxA QXq QPz QcqK Qsj Qq2 Q7r Qhv QSB QLC Qe8 Qd5 QnE QbY Qp1 QlG QSa.
Import QQb QcqP QxA Qh5 QcqL QcqM.
Import QlY QAV QtR QY9 QcqI QcvS QcvU Qctd QcJ QdDs QdDt QdDu.
Import Qcpy Qq5 QcvM QPz QcqK.
Import Qa9 QaT Qat QdE8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN ProtectedGlobal.
Import Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import Qyj Qsj QSa QdDo Qab Qcsy Qcss QcvN QcvO Qhv QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QdEJ QdEP QbW QG2 QHj QbL Qdvx Qdy5 QdGi QdGk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbY QlY QaX QnE QPM QP4 QaP QbW Qab QaI QLC QEQ Qdds Qdy6 Qdy7 Quw Qdvx.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbI start high.
Hypothesis Txs:Yfe start lower.
Hypothesis TxLow:Qdvx.transaction_low_words start lower.
Theorem transaction_code_db en:reached root start Yae en ->lower<=clock en ->code_db start en.
Proof.
intros Root Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycd _ _ _ U0 P0)as(U&P).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcpN start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u)by(inversion Called;subst;reflexivity).
pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yefh start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(Y1U _ _ _ Hist)as Loop0.
pose proof(Yas _ _ _ _ Loop0)as Tinit.
destruct(loop_code_seed input ctxt s0 k high D U0 P0 Seeds init R ltac:(lia))as(b&bo&arr&pl&rows&n&bs&cell&Rb&Ws&Bs& (sys&First&TimeSys) &Places&CellBs&SeedCount).
pose proof(proj1 Places)as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
set(I:=fun u:S=>mapped u/\ Qdvx.low_count start b u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yj v=Yj u ->I u ->I v).
{ intros a v Eq(Mu&CountA);split;[change(mapped(Yj v));now rewrite Eq|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo a v Mu Eq CountA)]. }
assert(Decode:forall a v ret,reached root start Yln a ->evaluate(Yln,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros a v ret Rd Eval Tv(Mu&CountA);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M Base U P a v ret Tv Rd Eval CountA)]. }
assert(Body:forall a v ret,reached root start Yae a ->evaluate(Yae,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros e t v Re Eval Tv(Me&Ce&L);split;[exact(YI _ _ _ _ Eval Me)|split;[exact(Txs bo arr pl rows n bs cell e t v Places Re Eval Tv Ce)|exact(Qdvx.low_kept_trans start b e t cell L(TxLow bo arr pl rows n bs cell e t v Places Re Eval Tv Ce))]]. }
pose proof(Yefi start lower I Frame Decode Body init head j M R Hist T(conj(path_mapped _ _ _ _ M R)SeedCount))as Ih.
assert(Rd:reached QG.entry_call start Yln(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
destruct(Frame last en(eq_trans Fen Fu)Iz)as(Men&State&Keep).
destruct(YvL input ctxt s0 k lower en bo arr pl rows n bs cell D U P(proj1 Places)Root Cut State)as((_&WsEn) &_).
pose proof State as(((CatS&_) &_) &_).
refine(code_after_beacon input ctxt s0 k b sys lower en cell D U P Rb First TimeSys _ _ Ws _ _ Keep).
- exact(eq_trans(proj2 Men)(eq_sym(proj2(path_mapped _ _ _ _ M Rb)))).
- exact(eq_trans(Quw.reached_byte_order _ _ _ _ Root)(eq_sym(Quw.reached_byte_order _ _ _ _ Rb))).
- now rewrite WsEn,Ws.
- rewrite Bs;exact(proj1(proj1 CatS)).
Qed.
End Loop.
End Qdy8.
Module Qdy9.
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
Import QT QN Qa7 Qa3C Qa3D.
Open Scope N_scope.
Import QJ QaM Qak QbY QG.
Local Opaque evaluate Yi.
Import Parameters.
Import Qcl QcR Qej Qaw Qcy Qb6.
Import GasLimit.
Import QbL Qdvs QPM.
Local Abbreviation machine:= (state 64 HostMemory.HostMemory).
Import Qdvu QaI Qdds Qdy8 Qdvy.
Theorem transaction_code_covered:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start Yae en ->2<=clock en ->code_db start en).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(Ycn input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(Yei input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa _ M Base(Yfb _(proj1 M)Pairs))as[U P].
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
intros start en Site Time.
pose proof(Yas _ _ _ _ Site)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
exact(transaction_code_db input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdvy.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Site Time).
Qed.
End Qdy9.
Module QdyA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QlY QJ Qaw QaI Qai Qab QQ QG QN QT Qac Qag QeP QlO QvG QvP Qb8 QgC Qau Qcb Qh5 QxA Qa9 Qat QaT Q3p QCB Q38.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah Qe0 QJ SiteTracker QG QQ QN QT QY Qaw Qai Qcy Qb6.
Import QbW Qag QbY Qak Qac Qdc QgI QaM Qab QY6 QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qbk Qcb.
Import HostMemory.
Import Qag Q2Y Q4k Qau Qat QCB QDX Q37.
Import Qas QJs QbF Qby Q26 QTg Qnu Q5J Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3 Q6r Q6G Q5R QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QkP Qd5 Q1L QDo Qcsk Qa5 Qtp Qr1 QlG QLC.
Import alist.
Import QdK Qe8 QnE.
Import words alignment.
Import QdO Qah Qai QQ QG QN QJ QY QaT Qat Qau Qas Qab Qac QaQ Qaw Qbk QT QaI.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 QeP QbY QlY Qcb Qag QbL.
Import extra.
Import SiteTracker QbX.
Import Qag Qb34 Qr5 Qaw Qah QaI QdK Qp1 QlG QtR QAV QeV Qab Qh5 QaM Qa5 Qas QG QN QT QJ QQ Qac QY.
Import QET Qak Qcb Qai QbY QlY QbL Qcsn Qcsl Qcss Qq2 Qcsr QyK QpQ.
Import QctO Qct7 QFH Q8W QTC Qxs Qct9 QDo QBc QX8 QBb QmO QlT Qct5 QaX QctP QpQ Qau QyK.
Import QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v QTC Q1r QFH QcvM QyK Q0s.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qag Qaw Qah QaI QQ Qai QJ QnE QY QN QG Qak Qac Qcsl QvG QDo Qcsn QyK QFH QX8 Qct7 QTC Qxs Q0s.
Import FunctionalExtensionality PropExtensionality.
Import Q8W Qct5 Qct8 Qct6 Qct9 QFH Qct7 QDo QctP QctO QmO QlT QcvN Qq2.
Import Qcsy Qcss QHx QzJ QbL QaI QY Q9Q.
Import Lia.
Import Ast HostMemory.
Import QcJ QDo Qct6 QFH QX8 Qxs Q8W QcvP QcvQ QCD Qtp QlG Qqh Qr1.
Import QvP Qh5 QyK.
Import QbF QUY.
Import Qsj QH1 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QGg QFF QnE.
Import QqH.
Import QVg QA2 QcsJ Q7S QcsE QcsH Qcrt QW3 Qcrr QDX QcqS QGs QQk Qcs4 Qcs3 QPI QSB Qcsy Qcss QcvN QcvO QpQ Qhv QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QaiF QkP Qby QaH Qai.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Import QG QbW Qak QQ QY QgW QaX Qa5 Qac Qah QaT Qaw QeV QhI QaI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qat QfS Qa9 Qau QbX QtT QfF Qgk Qbk Qap.
Import Qee QbM QaQ Qcb Qas Qt5.
Import SiteTracker.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL Qcb Qau.
Import Qag.
Import QaT.
Import QtT.
Import QbX QaX.
Import QaI QNI Qb1F Qaw Qas Qbk QaM Qgk QfF Qat Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QkP QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qcb Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QbL QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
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
Import QsO Qj5 Qgr Qb6.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import Qcy QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qa5 Qbk Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qah Qaw Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QbW QG2 QHj QG Qd5 Qb8 QaH QT Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qb6 QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo Quw.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qcy Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab Qak.
Import Qap FrameIterationWork.
Import QY QeG Qag Qcs Qjc QcG Qby Q2V QRp QcK Qac Qbk.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QgV QbW QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QgW Qa5 QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat Qau.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Qcy Qb6 Qaw.
Import Q7l Qbk QbRy Qac Qah Qag.
Import QPP QQh Qow Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak Qpd Qgs QaI QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qiq Qkh Qab Qac QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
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
Import QsO Qgr Qsm Qb6 Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qo1 Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q4Z Q7Y.
Import QcII QkP Qh5 QbL Qcpk.
Import QeN Qef Qy0 QaM Qdc ProtectedGlobal QbW QgW QaX Qa5 QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qag Qah Qaw.
Import QXL QX6.
Import QYm.
Import QYB QYO Qcb QT4 QtR Qak Qac QQ QN QT QJ QaI QeV QeP QdO Qab QdK QaQ QED Qat Qau QiN Qas QG QY Qai QaT Qtp Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QxA QXq QPz QcqK Qsj Qq2 Q7r Qhv QSB QLC Qe8 Qd5 QnE QbY Qp1 QlG QSa.
Import QQb QcqP QxA Qh5 QcqL QcqM.
Import QlY QAV QtR QY9 QcqI QcvS QcvU Qctd QcJ QdDs QdDt QdDu.
Import Qcpy Qq5 QcvM QPz QcqK.
Import Qcb Qa9 QaT Qat QdE8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN Qau ProtectedGlobal Qag.
Import Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import Qyj Qsj QSa QkP QdDo Qab Qcsy Qcss QcvN QcvO QpQ Qhv QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QdEJ QdEP QbW QG2 QHj QbL Qdvx Qdy5 QdGi QdGk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbY QlY QaX QnE QPM QP4 QY QaP QbW Qab QaI QLC QEQ Qdds Qdy6 Quw Qdvx Qdvy Qdy9 Qa5 QPI Q9Q QzJ QcqS QpQ Qddq Qag Qcl QcR Qej Qaw Qcy Qb6 QkP.
Import Qdvy.LowPrice Qdvy.LowSite.
Example invoke_pins:keeps_key(strlit "ws")past_start Yae=true/\keeps_key(strlit "bs")past_start Yae=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbI start high.
Hypothesis Txs:Yfe start lower.
Hypothesis TxLow:Qdvx.transaction_low_words start lower.
Theorem transaction_code_context en:reached root start Yae en ->lower<=clock en ->exists b bo arr pl rows n bs cell,reached root start YaM b/\ YbR b bo arr pl rows n bs cell/\YkN start bo pl bs cell/\ count_state start en bo arr pl rows n bs cell/\ FLOOKUP(globals en)(strlit "ws")=Some(ValWord cell) /\ w2n cell+128<=w2n bs.
Proof.
intros Root Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycd _ _ _ U0 P0)as(U&P).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcpN start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u)by(inversion Called;subst;reflexivity).
pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yefh start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(Y1U _ _ _ Hist)as Loop0.
pose proof(Yas _ _ _ _ Loop0)as Tinit.
destruct(loop_code_seed input ctxt s0 k high D U0 P0 Seeds init R ltac:(lia))as(b&bo&arr&pl&rows&n&bs&cell&Rb&Ws&Bs& (sys&First&TimeSys) &Places&CellBs&SeedCount).
pose proof(proj1 Places)as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
set(I:=fun u:S=>mapped u/\ Qdvx.low_count start b u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yj v=Yj u ->I u ->I v).
{ intros a v Eq(Mu&CountA);split;[change(mapped(Yj v));now rewrite Eq|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo a v Mu Eq CountA)]. }
assert(Decode:forall a v ret,reached root start Yln a ->evaluate(Yln,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros a v ret Rd Eval Tv(Mu&CountA);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M Base U P a v ret Tv Rd Eval CountA)]. }
assert(Body:forall a v ret,reached root start Yae a ->evaluate(Yae,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros e t v Re Eval Tv(Me&Ce&L);split;[exact(YI _ _ _ _ Eval Me)|split;[exact(Txs bo arr pl rows n bs cell e t v Places Re Eval Tv Ce)|exact(Qdvx.low_kept_trans start b e t cell L(TxLow bo arr pl rows n bs cell e t v Places Re Eval Tv Ce))]]. }
pose proof(Yefi start lower I Frame Decode Body init head j M R Hist T(conj(path_mapped _ _ _ _ M R)SeedCount))as Ih.
assert(Rd:reached QG.entry_call start Yln(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
destruct(Frame last en(eq_trans Fen Fu)Iz)as(Men&State&Keep).
destruct(YvL input ctxt s0 k lower en bo arr pl rows n bs cell D U P(proj1 Places)Root Cut State)as((_&WsEn) &_).
exists b,bo,arr,pl,rows,n,bs,cell.
destruct(proj2 Places)as(b0&At0&Cat0).
pose proof(YeT start b b0(proj1 M)Rb At0)as<-.
exact(conj Rb(conj Cat0(conj(proj1 Places)(conj State(conj WsEn(proj1(Qdvx.witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws Bs(ex_intro _ sys(conj First TimeSys))))))))).
Qed.
End Loop.
Theorem invoke_code_covered:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en site,reached QG.entry_call start Yae en ->reached Yae en YcT site ->3<=clock site ->code_db start site).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(Ycn input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(Yei input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa _ M Base(Yfb _(proj1 M)Pairs))as[U P].
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
intros start en site Root Seen Ts0.
pose proof(Yas _ _ _ _ Seen)as TSite.
assert(Time:2<=clock en)by lia.
pose proof(Yas _ _ _ _ Root)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
pose proof(transaction_code_covered input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good en Root Time)as DB.
destruct(transaction_code_context input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdvy.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Root Time)as(first&bo&arr&pl&rows&n&bs&cell&Rb&Cat&Places&State&WsEn&Room).
set(lower:=2:N).
pose proof U2 as Uc;pose proof P2 as Pc.
destruct(YL2 input ctxt s0 k first bo arr pl rows n bs cell lower en D Uc Pc Rb Cat Root ltac:(try unfold lower in*;lia))as(Seed&Vectors&Ntx).
pose proof Seed as(pub&count&txs&rcs&_&_& (_&_&_&Fields) &_).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_&_&Cell).
destruct(payment_history input ctxt s0 k 1 site first en bo arr pl rows n bs cell D Uc Pc Prior(reached_trans _ _ _ _ _ _ Root Seen)ltac:(try unfold lower in*;lia)Rb Cat Root ltac:(try unfold lower in*;lia)State)as(_&Guard).
destruct(YvL input ctxt s0 k lower en bo arr pl rows n bs cell D Uc Pc Places Root ltac:(try unfold lower in*;lia)State)as((PlSpot&_) &KeyBound&Sk).
pose proof(YTg input ctxt s0 k 1 first en bo arr pl rows n bs cell D Uc Pc Seeds2 Prior Returns Places Rb Cat Root State)as Sites.
destruct Places as(b0&R0&Pl0&_&_&_&CellEnd&_&KeyLo&Order).
pose proof State as(((((_&_&PlBs&_) &_) &CacheEn&Link&Reads&_) &_) &_).
pose proof Cat as(_&_&_&cw1&cw2&cw3&cw4&cw5&cw6&cw7&_&_&_&_&_&KeyEnd&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
pose proof(proj1 PlSpot)as Sp.
assert(KeptAll:forall sc,reached Yae en YcT sc ->lower+1<=clock sc ->forall a,Yc1 start a ->w2n a+24<=w2n bs ->memory sc a=memory en a).
{ intros sc At Ts.
pose proof(price_low_words input ctxt s0 k first en sc lower bs pl rows n bo arr cell D Uc Pc Root(path_mapped _ _ _ _ M Rb)Seed CellEnd ltac:(try unfold lower in*;lia)Order ltac:(try unfold lower in*;lia)KeyLo KeyEnd Sk Guard)as Price.
destruct(Sites sc At ltac:(try unfold lower in*;lia))as(_&ToSite&_).
exact(site_low_words input ctxt s0 k lower first en sc bo arr pl rows n bs cell rcs D Uc Pc CellEnd Order(path_mapped _ _ _ _ M Rb)Seed Cell Root Guard At(proj2(ToSite CacheEn))Price). }
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Seen)as Ms.
destruct code_pins as(_&W&_&B).
refine(code_db_step start en site DB(eq_trans(proj2 Ms)(eq_sym(proj2 Me))) (Quw.reached_byte_order _ _ _ _ Seen) (proj2(Yaf(strlit "ws")past_start W _ _ _ _(proj1 Me)(proj1 invoke_pins)Seen)) (proj2(Yaf(strlit "bs")past_start B _ _ _ _(proj1 Me)(proj2 invoke_pins)Seen))_).
intros ws tab W0 T0 b len a[-> ->]InA.
destruct DB as(ws1&bs1&tab1&keys&nodes&order&cap&stored&W1&_&T1&_&Spot&_&_&Gap&_).
rewrite WsEn in W0,W1;injection W0 as<-;injection W1 as<-;rewrite T0 in T1;injection T1 as<-.
unfold YD in InA.
exact(KeptAll site Seen Ts0 a(QcqS.low_spot_up start tab a Spot(proj1 InA))ltac:(lia)).
Qed.
End QdyA.
Module QdyB.
Import Qg2 QtU Qg6 Qpy.
Import Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QU QiB QaM QaX Qa2 Qa7 Qg6 Qbe QbX.
Import Qa5 QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH QG.
Import SourceSemantics.
Import Qak Qag QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qac Qa2 Qzr Qcy Qb6 Qaw Qa5 QU QIT QeW QcoQ QzA QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Import QcyL Qg6 QaX QGP.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdxU Qcn QcR Qej Qcl Qb6 Qcy QbL QzA.
Import Qdy2 Qdy3 Qdy4 QdyA Qdds Qag Qddq.
Theorem Ylmz:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys wrapper base proc msg,reached QG.entry_call start Yae sys ->reached Yae sys YhO wrapper ->Ya wrapper(strlit "msg")base ->reached Yae sys Ycq proc ->Ya proc(strlit "msg")msg ->1<=clock proc ->forall a,Ylmy start sys a ->w2n a+8<=w2n base+176 ->memory proc a=memory wrapper a).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&_)start sys wrapper base proc msg Top Wrapper Name R N Cut a Band Size.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &Late) &_).
destruct(Late(N.le_0_l _))as(_&Setters&Auth&_).
set(lower:=0+1).
pose proof(Qdy2.range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
pose proof(YNg start lower M(Yaa _ _ _ D)U1 P1)as Sources.
pose proof(Qdy3.range_deploy_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)as Deploy.
pose proof(Qdy3.range_prefix_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcT u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YQi start u bo arr pl rows n bs c protected).
{ intros u ptr Visit L _;destruct(Pack u Visit ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&_&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
refine(proj2(Qdy4.process_exact start sys lower M Top Sources Warm Deploy Child wrapper base Wrapper Name a Size _ proc msg Cut R N)).
intros q u At;destruct Band as(Pl&Lo&Hi).
split;[exact Pl|split;[exact Lo|]].
intros bs Bsu;apply(Hi bs).
destruct code_pins as(_&W&_&K).
rewrite<- (proj2(Yaf(strlit "bs")past_start K _ _ _ _(proj1(path_mapped _ _ _ _ M Top))(proj2 invoke_pins)At)).
exact Bsu.
Qed.
End QdyB.
Module QdyC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QlY QJ Qaa Qaw QaI Qai Qab QQ QG QN QT Qac QeP QlO QvG QvP Qb8 QgC QZ Qh5 QxA Qa9 Qat QaT Q3p QCB Q38.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah Qe0 QJ SiteTracker QG QQ QN QT Qaw Qai.
Import QbW QZ Qaa QbY Qak Qac Qdc QgI QaM Qab QY6 QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QbF Qby Q26 QTg Qnu Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3 Q6r Q6G Q5R QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH Qd5 Q1L QDo Qcsk Qtp Qr1 QlG QLC.
Import alist.
Import QdK Qe8 QnE.
Import words alignment.
Import QdO Qah Qai QQ QG QN QJ QaT Qat Qas Qaa QZ Qab Qac QaQ Qaw QT QaI.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 QeP QbY QlY QbL.
Import extra.
Import SiteTracker QbX.
Import Qb34 Qr5 Qaw Qah QaI QdK Qp1 QlG QtR QAV QZ QeV Qab Qh5 QaM Qas QG QN QT QJ QQ Qac.
Import QET Qak Qai QbY QlY QbL Qcsn Qcsl Qcss Qq2 Qcsr QyK.
Import QctO Qct7 QFH Q8W QTC Qxs Qct9 QDo QBc QX8 QBb QmO QlT Qct5 QaX QctP QyK.
Import QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v QTC Q1r QFH QcvM QyK Q0s.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import QZ Qaw Qah QaI QQ Qai QJ QnE QN QG Qak Qac Qcsl QvG QDo Qcsn QyK QFH QX8 Qct7 QTC Qxs Q0s.
Import FunctionalExtensionality PropExtensionality.
Import Q8W Qct5 Qct8 Qct6 Qct9 QFH Qct7 QDo QctP QctO QmO QlT QcvN Qq2.
Import Qcsy Qcss QHx QzJ QbL QaI.
Import Lia.
Import Ast HostMemory.
Import QcJ QDo Qct6 QFH QX8 Qxs Q8W QcvP QcvQ QCD Qtp QlG Qqh Qr1.
Import QvP Qh5 QyK.
Import QbF QUY.
Import Qsj QH1 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QGg QFF QnE.
Import QqH.
Import QVg QA2 QcsJ Q7S QcsE QcsH Qcrt QW3 Qcrr QDX QGs QQk Qcs4 Qcs3 QSB Qcsy Qcss QcvN QcvO Qhv QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QaiF Qby QaH Qai Qaa.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QG QbW Qak QQ QgW QaX Qac Qah QaT Qaw QZ QeV QhI QaI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qat QfS Qa9 QbX QtT QfF Qgk Qap.
Import Qee QbM QaQ Qas Qt5.
Import SiteTracker.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL.
Import QaT.
Import QtT.
Import QbX QaX.
Import QaI QNI Qb1F Qaw Qas QZ QaM Qgk QfF Qat Qby QiB QcYc QcYd QT Qaa Qah QQ QaH Qac Qai QJ Qab QN QG.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QbL QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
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
Import QsO Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qah Qaw Qlc QCF Quj QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QbW QG2 QHj QG Qd5 Qb8 QaH QT Qaa Qap QN QQ QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qai Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qa3 QaP Qab Qak.
Import Qap Qaa FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QgV QbW QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QgW QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Qaw.
Import Q7l QbRy Qac Qah.
Import QPP QQh Qow Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX QcZY Qaa Qbu Qup Qap Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QN Qgs QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak Qpd Qgs QaI QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh QZ Qaa Qab Qac QfW Qfp Ql5 Qa2 Qbp QaP Qjv Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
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
Import QsO Qgr Qsm Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q4Z Q7Y.
Import QcII Qh5 QbL Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QbW QgW QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah Qaw.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qak Qac QQ QN QT QJ QaI QeV QeP QdO Qab QdK QaQ QED Qat QiN QZ Qaa Qas QG Qai QaT Qtp Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QxA QXq QPz QcqK Qsj Qq2 Q7r Qhv QSB QLC Qe8 Qd5 QnE QbY Qp1 QlG QSa.
Import QQb QcqP QxA Qh5 QcqL QcqM.
Import QlY QAV QtR QY9 QcqI QcvS QcvU Qctd QcJ QdDs QdDt QdDu.
Import Qcpy Qq5 QcvM QPz QcqK.
Import QZ Qa9 QaT Qat QdE8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN Qaa ProtectedGlobal.
Import Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import Qyj Qsj QSa QdDo Qab Qcsy Qcss QcvN QcvO Qhv QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QdEJ QdEP QbW QG2 QHj QbL Qdvx Qdy5 QdGi QdGk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbY QlY QaX QnE QPM QP4 QaP QbW Qab QaI QLC QEQ Qdds Qdy6 Qdvx QdEB QdeX Qaa.
Definition Yln0(start en:S):Prop:=forall ws tab,FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yl en ws 16=panSem.Word tab ->Yk4G start tab.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbI start high.
Hypothesis Txs:Yfe start lower.
Hypothesis TxLow:Qdvx.transaction_low_words start lower.
Theorem Yln1 en:reached root start Yae en ->lower<=clock en ->Yln0 start en.
Proof.
intros Root Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycd _ _ _ U0 P0)as(U&P).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcpN start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u)by(inversion Called;subst;reflexivity).
pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yefh start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(Y1U _ _ _ Hist)as Loop0.
pose proof(Yas _ _ _ _ Loop0)as Tinit.
destruct(loop_code_seed input ctxt s0 k high D U0 P0 Seeds init R ltac:(lia))as(b&bo&arr&pl&rows&n&bs&cell&Rb&Ws&Bs& (sys&First&TimeSys) &Places&CellBs&SeedCount).
pose proof(proj1 Places)as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
set(I:=fun u:S=>mapped u/\ Qdvx.low_count start b u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yj v=Yj u ->I u ->I v).
{ intros a v Eq(Mu&CountA);split;[change(mapped(Yj v));now rewrite Eq|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo a v Mu Eq CountA)]. }
assert(Decode:forall a v ret,reached root start Yln a ->evaluate(Yln,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros a v ret Rd Eval Tv(Mu&CountA);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M Base U P a v ret Tv Rd Eval CountA)]. }
assert(Body:forall a v ret,reached root start Yae a ->evaluate(Yae,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros e t v Re Eval Tv(Me&Ce&L);split;[exact(YI _ _ _ _ Eval Me)|split;[exact(Txs bo arr pl rows n bs cell e t v Places Re Eval Tv Ce)|exact(Qdvx.low_kept_trans start b e t cell L(TxLow bo arr pl rows n bs cell e t v Places Re Eval Tv Ce))]]. }
pose proof(Yefi start lower I Frame Decode Body init head j M R Hist T(conj(path_mapped _ _ _ _ M R)SeedCount))as Ih.
assert(Rd:reached QG.entry_call start Yln(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
destruct(Frame last en(eq_trans Fen Fu)Iz)as(Men&State&Keep).
destruct(YvL input ctxt s0 k lower en bo arr pl rows n bs cell D U P(proj1 Places)Root Cut State)as((_&WsEn) &_).
pose proof State as(((CatS&_) &_) &_).
destruct(YlMW input ctxt s0 k b sys lower D U P Rb First TimeSys)as(ws&bs0&lo&hi& (rows0&tab&keys&nodes&order&cap&Link&Low&Gap&Rest) &Wb&_&_&_&_&Hier&_&Spot&_).
rewrite Ws in Wb;injection Wb as<-.
intros x y X Y;rewrite WsEn in X;injection X as<-.
unfold Yl in Y,Link.
rewrite Keep in Y;[rewrite Link in Y;injection Y as<-;exact(Spot _ Low)|apply Spot|];rewrite Yq by(pose proof(w2n_lt cell);pose proof(w2n_lt bs);lia);lia.
Qed.
End Loop.
End QdyC.
Module QdyD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qaa Qaw QaI Qab QG QN QT Qac Qag QeP QlO QvG QvP Qb8 QgC QZ Qh5 QxA Qa9 Qat QaT Q3p QCB Q38.
Import lemmas.
Import SourceSemantics Parameters.
Import Qe0 QJ SiteTracker QG QN QT QY Qaw Qcy Qb6.
Import QZ Qag Qaa QbY Qak Qac Qdc QgI QaM Qab QY6 QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QbF Qby Q26 QTg Q5J Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3 Q6r Q6G Q5R QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH Qd5 Q1L QDo Qcsk Qa5 Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import words alignment.
Import QdO QG QN QJ QY QaT Qat Qas Qaa QZ Qab Qac QaQ Qaw QT QaI.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 QeP QbY Qag QbL.
Import extra.
Import SiteTracker QbX.
Import Qag Qb34 Qr5 Qaw QaI QdK Qp1 QlG QtR QAV QZ QeV Qab Qh5 QaM Qa5 Qas QG QN QT QJ Qac QY.
Import QET Qak QbY QbL Qcsn Qcsl Qcss Qq2 Qcsr QyK QpQ.
Import QctO Qct7 QFH Q8W QTC Qxs Qct9 QDo QBc QX8 QBb QmO QlT Qct5 QaX QctP QpQ QyK.
Import QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v QTC Q1r QFH QcvM QyK Q0s.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import QZ Qag Qaw QaI QJ QY QN QG Qak Qac Qcsl QvG QDo Qcsn QyK QFH QX8 Qct7 QTC Qxs Q0s.
Import FunctionalExtensionality PropExtensionality.
Import Q8W Qct5 Qct8 Qct6 Qct9 QFH Qct7 QDo QctP QctO QmO QlT QcvN Qq2.
Import Qcsy Qcss QHx QzJ QbL QaI QY Q9Q.
Import Lia.
Import Ast HostMemory.
Import QcJ QDo Qct6 QFH QX8 Qxs Q8W QcvP QcvQ QCD Qtp QlG Qqh Qr1.
Import QvP Qh5 QyK.
Import QbF QUY.
Import Qsj QH1 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QFF.
Import QqH.
Import QVg QA2 QcsJ Q7S QcsE QcsH Qcrt QW3 Qcrr QDX QcqS QGs QQk Qcs4 Qcs3 QPI QSB Qcsy Qcss QcvN QcvO QpQ QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI Qby QaH Qaa.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Import QG Qak QY QaX Qa5 Qac QaT Qaw QZ QeV QhI QaI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee QbM QaQ Qas Qt5.
Import SiteTracker.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL.
Import Qag.
Import QaT.
Import QbX QaX.
Import QaI QNI Qb1F Qaw Qas QZ QaM Qgk QfF Qat Qby QiB QcYc QcYd QT Qaa QaH Qac QJ Qab QY QN QG.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QbL QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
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
Import QsO Qj5 Qgr Qb6.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import Qcy QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qa5 Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qaw Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG Qd5 Qb8 QaH QT Qaa Qap QN QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qb6 QaX QaI QgV.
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
Import Qow QOD Qcy Qha QhA Qkb QzZ Qaw QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QZ Qgk QaH QJ Qa3 QaP Qab Qak.
Import Qap Qaa FrameIterationWork.
Import QY QeG Qag Qcs Qjc QcG Qby Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM Qa5 QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Qcy Qb6 Qaw.
Import Q7l QbRy Qac Qag.
Import QPP QQh Qow Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QCJ Qcs QzL QbLt QcZX QcZY Qaa Qbu Qup Qap Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QY QN Qgs QG.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak Qpd Qgs QaI QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qiq Qkh QZ Qaa Qab Qac QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv Qaw QgZ.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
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
Import QsO Qgr Qsm Qb6 Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qo1 Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q7Y.
Import QcII Qh5 QbL Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QaX Qa5 QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qag Qaw.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qak Qac QN QT QJ QaI QeV QeP QdO Qab QdK QaQ QED Qat QiN QZ Qaa Qas QG QY QaT Qtp Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QxA QXq QPz QcqK Qsj Qq2 Q7r QSB Qe8 Qd5 QbY Qp1 QlG QSa.
Import QQb QcqP QxA Qh5 QcqL QcqM.
Import QAV QtR QY9 QcqI QcvS QcvU Qctd QcJ QdDs QdDt QdDu.
Import Qcpy Qq5 QcvM QPz QcqK.
Import QZ Qa9 QaT Qat QdE8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN Qaa ProtectedGlobal Qag.
Import Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import Qyj Qsj QSa QdDo Qab Qcsy Qcss QcvN QcvO QpQ QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QdEJ QdEP QG2 QHj QbL Qdvx Qdy5 QdGi QdGk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbY QaX QPM QY QaP Qab QaI QEQ Qdds Qdy6 Qdvx Qdvy Qdy9 Qa5 QPI Q9Q QzJ QcqS QpQ Qddq Qag Qcl QcR Qej Qaw Qcy Qb6.
Import Qdvy.LowPrice Qdvy.LowSite.
Import QdyC QdyA QdEB.
Theorem Yln2:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en site,reached QG.entry_call start Yae en ->reached Yae en YcT site ->3<=clock site ->Yln0 start site/\ forall ws bs,FLOOKUP(globals site)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->w2n ws+128<=w2n bs).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(Ycn input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(Yei input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa _ M Base(Yfb _(proj1 M)Pairs))as[U P].
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
intros start en site Root Seen Ts0.
pose proof(Yas _ _ _ _ Seen)as TSite.
assert(Time:2<=clock en)by lia.
pose proof(Yas _ _ _ _ Root)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
pose proof(transaction_code_covered input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good en Root Time)as DB.
destruct(transaction_code_context input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdvy.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Root Time)as(first&bo&arr&pl&rows&n&bs&cell&Rb&Cat&Places&State&WsEn&Room).
set(lower:=2:N).
pose proof U2 as Uc;pose proof P2 as Pc.
destruct(YL2 input ctxt s0 k first bo arr pl rows n bs cell lower en D Uc Pc Rb Cat Root ltac:(try unfold lower in*;lia))as(Seed&Vectors&Ntx).
pose proof Seed as(pub&count&txs&rcs&_&_& (_&_&_&Fields) &_).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_&_&Cell).
destruct(payment_history input ctxt s0 k 1 site first en bo arr pl rows n bs cell D Uc Pc Prior(reached_trans _ _ _ _ _ _ Root Seen)ltac:(try unfold lower in*;lia)Rb Cat Root ltac:(try unfold lower in*;lia)State)as(_&Guard).
destruct(YvL input ctxt s0 k lower en bo arr pl rows n bs cell D Uc Pc Places Root ltac:(try unfold lower in*;lia)State)as((PlSpot&_) &KeyBound&Sk).
pose proof(YTg input ctxt s0 k 1 first en bo arr pl rows n bs cell D Uc Pc Seeds2 Prior Returns Places Rb Cat Root State)as Sites.
destruct Places as(b0&R0&Pl0&_&_&_&CellEnd&_&KeyLo&Order).
pose proof State as(((((_&_&PlBs&_) &_) &CacheEn&Link&Reads&_) &_) &_).
pose proof Cat as(_&_&_&cw1&cw2&cw3&cw4&cw5&cw6&cw7&_&_&_&_&_&KeyEnd&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
pose proof(proj1 PlSpot)as Sp.
assert(KeptAll:forall sc,reached Yae en YcT sc ->lower+1<=clock sc ->forall a,Yc1 start a ->w2n a+24<=w2n bs ->memory sc a=memory en a).
{ intros sc At Ts.
pose proof(price_low_words input ctxt s0 k first en sc lower bs pl rows n bo arr cell D Uc Pc Root(path_mapped _ _ _ _ M Rb)Seed CellEnd ltac:(try unfold lower in*;lia)Order ltac:(try unfold lower in*;lia)KeyLo KeyEnd Sk Guard)as Price.
destruct(Sites sc At ltac:(try unfold lower in*;lia))as(_&ToSite&_).
exact(site_low_words input ctxt s0 k lower first en sc bo arr pl rows n bs cell rcs D Uc Pc CellEnd Order(path_mapped _ _ _ _ M Rb)Seed Cell Root Guard At(proj2(ToSite CacheEn))Price). }
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Seen)as Ms.
destruct code_pins as(_&W&_&B).
pose proof(Yln1 input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdvy.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Root Time)as O.
pose proof(proj2(Yaf(strlit "ws")past_start W _ _ _ _(proj1 Me)(proj1 invoke_pins)Seen))as Ws.
pose proof(proj2(Yaf(strlit "bs")past_start B _ _ _ _(proj1 Me)(proj2 invoke_pins)Seen))as Bs.
pose proof State as(((Cs&_) &_) &_).
pose proof(proj1(proj1 Cs))as BsEn.
rewrite WsEn in Ws;rewrite BsEn in Bs.
split.
- intros w tb W0 T0;rewrite Ws in W0;injection W0 as<-.
destruct DB as(ws1&bs1&tab1&keys&nodes&order&cap&stored&W1&_&T1&_&Spot&_&_&Gap&_).
rewrite WsEn in W1;injection W1 as<-.
assert(Off:w2n(cell+n2w 16)%w=w2n cell+16)by(rewrite Yq by(pose proof(w2n_lt bs);lia);reflexivity).
apply(O cell tb WsEn);unfold Yl in*.
rewrite<-T0;symmetry;apply KeptAll;[exact Seen|exact Ts0|exact(QcqS.low_spot_up start tab1(cell+n2w 16)%w Spot ltac:(lia))|lia].
- intros w b K J;rewrite Ws in K;rewrite Bs in J;injection K as<-;injection J as<-;exact Room.
Qed.
End QdyD.
Module QdyE.
Import Qg2 QtU Qbb Qg6 Qpy.
Import Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QU QiB QaM Qd7 QaX Qa2 Qa7 Qg6 Qbe QbX Qbb.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH Qbb QG.
Import SourceSemantics.
Import Qak Qag QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR Qd7 QcTJ Qac Qa2 Qcy Qb6 Qaw QU QeW QcoQ QzA QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Import QcyL Qg6 QaX QGP.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdxU Qcn QcR Qej Qcl Qb6 Qcy QbL QzA.
Import Qdy2 Qdy3 Qdy4 QdyA Qdds Qag Qddq QdyB Qau QdyD QdyC QdEB Quw.
Theorem process_database:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys wrapper base proc msg,reached QG.entry_call start Yae sys ->reached Yae sys YhO wrapper ->Ya wrapper(strlit "msg")base ->reached Yae sys Ycq proc ->Ya proc(strlit "msg")msg ->1<=clock proc ->2<=clock wrapper ->code_db start proc).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ Yei(Yab _ _ invoke_code_covered(Yab _ _ Yln2 Ylmz)))))).
intros input ctxt s0 k(D&Facts& (Meter&_) &Given&Extra&Keep)start sys wrapper base proc msg Top R Msg At N T Tw.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
destruct(Yl1M start sys(proj1 M)Top _ _ _ _ _ _ _ route_callers R Msg eq_refl)as(p&u&Earlier&Call&Seen&Arg&Same).
destruct Call as[<-|[<-|[]]];[destruct(Yl1Q start sys(proj1 M)Top u Seen)|].
pose proof(Given sys u Top Seen ltac:(lia))as DB.
destruct(Extra sys u Top Seen ltac:(lia))as(Origin&Room).
pose proof(Qaw.Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
destruct(Qdy2.range_payload_package input ctxt s0 k 0 D U1 P1 Res u(YPj _ _ Top _ _ Seen)ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&_&Catalog&_).
destruct Catalog as(tx&log&buf&dir&floor&fence&e&_&_&_&_&_&_&_&_&_&_&Own&m&first&Named&Warm&_).
unfold Ya in Arg,Named;rewrite Arg in Named;injection Named as<-.
destruct(Own base first Warm)as((hp&os&fs&ws0&_&_&_&BX&XF&FM&_&_&Bkey&_) &_).
pose proof(path_mapped _ _ _ _ M Top)as Ms.
destruct code_pins as(_&W&_&K).
pose proof(proj2(Yaf(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)Seen))as Bs.
refine(code_db_step start u proc DB _ _ _ _ _).
- rewrite(YbH _ _ _ _ At),(YbH _ _ _ _ Seen);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Seen);reflexivity.
- rewrite(proj2(Yaf(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)Seen)).
exact(proj2(Yaf(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)At)).
- rewrite Bs;exact(proj2(Yaf(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)At)).
- intros ws tab Name Link b len a[-> ->]InA.
specialize(Room ws bs Name Bkey).
destruct(Origin ws tab Name Link)as(_&Lo).
destruct DB as(ws1&bs1&tab1&keys&nodes&order&cap&stored&W1&_&T1&_&Spot&Low&_&Gap&_).
rewrite Name in W1;injection W1 as<-;rewrite Link in T1;injection T1 as<-.
unfold YD in InA.
rewrite(Keep sys wrapper base proc msg Top R Msg At N T a);[now rewrite(f_equal fst Same:memory wrapper=memory u)| |lia].
split;[intros pl0 H;specialize(Lo pl0 H);lia|split;[lia|]].
intros bs0 E;rewrite<-Bs,Bkey in E;injection E as<-;lia.
Qed.
End QdyE.
Module QdyF.
Import QYy QZy QhA Qek Q6w Q4C Qas QUS Q0q Qgk QcK QXH QGS QJ QVV QJm Qx9 QSb Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaH Qgk QAi Qai QJ Qab Qaj QQt QcG QkY QfF QaR QN QG Qby Qcp QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb Qx9 QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22 QcxK QcmI QcxJ Qdc Qcwo QcxL QcxM QcxI QcmH QcxN QmO QmH QlT QlO Qat Qa9 QaR Qcwr QcwF QcwD QcxO Qd1R QcwG QclA Qclt Qckt QAm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import Qqg Qa2 Qcl9.
  Import Qcxk.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcwF Qcxj Qcxl Qcxp Qcxq QcyV QcyW QcyZ QcyX Qd1V Qd6R Qd6Q Qd6v Qd7J Qd7K Qd7L Qlp Qd7N Qd8l Qd8m QzU Qclt Qat.
  Definition created_tail_data(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)(floor:N)(fence first packet stop:word 64)(owns:word 64->N->Prop)(last:S):Prop:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\ Yav last/\ (exists address,Yks last bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) /\ install_key bs msg tx fence first last.
Theorem Yln3 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:S)child(W:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->reached QG.entry_call start YaA p ->YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAI start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child -> (forall b len,W b len ->owns b len/\Y0T start bs log tx b len) ->Yga W p ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->forall b len a,W b len ->YD b len a ->memory head a=memory p a.
Proof.
intros D start U P Seeds Rp Orders Open Regions ClearC Prep PX Store Same Snap Txs Call Hf CutY.
pose proof Orders as(Nib0&SpPl0&PlBs0&Protect0&Geo0&BsKey0&KeyLog0&Room0&Span0&Rest0).
pose proof Open as(Origin0&Names0&_).
pose proof(evaluate_clock _ _ _ _ Call)as Ty.
assert(CutS:lower+1<=clock s)by lia.
destruct(YjNp input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child D U P Nib0 SpPl0 PlBs0 Protect0 Geo0 BsKey0 KeyLog0 Room0 Span0 Rp Open Prep CutS)as(StateS&BackS&_&_).
pose proof(YjoC input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child W D U P Rp Orders Open Regions Prep CutS)as WordsS.
assert(ClearI:Yga W s)by(intros v q Lv;exact(ClearC v q(BackS v q Lv))).
pose proof Geo0 as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof StateS as(LiveS&FieldsS&FeeS&BagS&ActiveS).
pose proof LiveS as((Tables&Packet) &Cache&Exit).
destruct Cache as(w&item&_&Placed&LiveP&_&OwnC).
pose proof OwnC as(hp&_&_&_&Php&_&HpHi&BsTx&_).
pose proof LiveP as(h1&Ph1&_&_&WLow&Wn&_&_&Gap1&ItemR).
destruct Placed as(lo&hi&_&tab&bound&kinds&live&childs&CellT&EndT&_).
assert(TabE:tab=Yo item).
{ destruct LiveP as(_&_&_&_&_&_& (_&Sl) &_);unfold Yl in Sl;rewrite Sl in CellT;now injection CellT as<-. }
subst tab.
set(low:=YjNV w item).
set(R:=YWx start s W w item bs).
assert(LowB:forall b len,low b len ->88<=w2n b/\24<=len/\w2n w<=w2n b/\w2n b+len<=w2n bs).
{ intros b len[(-> & ->)|(-> & ->)];unfold sourceBase in WLow;lia. }
set(wide:=fun b len=>owns b len \/low b len).
assert(TablesW:Y7 s bs tx msg fence first wide).
{ refine(Y3Q s bs tx msg fence first owns low Tables _).
refine(YXw s bs tx msg fence first low _ OwnC _).
intros b len Pc;right;destruct Pc as[Pc|(-> & ->)];[left;exact Pc|right;left;auto]. }
assert(OrdersW:YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop wide).
{ exact(conj Nib0(conj SpPl0(conj PlBs0(conj(fun b size I=>or_introl(Protect0 b size I))(conj Geo0(conj BsKey0(conj KeyLog0(conj Room0(conj Span0 Rest0))))))))). }
assert(Mono:forall q,Ycg 20 owns q ->Ycg 20 wide q).
{ intros q(Fit&Ws);split;[exact Fit|intros a Q;destruct(Ws a Q)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
assert(StateW:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide child s).
{ destruct FieldsS as(RowsF&Link& (src&Sr&Qs) & (dst&Ds&Qd)).
exact(conj(conj(conj TablesW Packet)(proj2 LiveS))(conj(conj RowsF(conj Link(conj(ex_intro _ src(conj Sr(Mono _ Qs)))(ex_intro _ dst(conj Ds(Mono _ Qd))))))(conj FeeS(conj BagS ActiveS)))). }
assert(BsN:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ destruct Tables as(? & ? & ? & ? &_&_&_&_&_&_&_&_&Nb&_);exact Nb. }
assert(Kept:@reads_kept R log wide tx s).
{ split;[|split;[intros b len a _ _;reflexivity|split;[exact Wn|exact BsN]]].
intros b len[Pc|Pc].
- destruct(Regions b len Pc)as(Ow&_&Side);split;[left;exact Ow|split;[|destruct Side;lia]].
destruct Side as[(L1&_)|(L1&L2)];[left;lia|right;right;exists b;exact(conj L1(conj(N.le_refl _)L2))].
- destruct(LowB b len Pc)as(_&_&L1&L2);split;[right;exact Pc|split;[right;left;exact(conj L1 L2)|lia]]. }
pose proof(@created_launched_reads R input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child _ D U P Seeds Rp OrdersW Origin0 Names0 StateW Kept Prep PX Store Same Snap Txs Call Hf CutY)as(_& (_&_& (_&Values&WsH&_))).
cbn[read_piece YSb read_world R YWx]in Values,WsH.
intros b len a Q C;rewrite<-(WordsS b len a Q C);exact(Values b len a(or_introl Q)C).
Qed.
End QdyF.
Module QdyG.
Import QYy QZy QhA Qek Q6w Q4C Qas QUS Q0q Qgk QcK QXH QGS QJ QVV QJm Qx9 QSb Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaH Qgk QAi Qai QJ Qab Qaj QQt QcG QkY QfF QaR QN QG Qby Qcp QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb Qx9 QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22 QcxK QcmI QcxJ Qdc Qcwo QcxL QcxM QcxI QcmH QcxN QmO QmH QlT QlO Qat Qa9 QaR Qcwr QcwF QcwD QcxO Qd1R QcwG QclA Qclt Qckt QAm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import Qqg Qa2 Qcl9.
  Import Qcxk.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcwF Qcxj Qcxl Qcxq QcyV QcyW QcyZ QcyX Qd1V Qd6R Qd6Q Qd6v Qd7J Qd7K Qd7L Qlp Qd7N Qd8l Qd8m QzU Qclt Qat.
  Definition created_tail_data(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)(floor:N)(fence first packet stop:word 64)(owns:word 64->N->Prop)(last:S):Prop:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\ Yav last/\ (exists address,Yks last bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) /\ install_key bs msg tx fence first last.
Import Qdds QdyF Qau QaR.
Theorem created_head_database input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->reached QG.entry_call start YaA p ->YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAI start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->code_db start p ->forall w tab,FLOOKUP(globals p)(strlit "ws")=Some(ValWord w) ->Yl p w 16=panSem.Word tab ->forall b len a,code_words tab w b len ->YD b len a ->memory head a=memory p a.
Proof.
intros D start U P Seeds Rp Orders Open Prep PX Store Same Snap Txs Call Hf CutY Db w tab Wn Link.
destruct Db as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Link in T1;injection T1 as<-.
destruct Open as(Origin&Names&Layout& ((Tables&Packet) &Cache) &FieldsS&Rest).
pose proof Orders as(Nib0&SpPl0&PlBs0&Protect0&Geo0&BsKey0&KeyLog0&Room0&Span0&Rest0).
pose proof Tables as(hp&os&fs&ws1&Hp&Al&Max&BX&XF&FM&MF&FH&Bp&Ts&Bl&Tr&Wa& (Items&Peer) &Nodup&Sz).
rewrite Bp in B1;injection B1 as<-.
set(low:=code_words tab w).
set(wide:=fun b len=>owns b len \/low b len).
assert(Pref:owns(n2w 88)(w2n bs+80-88)).
{ apply Protect0;left;left;left;right;right;right;right;right;auto. }
assert(TablesW:Y7 p bs tx msg fence first wide).
{ apply(Y3Q p bs tx msg fence first owns low Tables).
exists hp,os,fs,ws1;do 13(split;[assumption|]).
split;[split;[|exact Peer]|split;[exact Nodup|]].
- intros r In;destruct(Items r In)as(Rd&Clear);split;[exact Rd|].
intros b len c k0[-> ->]Seg;pose proof(Clear _ _ _ _ Pref Seg)as Apart.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
- intros b len[-> ->];lia. }
assert(OrdersW:YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop wide).
{ exact(conj Nib0(conj SpPl0(conj PlBs0(conj(fun b size I=>or_introl(Protect0 b size I))(conj Geo0(conj BsKey0(conj KeyLog0(conj Room0(conj Span0 Rest0))))))))). }
assert(Mono:forall q,Ycg 20 owns q ->Ycg 20 wide q).
{ intros q(Fit&Ws);split;[exact Fit|intros a Q;destruct(Ws a Q)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
assert(OpenW:YAI start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p child).
{ destruct FieldsS as(RowsF&Lk& (src&Sr&Qs) & (dst&Ds&Qd)).
exact(conj Origin(conj Names(conj Layout(conj(conj(conj TablesW Packet)Cache) (conj(conj RowsF(conj Lk(conj(ex_intro _ src(conj Sr(Mono _ Qs)))(ex_intro _ dst(conj Ds(Mono _ Qd))))))Rest))))). }
refine(Yln3 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child low D U P Seeds Rp OrdersW OpenW _(code_words_clear p w tab Wn ltac:(lia))Prep PX Store Same Snap Txs Call Hf CutY).
intros b len H;split;[right;exact H|];destruct H as[-> ->];split;[lia|right;split;[exact Spot|lia]].
Qed.
End QdyG.
Module QdyH.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH Qak Qag QGS QJ QVV QJm Qx9 QSb.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbk Qah QQ QaH Qgk QAi Qac Qai QJ QaU Qab QQt QcG QkY QfF QY QN QG Qby Qbb Quf QhQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import QT8 Qcvf QU6 Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Import Qcvg QcwD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import QcwF QcwG Qi4 QcQ0 QfI QLN QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa2 Qlp.
Import Qat QYX.
Import Qcwq Qcwr QcxO QT8 QcwD Qg6 QaX QaU QU6 QZg QmH Qhv QkV Qbw QaI.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcyS QdyG QcxQ Qcxn Qcxq Qcxj QdyE QkC Qbb QaX Qdds QdyA Qddq Qag Quw Qof Qau QUX Qnx Qg6 QGP Qdy4.
Theorem created_launch_database input ctxt s0 k lower(x y p head:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start Ycj x ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->QZg.Y9N start x p msg ->reached Ycj x driver head -> (forall sys wrapper base proc m,reached QG.entry_call start Yae sys ->reached Yae sys YhO wrapper ->Ya wrapper(strlit "msg")base ->reached Yae sys Ycq proc ->Ya proc(strlit "msg")m ->1<=clock proc ->2<=clock wrapper ->code_db start proc) ->code_db start head.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch XH Db.
assert(Mx:mapped x)by exact(path_mapped _ start _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))Rx).
assert(TimeX:lower+1+1<=clock x).
{ destruct(Yj28 x y(proj1 Mx)StartRun)as(sn&mid&rv&Edge&_&InitRun&_).
pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&_&Tick)end.
pose proof(evaluate_clock _ _ _ _ InitRun)as B;change(clock mid<=clock x-1)in B;lia. }
destruct(YjNl input ctxt s0 k lower x p msg D U P Systems Txs Rest TimeX Launch)as(sc0&c0&f&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base0&wide&_&_&_&Entry0&Inc0&OpenS&_).
pose proof(Y9M start(lower+1)sc0 c0 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base0 wide Entry0 Inc0)as Orders.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
destruct(YjNc start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&midD&c&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(Yas _ _ _ _ EP)as TimeEP.
pose proof(Yas _ _ _ _ WP)as T2.
pose proof(Yas _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Path))as T3.
assert(ToP:reached site sc YaA p).
{ refine(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)))))). }
pose proof(Yas _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
set(en:=set_locals lw(dec_clock w))in*.
destruct(Yh8Z start sc M Rsc)as(sys&mid&Top&Fresh&Path0).
assert(ToM:reached Yae sys(Ydv false)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path0))as Site.
pose proof(reached_trans _ _ _ _ _ _ Site CE)as Wrap.
pose proof(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)WP))))as ToEn.
pose proof(reached_trans _ _ _ _ _ _ Wrap ToEn)as Proc.
pose proof(reached_trans _ _ _ _ _ _ Site ToP)as TxP.
pose proof(reached_trans _ _ _ _ _ _ TxP(reached_trans _ _ _ _ _ _ PX XH))as ToH.
pose proof(Yas _ _ _ _ ToEn)as Early.
change(clock p<=clock en)in TimeEP.
pose proof(Db sys e msg en msg Top Wrap Me Proc Men ltac:(lia)ltac:(lia))as Index.
pose proof OpenS as(_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&Bp&_).
change(w2n Yy)with scratchStart in Max.
assert(TimeT:lower<=clock t)by(rewrite Ep in TimeP;change(lower+1+1<=clock t)in TimeP;lia).
destruct(YRZ input ctxt s0 k o ls rt t child lower D U P Ro Ent Open TimeT msg Mo ltac:(lia))as(_&Older).
pose proof(path_mapped _ _ _ _ M Top)as Ms.
destruct code_pins as(_&W&_&K).
assert(Step:forall a b,reached Yae sys a b ->FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals sys)(strlit "ws") /\ FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals sys)(strlit "bs")).
{ intros a b R;exact(conj(proj2(Yaf(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)R)) (proj2(Yaf(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)R))). }
assert(Lift:forall a u b v,reached Yae sys a u ->reached Yae sys b v ->code_db start u -> (forall w0 tab,FLOOKUP(globals u)(strlit "ws")=Some(ValWord w0) ->Yl u w0 16=panSem.Word tab ->forall l len addr,code_words tab w0 l len ->YD l len addr ->memory v addr=memory u addr) ->code_db start v).
{ intros a u0 b v A B C;destruct(Step _ _ A)as(Wa&Ba);destruct(Step _ _ B)as(Wb&Bb).
refine(code_db_step start u0 v C _ _ ltac:(congruence)ltac:(congruence)).
- rewrite(YbH _ _ _ _ A),(YbH _ _ _ _ B);reflexivity.
- rewrite(reached_byte_order _ _ _ _ A),(reached_byte_order _ _ _ _ B);reflexivity. }
assert(Idx:code_db start p).
{ apply(Lift _ _ _ _ Proc TxP Index).
intros w0 tab W0 T0 l len a[-> ->]InA.
destruct Index as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite W0 in W1;injection W1 as<-;rewrite T0 in T1;injection T1 as<-.
rewrite(proj2(Step _ _ Proc)),<-(proj2(Step _ _ TxP)),Bp in B1;injection B1 as<-.
unfold YD in InA;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by lia;exact(f_equal(fun d=>fst d a)Gen). }
exact(Lift _ _ _ _ TxP ToH Idx(created_head_database input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head f D U P Seeds Rp Orders OpenS Prep PX Store Same Snap Txs0 StartRun Head Cut Idx)).
Qed.
End QdyH.
Module QdyI.
Import QYy QZy QhA Q6w Q4C Qas QUS Q0q Qgk QcK QXH QGS QJ QVV QJm Qx9 QSb Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaH Qgk QAi Qai QJ Qab Qaj QQt QcG QkY QfF QN QG Qby QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb Qx9 QOt QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22 QcxK QcmI QcxJ Qdc Qcwo QcxL QcxM QcxI QcmH QcxN QmO QmH QlT QlO Qat Qa9 Qcwr QcwF QcwD QcxO Qd1R QcwG QclA Qclt Qckt QAm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import Qqg Qa2 Qcl9.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd6R Qd6Q Qd6v Qd6w Qd7J Qd7K Qd7L Qd7M Qlp Qd7N Qdds Qd8E Qcwp.
Theorem ordinary_head_database input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x y head:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->QT8.ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->code_db start p ->forall w tab,FLOOKUP(globals p)(strlit "ws")=Some(ValWord w) ->Yl p w 16=panSem.Word tab ->forall b len a,code_words tab w b len ->YD b len a ->memory head a=memory p a.
Proof.
intros D start U P Seeds Rp Open Prep PX Store Same Snap Txs Call Hf CutY Db w tab Wn Link.
destruct Db as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Link in T1;injection T1 as<-.
pose proof Open as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &Hp&Al&Max&_&_&_&_&_&Bp&_).
rewrite Bp in B1;injection B1 as<-.
set(W:=code_words tab w).
assert(Regions:forall b len,W b len ->Y0T start bs log tx b len).
{ intros b len[-> ->];split;[lia|right;split;[exact Spot|lia]]. }
assert(ClearT:region_clear W bs tx msg p).
{ set(owns:=QT8.ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
assert(Pref:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;left;left;right;right;right;right;right;auto. }
assert(L:later_words p p).
{ split;[exists hp,hp;split;[exact Hp|split;[exact Hp|split;[exact Al|split;[lia|intros;reflexivity]]]]|auto]. }
pose proof Open as((_&_&Sp&Le&_) &_).
pose proof(YjmY p p bs tx msg fence first owns owns Tables Pref L ltac:(lia)(fun _ _ X=>X))as Sep.
intros top old fresh warm Ht Bo Fo Wo r In Rd b len c k0[-> ->]Seg.
pose proof(Sep top old fresh warm Ht Bo Fo Wo r In Rd _ _ c k0 Pref Seg)as Apart.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Apart;lia. }
pose proof(code_words_clear p w tab Wn ltac:(lia))as ClearC.
destruct(Yjlb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p child W Open Regions ClearT ClearC)as(w0&item&LiveP&ClearI&OpenW&Kept).
set(R:=YWx start p W w0 item bs)in*.
destruct(@ordinary_launched_journal R input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head child _ D U P Seeds Rp OpenW Kept Prep PX Store Same Snap Txs Call Hf CutY)as(Live&Fee&St&_&Values&WsH&_).
cbn[read_piece YSb read_world R YWx]in Values,WsH.
intros b len a Q Cell;exact(Values b len a(or_introl Q)Cell).
Qed.
End QdyI.
Module QdyJ.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH Qak Qag QGS QJ QVV QJm Qx9 QSb.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbk Qah QQ QaH Qgk QAi Qac Qai QJ Qab QQt QcG QkY QfF QY QN QG Qby Qbb Quf QhQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import Qaf.
Import QcwC.
Import Qcvg QcwD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import QcwF QcwG Qi4 QcQ0 QfI QLN QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa2 Qlp.
Import Qat QYX.
Import Qcwq Qcwr QcxO QT8 QcwD Qg6 Qd7 QaX Qa5 QZg QmH Qhv QkV Qbw QaI.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcyS QdyI QdyE QkC QqE Qbb QaX Qdds QdyA Qddq Qag Quw Qof Qau QUX Qnx Qg6 QGP Qdy4.
Theorem ordinary_launch_database input ctxt s0 k lower(x y p head:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start Ycj x ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->QZg.YapQ start x p msg ->reached Ycj x driver head -> (forall sys wrapper base proc m,reached QG.entry_call start Yae sys ->reached Yae sys YhO wrapper ->Ya wrapper(strlit "msg")base ->reached Yae sys Ycq proc ->Ya proc(strlit "msg")m ->1<=clock proc ->2<=clock wrapper ->code_db start proc) ->code_db start head.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch XH Db.
destruct(YjQU input ctxt s0 k lower x y p head msg D U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch)as(f&bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc& (m&Mc) &Enter&Route).
set(e:=set_locals els(dec_clock sc))in*;set(en:=set_locals lw(dec_clock w))in*.
destruct(Yh8Z start sc M Rc)as(sys&mid&Top&Fresh&Path).
assert(ToM:reached Yae sys(Ydv false)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as Site.
assert(Wrap:reached Yae sys YhO e).
{ assert(Shape:exists key sh q,YcT=DecCall key sh(strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
eapply reached_trans;[exact Site|];destruct Shape as(k0&sh&q&Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _(reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
pose proof(reached_trans _ _ _ _ _ _ Wrap(YdD _ _ _ _ _ Route))as Wr.
pose proof(reached_trans _ _ _ _ _ _ Wr WP)as Proc.
pose proof(reached_trans _ _ _ _ _ _ Proc EP)as ToP.
pose proof(reached_trans _ _ _ _ _ _ ToP(reached_trans _ _ _ _ _ _ PX XH))as ToH.
pose proof(Yas _ _ _ _ PX)as TP.
pose proof(Yas _ _ _ _ EP)as TE.
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Route))as TW.
assert(Emsg:Ya e(strlit "msg")msg).
{ change(follows_route(YpR++[seq_first;conditional_no])YhO e(Ysd(strlit "process_message"))w)in Route.
destruct(YHH _ _ _ _ _ _ Route)as(q&u&Prefix&Suffix).
destruct(YV7 e u q(YN _ _(proj1(path_mapped _ _ _ _ M Top))_ _ Wrap)Prefix)as(Slot& ->).
apply YbSl in Suffix;subst w;unfold Ya;rewrite<-Slot;exact Mw. }
change(clock p<=clock en)in TE.
change(clock w<=clock e)in TW.
assert(Te:clock en=clock w-1)by reflexivity.
pose proof(evaluate_clock _ _ _ _ StartRun)as Ty.
assert(Tp:lower+1<=clock p)by lia.
pose proof(Db sys e msg en msg Top Wrap Emsg Proc Men ltac:(lia)ltac:(lia))as Index.
pose proof OpenS as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&Bp&_).
change(w2n Yy)with scratchStart in Max.
assert(TimeT:lower<=clock t)by(rewrite Ep in Tp;exact(N.le_trans _ _ _(N.le_add_r _ _)Tp)).
destruct(YRZ input ctxt s0 k o ls rt t child lower D U P Ro Ent Open TimeT msg Mo ltac:(lia))as(_&Older).
pose proof(path_mapped _ _ _ _ M Top)as Ms.
destruct code_pins as(_&W&_&K).
assert(Step:forall a b,reached Yae sys a b ->FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals sys)(strlit "ws") /\ FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals sys)(strlit "bs")).
{ intros a b R;exact(conj(proj2(Yaf(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)R)) (proj2(Yaf(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)R))). }
assert(Lift:forall a u b v,reached Yae sys a u ->reached Yae sys b v ->code_db start u -> (forall w0 tab,FLOOKUP(globals u)(strlit "ws")=Some(ValWord w0) ->Yl u w0 16=panSem.Word tab ->forall l len addr,code_words tab w0 l len ->YD l len addr ->memory v addr=memory u addr) ->code_db start v).
{ intros a u b v A B C;destruct(Step _ _ A)as(Wa&Ba);destruct(Step _ _ B)as(Wb&Bb).
refine(code_db_step start u v C _ _ ltac:(congruence)ltac:(congruence)).
- rewrite(YbH _ _ _ _ A),(YbH _ _ _ _ B);reflexivity.
- rewrite(reached_byte_order _ _ _ _ A),(reached_byte_order _ _ _ _ B);reflexivity. }
assert(Idx:code_db start p).
{ apply(Lift _ _ _ _ Proc ToP Index).
intros w0 tab W0 T0 l len a[-> ->]InA.
destruct Index as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite W0 in W1;injection W1 as<-;rewrite T0 in T1;injection T1 as<-.
rewrite(proj2(Step _ _ Proc)),<-(proj2(Step _ _ ToP)),Bp in B1;injection B1 as<-.
unfold YD in InA;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by lia;exact(f_equal(fun d=>fst d a)Gen). }
exact(Lift _ _ _ _ ToP ToH Idx(ordinary_head_database input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head f D U P Seeds Rp OpenS Prep PX Store Same Snap Txs0 StartRun Head Cut Idx)).
Qed.
End QdyJ.
Module QdyK.
Import QdO QlT Qcoe Qby QaH Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QG QgW QaX Qaq.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qb8 Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT QfF Qgk Qap.
Import Qck Qee.
Import extra.
Import option.
Import QbM QaQ Qcb Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QcT QdP Qdk QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk Q4Z QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qcb QeF Qat Qaz Qby QN QT QJ QU QG QaX QaT Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qaz QNI Qb1F QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qaz QU Qby QiB QcYc QcYd QT QaH QJ Qab Qck QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qas Qat QiB Qab QN QT QJ Qaq QcT Qck QaH QdP QG QZg Qcoi Q4Z QNI Qb8 Qap Qcos Qcot.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition system_entry_ready(start sys:state 64 HostMemory.HostMemory):=exists bo arr pl rows n bs cell,YbR sys bo arr pl rows n bs cell/\YdM start sys bs arr/\ w2n bs+80<=w2n(YE bs) /\w2n cell+8<=w2n bs/\ (forall b pl0,reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl0 ->pl0=pl).
  Theorem Yln4 {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Yb6P en ->exists x y,reached QG.entry_call start Ycj x/\evaluate(start_call,x)=(None,y) /\ Yj en=Yj y/\reached Ycj x Yb6P en/\clock en<=clock x/\clock en<=clock y.
Proof.
intros Code R;destruct driver_origins_checked as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygm _ _ _ D P QG.entry_call start en Yb6P Code eq_refl eq_refl R eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
unfold Yb6R in N;apply bool_decide_spec in N;subst f.
assert(I:Yb6S p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity. }
destruct(Ygm _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I)as(q&v&Prev&Link& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb6Z in T;subst q.
assert(S:u=v).
{ unfold Yqq in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(Ygm _ _ _ D2 P2 QG.entry_call start v Yqq Code eq_refl eq_refl Prev eq_refl)as(q&x&Init&Before& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb6a in T;subst q;unfold Ycj in Before;inversion Before;subst.
exists x,v;split;[exact Init|split;[assumption|split;[reflexivity|]]].
split.
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Before]|exact Link]|exact Edge]. }
match goal with E:evaluate(start_call,x)=(None,v) |- _=>pose proof(evaluate_clock _ _ _ _ E)end.
change(clock v-1<=clock x/\clock v-1<=clock v);lia.
Qed.
End QdyK.
Module QdyL.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnx Qr5 QFD Qcb Qas QaiF QJh QkI Qc4 Qave QaY Qan Qb9 QG QN QT QJ QQ Qac QY Qai QU Qab Qah Qaw Qu4 Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Import QawK QfA Qb8 Qae Qci1 QdO QaI QjP.
Open Scope N_scope.
Import QpQ QdDv QKd QNI Qd7 Qbw QQx QaX Qc33 Qc32.
Theorem route_low input ctxt s0 k b out sys sc lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sc ->reached body sys Yh5 sc ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->QpQ.Yc1 start cell ->memory sc cell=memory sys cell.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit Spot.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yedi sys sc(proj1 Ms)Run)as(mid&ls&rt&ev&post&Fresh&Ent&Call&Mid&Next&Way).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in*.
set(ent:=set_locals ls(dec_clock mid))in*.
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Way))as Cr;change(clock sc<=clock post)in Cr.
assert(PostTime:lower<=clock post)by lia.
assert(Time:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;change(clock post<=clock mid-1)in T;lia).
assert(TimeSys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YSp true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot;eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(YeAl start sys mid lower bo arr pl rows n bs cell M Base U P Time FreshSite Fresh S)as Prior.
pose proof S as((B0&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&buf&floor&Dir&Views&Address&Bound0&Buf&KeyEnd0&Block&Cell&Buffer&Key0).
destruct(YeEF start sys mid lower bs pl rows n bo arr hp directory parts records zones buf cell floor M Base FreshSite U P TimeSys Fresh ltac:(lia)B0 Ix Dir Views Address(proj2 Bound0)Buf CellFit KeyEnd0 Block Cell Buffer Key0)as(tx&log&_&JournalName&Al&Early&BufFit&Group&Catalog).
pose proof(proj1 Bound0)as ArrFloor.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
destruct(Yedj mid ls rt(proj1 Mm)Ent)as(target&Target&Addr).
assert(Visit:reached body sys ext_body ent).
{ eapply reached_child;[exact Mid|change(child_run YyN mid ext_body(set_locals ls(dec_clock mid)));apply bound_run with(rt:=rt);exact Ent]. }
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yil _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycv4 input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y6U start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
assert(Bound:w2n bs<=floor).
{ pose proof(proj1(proj2 S))as(idx&hp2&key&j&owner&tab&_&_&_&_&_&StartLog&LogEnd&BoEnd&_).
pose proof Prior as(_&_&_&h&dir&parts2&records2&zones2&keybuf&top&_&_&_&_&_&KeyEarly&_).
destruct(Yo3 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(YwG input ctxt s0 k out body sys _ _ D Out Site Stored Sk);lia. }
pose proof Prior as(_&_&_&h0&dir&parts2&records2&zones2&keybuf&top&_&_&_&_&_&KeyEarly&_).
pose proof(YHA bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as EntryCat.
destruct(YeEU bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev D Out(reached_trans _ _ _ _ _ _ Site Visit)EntryCat Bound ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as(PostTables&_).
destruct PostTables as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Ranges).
assert(BsTop:w2n bs+80<=w2n h).
{ destruct(Ranges(n2w 88:word 64)(w2n bs+80-88)ltac:(left;do 5 right;split;reflexivity))as(_&_&E).
change(w2n(n2w 88:word 64))with 88 in E;lia. }
destruct(Y28 sys ready sc h Ms(path_mapped _ _ _ _ Ms Next)Hp High Next Way)as(msg&Name&Low&_&Keep0).
rewrite Keep0 by lia.
change(memory post cell=memory sys cell).
transitivity(memory mid cell).
- exact(Yk3p input ctxt s0 k b out sys ent post lower bs pl rows n bo arr tx log buf cell directory floor target ev D Beacon Local Out Site Visit Origin Addr S(proj1 EntryCat)(proj2 EntryCat)CellFit BufFit ltac:(lia)Bound Lo ltac:(lia)U P Call PostTime Spot).
- destruct(Ys3 start sys mid lower M Base FreshSite U P TimeSys Fresh)as(base&H&_&_&_&_&Keep).
pose proof(proj1 Spot)as SpLo.
assert(88<=w2n YG)by(vm_compute;discriminate).
pose proof S as(_&_&_&hs&dir1&parts1&records1&zones1&keybuf1&top1&Dir1&_&_&_&_&_&Reg1&_).
destruct(proj1 Reg1)as(p1&n1&Seg1&Lo1&Hi1).
pose proof(proj1(proj2(proj2(proj2 Dir1)))p1 n1 Seg1)as(_&_&End1).
pose proof(proj1 Dir1)as Hs;unfold Yn in H,Hs;rewrite H in Hs;injection Hs as<-.
apply Keep;lia.
Qed.
End QdyL.
Module QdyM.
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
Import Qat QJ QN QT QG Qaf QaX Qab Qbk Qa9.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT Qag QaoR Qai Qaf QJ QN Qat QG.
Import lemmas.
Import Qbo7 Qbo9 Qaf QbY Qbk Qb8 QT Qag QfS Qai QJ QN Qat QG QaoR QdE6 QdE7.
Open Scope N_scope.
Import QdEB Qdds QdeT QdeW.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdeX Qdvx Qdds Qddq Qag Quw Qbb Qdy7 QcJ.
Example system_pins:keeps_key(strlit "ws")past_start YaM=true/\keeps_key(strlit "bs")past_start YaM=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem system_code_from_low input ctxt s0 k b lower(t:state 64 HostMemory.HostMemory)cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b body t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->beacon_entered b lower ->low_kept start cell b t ->code_db start t.
Proof.
intros D start U P Rb Rt W(sys&First&Time)Keep.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C0 _ _ Rb)as C.
destruct code_pins as(_&Ws&_&Bs).
exact(code_after_beacon input ctxt s0 k b sys lower t cell D U P Rb First Time(YbH _ _ _ _ Rt)(reached_byte_order _ _ _ _ Rt)W(proj2(Yaf _ _ Ws _ _ _ _ C(proj1 system_pins)Rt)) (proj2(Yaf _ _ Bs _ _ _ _ C(proj2 system_pins)Rt))Keep).
Qed.
End QdyM.
Module QdyN.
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
Import Qat QJ QN QT QG Qaf QaX Qab Qbk Qa9.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT Qag QU QaoR Qai Qaf QJ QN Qat QG.
Import lemmas.
Import Qbo7 Qbo9 Qaf QbY Qbk Qb8 QT Qag QfS Qai QJ QY QN Qat QG QaoR QdE6 QdE7.
Open Scope N_scope.
Import QdEB Qdds QdeT QdeW.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdeX Qdvx Qdds Qddq Qag Quw Qbb Qdy7 QcJ QdyL QdyM Qcb Qau Qaz Q4Z QfF Qd7 QcqE QcqS.
Theorem route_database input ctxt s0 k b sys sc p lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached YaM b body sys ->reached body sys Yh5 sc ->reached body sys YaA p ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sc ->w2n bs+80<=w2n(YE bs) ->YbR sys bo arr pl rows n bs cell -> (forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) ->code_db start sys ->code_db start p.
Proof.
intros D start B Pl R Route Rp U P T KeyLow Cat Keep Db.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C0 _ _ B)as C.
destruct code_pins as(_&W&_&G).
pose proof(reached_trans _ _ _ _ _ _ R Rp)as Bp.
refine(code_db_step start sys p Db(YbH _ _ _ _ Rp)(reached_byte_order _ _ _ _ Rp)_ _ _).
- rewrite(proj2(Yaf _ _ W _ _ _ _ C(proj1 system_pins)Bp)).
symmetry;exact(proj2(Yaf _ _ W _ _ _ _ C(proj1 system_pins)R)).
- rewrite(proj2(Yaf _ _ G _ _ _ _ C(proj2 system_pins)Bp)).
symmetry;exact(proj2(Yaf _ _ G _ _ _ _ C(proj2 system_pins)R)).
- intros ws tab Ws Slot base len a(-> & ->)Inside;unfold YD in Inside.
destruct Db as(w&bs1&tab1&keys&nodes&ord&cap&stored&Ww&Bs&Link&Room&Low&Lo&Top&Gap&Index).
rewrite Ws in Ww;injection Ww as<-;rewrite Slot in Link;injection Link as<-.
pose proof(proj1(proj1 Cat))as Bsys;rewrite Bsys in Bs;injection Bs as<-.
pose proof Cat as(_&_&_&h&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyHigh&_).
destruct(YOn start sys body C0 eq_refl eq_refl(reached_trans _ _ _ _ _ _ B R))as(out&Out&Site).
rewrite Keep by lia.
exact(route_low input ctxt s0 k b out sys sc lower bs pl rows n bo arr a D B Pl Out Site U P T Route(Yj9E sys bo arr pl rows n bs cell a ltac:(lia)ltac:(lia)Cat)ltac:(lia) (QcqS.low_spot_up start tab a Low ltac:(lia))).
Qed.
End QdyN.
Module QdyO.
Import QaD QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac QhI Qan Qag QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbO QbE Qc7.
Import alignment.
Import Qkt Qba QO5 QBM Qdw Qb3 Q0d QacP QF0 Qhl QacT Qaca Q2i Qig QGZ QcoW.
Theorem Yln5 input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\YaV post bs tx msg fence first owns/\ (forall a,YlO dispatch msg a ->memory post a=memory warmed a) /\ (forall a,YO1 start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(QcoW.Yj1u input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call)as(End&Keep&Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.
Import Qas.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGZ Qaca QacU QacT QacX Qm6 Qacr Qig Ql4 QaD Qdw Qacp QbE Qat QbO QaT QMR Qa9 Qau Qba Qch Qap Qbr QaL QZ Qai QQ QG QaU QJ Qaf QN QT Qac QY Qah Qaw Qae Qab QU Qan Qaa Q2D QacP Q0d Qb3 Qbe.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma warm_address_table_above_prefix {F}(s:state 64 F)bs tx msg fence first owns tab:YaV s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->112<=w2n bs ->Yl s msg 152=panSem.Word tab ->w2n bs+80<=w2n tab.
Proof.
intros(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_)Prefix Low Slot.
set(row:=Build_record_table 152 20 24 4).
assert(Member:List.In row message_access_rows)by(now left).
destruct(Ybv _ _ _ _ _ Rows Member)as(pre&item&post&Where& ((_&Word) &_)).
change(Yl s msg 152=panSem.Word(Yo item))in Word.
rewrite Slot in Word;injection Word as E;subst tab.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Where;apply in_elt).
destruct(proj1 Group item In)as(Ready&Apart).
pose proof(proj1 Ready)as Base.
pose proof(Apart(n2w 88)(w2n bs+80-88)(Yo item)88 Prefix(or_introl(conj eq_refl eq_refl)))as Sep.
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
Theorem delegation_low input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=panSem.Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) ->forall a,YO1 start bs a ->memory ended a=memory gate a.
Proof.
intros D start Sys Visit At Prior Saved Time Ev Cells Fr Link Group Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended).
{ pose proof(YaP _ _ _ _ At)as C.
rewrite Run in C;cbn[snd]in C;lia. }
pose proof Group as(h&old&fresh&warm&H&_&Max&BsFit&TxFit&Fence&Message&Header&_).
assert(Lo:112<=w2n bs)by(assert(112<=w2n YG)by(vm_compute;discriminate);lia).
assert(Room:forall a,YO1 start bs a ->w2n a<scratchStart).
{ intros a A;pose proof(proj1(proj2 A));change(w2n h<=scratchStart)in Max;lia. }
assert(AwayMsg:forall a i,YO1 start bs a ->i<176 ->a<>(msg+n2w i)%w).
{ intros a i A Small Eq;pose proof(proj1(proj2 A));apply(f_equal w2n)in Eq.
rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(AwayFrame:forall a i,YO1 start bs a ->i<=192 ->a<>(child+n2w i)%w).
{ intros a i A Small Eq;pose proof(Room a A);apply(f_equal w2n)in Eq.
rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,YO1 start bs a ->memory ended a=memory u a).
{ intros u Site Ret a A.
exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)Prior Saved Root Ev Cells Fr Link Site(Room a A) (AwayMsg a 112 A ltac:(lia))(AwayMsg a 120 A ltac:(lia))Ret Tm). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg Group Run)as[(_&Site&Ret)|(arm&key&stop&copied&last&Where&Rest&Frame&Key& (Al&Gap&Copy) &Gc&Next&Ret)].
- exact(Finish gate(reached_trans _ _ _ _ _ _ At Site)Ret).
- set(owns:=Yai base key stop).
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;auto. }
assert(WarmAfter:w2n bs+80<=w2n tab)by(exact(warm_address_table_above_prefix copied bs tx msg fence first owns tab Gc(or_introl Prefix)Lo Field)).
set(observe:=fun(b:word 64)len=>b=n2w 88/\len=w2n bs+80-88).
assert(Ranges:forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tab/\w2n b+len<=scratchStart).
{ intros b len(-> & ->);change(w2n(n2w 88:word 64))with 88.
change(w2n h<=scratchStart)in Max;repeat split;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
destruct(Yd7Q copied last child tab key bs tx msg fence first owns observe Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Ranges Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&WarmKeep).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yln5 input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Visit Site Prior Saved Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&_&_&CodeKeep).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
intros a A;rewrite(Finish arm(reached_trans _ _ _ _ _ _ At Next)Ret a A).
change(memory(Yj arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(StoresKeep:memory z a=memory post a).
{ refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Link _ _ post _ z Post eq_refl Done Logic.I).
- intros i I;apply(AwayMsg a i A);cbn[List.In]in I;lia.
- intros i I;apply(AwayFrame a i A I). }
assert(Cell:YD(n2w 88)(w2n bs+80-88)a).
{ unfold YD;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7k _ _ _ A);pose proof(proj1(proj2 A));lia. }
rewrite StoresKeep,(CodeKeep a A),(WarmKeep _ _ a(conj eq_refl eq_refl)Cell).
destruct Copy as(Before&_&Keep).
unfold Yn in Before,H;rewrite H in Before;injection Before as<-.
apply Keep;left;pose proof(proj1(proj2 A));lia.
Qed.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGZ QboK Q2i Q7f QOm QDF QMR QoG Qig Ql4 Qln Qm6 QaD QZ QaL Qch Qap Qba QbO QbE Qau Qa9 Qai Qag QQ QG QaU QJ Qaf QN QT Qac QY Qah Qaw Qae Qat Qab Qan QU Qq9 QFM Qcu Qaa QcH.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem dispatch_low input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->forall a,YO1 start bs a ->memory ended a=memory en a.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some( [(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)At Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact Group).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned.
destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell).
exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(QcoW.Yj1u input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Visit AtEx Prior Saved Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word&Earlier).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split.
- rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yl;rewrite Obs;try assumption.
+right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(delegation_low input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Visit Gate Prior Saved Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as Keep.
intros a Old;change(memory(Yj ended)a=memory en a);rewrite Final,Exit,Z.
change(memory z a=memory en a);rewrite(Keep a Old).
change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Earlier a Old).
change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq.
Qed.
End QdyO.
Module QdyP.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qbk QQ QaH Qgk QJ Qab Qaj QfF QN Qby.
Import Base.
Import words.
Import Qas QT Qbk QaM QaH Qgk Qaf QJ Qab Qck QfF QN Qat QG Qbb QaO Qby QiB QQ Qib QcYc QcYd.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import QGZ.
Import Qc1 Qd4 QaH Qdds Qddq Qag Quw Qbb Qau Qck.
Lemma startup_db(start p s z x head:state 64 HostMemory.HostMemory)bs:mapped start ->reached QG.entry_call start YaA p ->reached QG.entry_call start Ycj x ->reached QG.entry_call start driver head ->reached Ycj x driver head ->evaluate(preparation,p)=(None,s) ->Yx z=Yx s ->evaluate(Yrm,z)=(None,x) ->FLOOKUP(globals p)(strlit "bs")=Some(ValWord bs) ->w2n bs<=scratchStart -> (exists nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)) -> (forall a,YO1 start bs a ->w2n a<scratchStart ->memory x a=memory p a) -> (forall a,w2n a+8<=scratchStart ->memory head a=memory x a) ->code_db start p ->code_db start head.
Proof.
intros M Rp Rx Rh XH Prep Same Store Bp Max(nib&Nib)Keep Head Db.
pose proof(YN _ _(proj1 M)_ _ Rp)as Cp.
pose proof(YN _ _(proj1 M)_ _ Rx)as Cx.
destruct(Ybr _ _ _ _ Store)as(_&Gs).
assert(G:globals x=globals s)by(rewrite Gs;exact(f_equal snd Same)).
destruct code_pins as(_&W&_&K).
refine(code_db_step start p head Db _ _ _ _ _).
- rewrite(YbH _ _ _ _ Rh),(YbH _ _ _ _ Rp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Rh),(reached_byte_order _ _ _ _ Rp);reflexivity.
- rewrite(proj2(Yaf _ _ W Ycj x driver head Cx ltac:(vm_compute;reflexivity)XH)),G.
exact(Yao _ _ W(preparation,p)Cp ltac:(vm_compute;reflexivity)_ _ Prep).
- rewrite(proj2(Yaf _ _ K Ycj x driver head Cx ltac:(vm_compute;reflexivity)XH)),G.
exact(Yao _ _ K(preparation,p)Cp ltac:(vm_compute;reflexivity)_ _ Prep).
- intros ws tab Ws Slot base len a(-> & ->)Inside;unfold YD in Inside.
destruct Db as(w&bs1&tab1&keys&nodes&ord&cap&stored&Ww&Bs&Link&Room& (Lo&Order&_) &_&_&Gap&Index).
rewrite Ws in Ww;injection Ww as<-;rewrite Slot in Link;injection Link as<-.
rewrite Bp in Bs;injection Bs as<-.
rewrite Head by lia;apply Keep;[|lia].
split;[lia|split;[lia|exists nib;split;[exact Nib|specialize(Order nib Nib);lia]]].
Qed.
End QdyP.
Module QdyQ.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QaD Qml Qju Qhe QDF QZ Qm6 QyW Qbk QaL QQ QaH Qdg Qgk Qof Qac Qbr Qig QJ Qab Qaj QZx Q4d QfF QY QN Qae Qby Qcr.
Import Base.
Import words.
Import Qaw Qah Qac Q4d Qln QaD Qml Qju Qhe QDF Qas QZ QT Qm6 Qan Qbk QaM QaH Qba Qgk Qof Qai QJ QbR Qab Qck QfF QY QN Qat QG Qaz Qae Qcr QU QaK Qam Qay Qao Qij QBU Qch Qbr QaU QZx Qby Qaa QiB QQ Qdg QyW Qib QVY QcYc QcYd.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import QdyO QGZ.
Theorem Yln6 input ctxt s0 k sys s post z x snap lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(preparation,s)=(None,post) ->lower<=clock post ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx post ->Ya z(strlit "snapshot")snap ->reached QG.entry_call start Ycj x ->opened_child_layout s child ->Yl s child 112=panSem.Word msg ->YhR s msg te ->YgJ s msg bs ->YdH s child msg ->let builder:=BuilderKeyBuffer buf in let owns:=YnU ws item bs pl rows n bo arr tx log builder fence first in Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya1 start ws ->YbY s tx ws item ->Ycm s ws bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->forall a,YO1 start bs a ->w2n a<scratchStart ->memory x a=memory s a.
Proof.
intros D start Sys Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached YaA s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(reached_trans _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:YC QG.entry_call start(lower+1))by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
  intros a Old Small.
assert(Ready:memory post a=memory s a).
{ destruct(Yaz YA preparation s)as(work&W).
destruct(YDx s post work(proj1 Ms)Prep W)as[(Data&_)|(depth&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
- now rewrite(f_equal fst Data:memory post=memory s).
- pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yl depth child 112=panSem.Word msg)by(unfold Yl;now rewrite Mem).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Record);[lia|reflexivity]).
destruct(YSN false depth finish child msg te v(proj1 Md)Ev Dom K Te Zero Call)as(dispatch&ended&val&Here&Frame&Eval&End).
pose proof(reached_trans _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(reached_trans _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(reached_trans _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&BT&TF&FM&MF&FH&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yn;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(QZx.placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Cdis&Pd).
pose proof(Yicg s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix0 Fr Ws)as Next.
pose proof(YEs s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(YicZ dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
assert(Args:YgJ dispatch msg bs)by(unfold YgJ,Yl in*;now rewrite Dt).
assert(Handle:YdH dispatch child msg)by(unfold YdH,Yl in*;now rewrite G,Dt).
assert(Slot:Yan dispatch child 112 msg)by(change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Mc);apply(Ycr dispatch child _ Mc Record); [lia|reflexivity|lia|reflexivity]. }
assert(Ord:YgY dispatch(child+n2w 168)%w).
{ apply(YvO start s depth dispatch lower child _ M(Yaa _ _ _ D)U P RootPrep ltac:(lia)Layout At Entry Here).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(YaN,dispatch)))).
{ pose proof(YaP _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
pose proof(dispatch_low input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Site Prior Saved Done Cells Record Slot Handle Args Act Order Floor Ord Eval a Old)as Keep.
rewrite(f_equal fst Data:memory post=memory finish).
rewrite(f_equal(fun u:state 64 HostMemory.HostMemory=>memory u a)End:memory finish a=memory ended a).
now rewrite Keep,Dt. }
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(Yd8c input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec&Cur&Bottom&Room).
pose proof(YMm s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(YfP(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdQ;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(YbT _ _ _ _ _ _ Ea Ew Store)as(_&_&Keep).
rewrite<-Ready,<-Mz;apply Keep;intro Eq;subst a.
rewrite Yq in Small by lia;lia.
Qed.
End QdyQ.
Module QdyR.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qb8 QT Qcb Qai QJ QY QN QG QkP.
Import words.
Import QkP Qby QaH Qai.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Import QG QaA Qak QQ QY Qdi QaX Qaq Qac Qah QaT Qaw QeV QhI QaI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qcb Qat QfS Qa9 QbX Qq9 QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Qcb Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk Qc1 QkH Qjp QgV.
Import ffi.
Import Qc4 QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL Qas Qcb Qat Qby Qai QN QT QJ Qag QU QG QQ QY QaX Qac Qah QaT Qaw Qab QbX Qq9.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qc4 Qq9 QaI QNI QYN Qb1F QQ QaH Qgk Qac QJ Qab QfF QY QN Qby.
Import Base.
Import Qaw Qas QaM Qgk Qaf QfF Qat QU Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QkP QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qcb Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qc0 Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import QsO Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qah Qaw Qlc Qaq QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qaf QG2 QHj QG Qd5 Qb8 QaH QT QU QaA Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qha QhA Qkb Qdi QzZ Qah Qaw QfF QUk QgM QbX Qq9 Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qc0 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qaf Qa3 QaP Qab QaA Qak QU.
Import Qap FrameIterationWork.
Import QY QeG Qag Qcs Qjc QcG Qby Q2V QRp QcK Qac Qaq.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QH5 QaI Qc1 QgV QiB QJZ QLT Qjp QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj Qc4 QfS QLA QFD QdO QEC QMa QaM Qdi QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QnM Qd4 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QkH QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qc0 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Qaw.
Import Q7l QbRy Qac Qah Qag QU.
Import QPP QQh Qow Qaq Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj QaA Qab QeG QaX QT Qqb Qaf QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qaf Qng Qak QaA Qpd Qgs QaI QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh Qab Qac QfW Qfp Ql5 Qa2 Qbp QaP Qjv Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QsO Qgr Qsm Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q7Y.
Import QcII QkP Qh5 QUh Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QaX Qaq QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah Qaw.
Import Qc1.
Import QXL QX6.
Import QYm.
Import QYB Qjp QYO QT4 QtR Qak Qc0 Qac QaI QeV QeP QdO Qab Qdi QdK QaQ QT Qag QU Qcb QQ Qaf QJ QN QaA QED Qat QiN Qas QG QY Qai QaT Qd4 QkH Qtp QnM Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QxA Qcpq Qb22 Qyo QXq QPz QcqK Qsj Qq2 Q7r Qhv QSB Qe8 QMn Qd5 QNp Qc4 QbY Qp1 QlG QSa.
Import QQb QcqP QcqQ QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai Qc0 QaI Qak QdK QbY Qp1 QlG Qc4 Qcb QtR QAV QeV QxA Qh5 QcqL QcqM.
Import Qc4 QAV QtR QY9 QcqI QcvS QcvU Qctd QcJ QdDs QdDt QdDu QdO Qqh QJ Qaw QaI Qai QQ QG QN QT Qaf Qac QeP.
Import Qcpy Qq5 QcvM Qyo QPz QcqK.
Import Qcb Qab QU Qa9 QaT Qat QdE8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN Qd4 Qc1 QnM ProtectedGlobal Qag QkH Qjp.
Import Qcpq Qb22 Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import QTO Qyj Qsj Qhv QSa QkP QdEB QdDo QcqE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import Qdvx.
Section Block.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let root:=QG.entry_call.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbI start high.
Hypothesis Txs:Yfe start lower.
Hypothesis BeaconLow:beacon_low_words start lower.
Hypothesis TxLow:transaction_low_words start lower.
Local Lemma M:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Local Lemma U:YC root start lower.
Proof. intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(unfold lower in Time;lia)A0). Qed.
Local Lemma P:YB root start lower.
Proof. intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(unfold lower in Time;lia)X Y). Qed.
Local Lemma Systems:Ymw start lower.
Proof. exact(Yvd input ctxt s0 k high D U0 P0 Seeds). Qed.
  Lemma transactions_low b bo arr pl rows n bs cell:reached root start YaM b ->YkN start bo pl bs cell ->YbR b bo arr pl rows n bs cell ->forall e last r,reached root start Yae e ->evaluate(Yae,e)=(Some(panSem.Return r),last) ->lower<=clock last ->low_count start b e bo arr pl rows n bs cell ->low_count start b last bo arr pl rows n bs cell.
Proof.
intros Rb Places Cat e last r A E T(C&L).
assert(Tp:YHx start bo arr pl rows n bs cell)by exact(conj Places(ex_intro _ b(conj Rb Cat))).
split;[exact(Txs bo arr pl rows n bs cell e last r Tp A E T C)|].
exact(low_kept_trans start b e last cell L(TxLow bo arr pl rows n bs cell e last r Tp A E T C)).
Qed.
  Lemma request_entry_low b site caller f args:reached root start YaM b ->lreach YaM b site caller ->YJ site f args ->lower<=clock caller ->mentions f Yuh||mentions f YuT=true ->mentions f YjF=false ->mentions f YCB=false ->mentions f Ygk=false ->mentions f fresh_tx_call=false ->mentions f YpM=false ->mentions f Yeb=false ->mentions f YDJ=false ->mentions f Yh8=false ->beacon_entered b lower/\exists w bo arr pl rows n bs cell,Yk3f s0 k b bo arr pl rows n bs cell/\reached YaM b request_site w/\ low_count start b w bo arr pl rows n bs cell/\lreach request_site w site caller.
Proof.
intros Rb L Here Time _ N1 N2 N3 N4 N5 N6 N7 N8.
change YaM with(Seq YjF Yof)in L.
destruct(Yza _ _ _ _ _ _ _ L Here N1)as(t0&Run0&L0).
rewrite(proj1 history_prefix_shape)in L0.
destruct(lreach_dec _ _ _ _ _ _ _ _ _ L0 Here)as(v&Ev&Sh&L1).
destruct(Yza _ _ _ _ _ _ _ L1 Here N2)as(h&Hash&L2).
change Yja with(Seq Ygk Yhd)in L2.
destruct(Yza _ _ _ _ _ _ _ L2 Here N3)as(s&Hist&L3).
assert(Bh:reached YaM b Yja h).
{ change YaM with(Seq YjF Yof).
eapply reached_child;[|exact(seq_right_run _ _ _ _ Hash)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ Ev Sh)].
rewrite<-(proj1 history_prefix_shape);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run0)]. }
pose proof(reached_trans _ _ _ _ _ _ Rb Bh)as Rh.
assert(Origin:exists hargs,QUh.history_cache_origin b h hargs).
{ destruct(YSJ start h M ltac:(eapply reached_child;[exact Rh|change Yja with(Seq Ygk Yhd);apply seq_left_run]))as(b1&ret&B1&Beacon&_&FrameH&Th&_).
pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
destruct history_call_is_system as(hargs&Args).
exists hargs;split;[exact Bh|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
destruct Origin as(hargs&Origin).
assert(Bs1:reached YaM b Yhd s)by(eapply reached_child;[exact Bh|change Yja with(Seq Ygk Yhd);exact(seq_right_run _ _ _ _ Hist)]).
pose proof(reached_trans _ _ _ _ _ _ Rb Bs1)as At.
pose proof(Yas _ _ _ _(Y8 _ _ _ _ L3))as Ts.
pose proof Hist as Hist1;rewrite(proj1(proj2 Origin))in Hist1.
destruct(YbP _ _ _ _ _ Hist1 Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&Tick&Es).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ Rh)Fn Look)as Eq;subst pc.
destruct(history_entry_low input ctxt s0 k high D U0 P0 Seeds BeaconLow b h hargs ls rt vs Rb Origin Rh Vals Look(YkD _ _ _ _ Hist1)rv mid Body ltac:(rewrite Es in Ts;change(clock caller<=clock mid)in Ts;lia))as(Rsys&Entered&bo&arr&pl&rows&n&bs&cell&Facts&Wcell&Bcell&_&Cm).
pose proof Facts as(Pl&Places&Sponge&Cat0).
pose proof(proj1(witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Wcell Bcell Entered))as Room.
pose proof Places as(b1&Rb1&_&_&Bsb&CSp&CellBs&SpPl&KeyLo&BlockLow).
pose proof(YeT start b b1(proj1 M)Rb Rb1)as<-.
pose proof(Yaa _ _ _ D)as B.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Cat:low_count start b s bo arr pl rows n bs cell).
{ rewrite Es;refine(low_count_frame start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo mid(set_locals(locals h)mid)_ eq_refl Cm).
exact(YI _ _ _ _ Body(path_mapped _ _ _ _ M Rsys)). }
pose proof(Yj7f start b s pl M Rb Pl At)as PlS.
  change Yhd with(Seq panLang.Skip(Seq fresh_tx_call(Seq YpM YtN)))in L3.
destruct(Yza _ _ _ _ _ _ _ L3 Here eq_refl)as(x&Sk&L4);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(Yza _ _ _ _ _ _ _ L4 Here N4)as(v1&Fresh&L5).
destruct(Yza _ _ _ _ _ _ _ L5 Here N5)as(t&Anc&L6).
assert(B1:reached YaM b(Seq fresh_tx_call(Seq YpM YtN))s).
{ eapply reached_child;[exact Bs1|];change Yhd with(Seq panLang.Skip(Seq fresh_tx_call(Seq YpM YtN)));apply seq_right_run;rewrite evaluate_eqn;reflexivity. }
assert(B2:reached YaM b(Seq YpM YtN)v1)by(eapply reached_child;[exact B1|exact(seq_right_run _ _ _ _ Fresh)]).
assert(B3:reached YaM b YtN t)by(eapply reached_child;[exact B2|exact(seq_right_run _ _ _ _ Anc)]).
pose proof(reached_trans _ _ _ _ _ _ Rb B1)as R1;pose proof(reached_trans _ _ _ _ _ _ Rb B2)as R2;pose proof(reached_trans _ _ _ _ _ _ Rb B3)as R3.
assert(FreshAt:reached root start fresh_tx_call s)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(low_count_fresh start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo lower M B U P s v1 ltac:(pose proof(Yas _ _ _ _(Y8 _ _ _ _ L5));lia)FreshAt Fresh Cat)as Cv.
pose proof(low_count_ancestor start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo v1 t(path_mapped _ _ _ _ M R2)Anc Cv)as Ct.
assert(PlT:Ya t(strlit "pl")pl).
{ unfold Ya in*;refine(eq_trans(YeO(strlit "pl")(YpM,v1)eq_refl _ _ Anc(or_introl eq_refl))_).
exact(eq_trans(YeO(strlit "pl")(fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))PlS). }
change(YtN)with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yeb Yfs)))in L6,B3.
destruct(lreach_dec _ _ _ _ _ _ _ _ _ L6 Here)as(w1&E1&S1&L7).
destruct(lreach_dec _ _ _ _ _ _ _ _ _ L7 Here)as(w2&E2&S2&L8).
assert(B4:reached YaM b(Seq Yeb Yfs)(set_var(strlit "i")w2(set_var(strlit "ptxs")w1 t))).
{ eapply reached_child;[eapply reached_child;[exact B3|exact(dec_run _ _ _ _ _ _ E1 S1)]|exact(dec_run _ _ _ _ _ _ E2 S2)]. }
set(en:=set_var(strlit "i")w2(set_var(strlit "ptxs")w1 t))in*.
pose proof(reached_trans _ _ _ _ _ _ Rb B4)as LoopAt.
assert(PlE:Ya en(strlit "pl")pl)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact PlT).
pose proof(low_count_frame start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo t en(path_mapped _ _ _ _ M R3)eq_refl Ct)as Cen.
destruct(Yza _ _ _ _ _ _ _ L8 Here N6)as(fin&Run&L9).
assert(Loop:reached root start Yeb en)by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(B5:reached YaM b Yfs fin)by(eapply reached_child;[exact B4|exact(seq_right_run _ _ _ _ Run)]).
pose proof(reached_trans _ _ _ _ _ _ Rb B5)as RootF.
pose proof(low_count_transactions start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo lower M B U P en fin(transactions_low b bo arr pl rows n bs cell Rb Places Cat0)Loop Run ltac:(pose proof(Yas _ _ _ _(Y8 _ _ _ _ L9));lia)Cen)as Cfin.
assert(PlF:Ya fin(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeO(strlit "pl")(Yeb,en)eq_refl _ _ Run(or_introl eq_refl))PlE). }
change Yfs with(Seq YDJ(Seq panLang.Skip(Seq Yh8(Seq panLang.Skip request_site))))in L9,B5.
destruct(Yza _ _ _ _ _ _ _ L9 Here N7)as(u&SetIndex&L10).
assert(B6:reached YaM b(Seq panLang.Skip(Seq Yh8(Seq panLang.Skip request_site)))u)by(eapply reached_child;[exact B5|exact(seq_right_run _ _ _ _ SetIndex)]).
pose proof(low_count_balance_index start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo fin u(path_mapped _ _ _ _ M RootF)SetIndex Cfin)as Cu.
assert(PlU:Ya u(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeO(strlit "pl")(YDJ,fin)eq_refl _ _ SetIndex(or_introl eq_refl))PlF). }
destruct(Yza _ _ _ _ _ _ _ L10 Here eq_refl)as(x&Sk&L11);rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(B7:reached YaM b(Seq Yh8(Seq panLang.Skip request_site))u)by(eapply reached_child;[exact B6|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
destruct(Yza _ _ _ _ _ _ _ L11 Here N8)as(w&Withdraw&L12).
assert(B8:reached YaM b(Seq panLang.Skip request_site)w)by(eapply reached_child;[exact B7|exact(seq_right_run _ _ _ _ Withdraw)]).
pose proof(reached_trans _ _ _ _ _ _ Rb B7)as R7.
assert(Wroot:reached root start Yh8 u)by(eapply reached_child;[exact R7|apply seq_left_run]).
destruct(Yei6 input ctxt s0 k b _ lower cell bs D Rb Rsys ltac:(pose proof(evaluate_clock _ _ _ _ Body);rewrite Es in Ts;change(clock caller<=clock mid)in Ts;lia)U P ltac:(destruct Places as(b2&Rb2&_&Wsb&_);pose proof(YeT start b b2(proj1 M)Rb Rb2)as<-;exact Wsb)Bsb)as(_&_&nib&Nib&NibC).
assert(Tb:lower<=clock b)by(pose proof(Yas _ _ _ _ Bs1);lia).
destruct(Ymg input ctxt s0 k b lower D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ pose proof(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(YN _ _(proj1 M)_ _ Rb) (eq_refl:keeps_key YaF YsS YaM=true)B7))as K1.
pose proof(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(YN _ _(proj1 M)_ _ Rb) (eq_refl:keeps_key YaF YsS YaM=true)Bh))as K2.
pose proof(YjX input ctxt s0 k _ sysbody _ D Rsys(reached_root _ _))as K3.
change(FLOOKUP(globals h)YaF=FLOOKUP(globals(YcC start))YaF)in K3.
rewrite K1,<-K2,K3;exact Nib. }
destruct Cu as((StateU&ZeroU) &LowU).
assert(Arr:w2n bs+80<=w2n arr)by(pose proof(proj1(proj1 StateU))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia).
destruct(Yj9s start u bo arr pl rows n bs cell Arr StateU)as(_&Cat48&Cat56).
destruct(Yj9I input ctxt s0 k u w lower bo arr pl rows n bs cell nib D U P Wroot Withdraw ltac:(pose proof(Yas _ _ _ _(Y8 _ _ _ _ L12));lia)PlU CSp CellBs Nu Nib NibC SpPl(Order nib Nib)KeyLo Cat48 Cat56 StateU)as(Cw&Count&_).
assert(LowW:low_kept start cell b w).
{ refine(low_kept_trans start b u w cell LowU _);intros a Spot Le.
pose proof(proj1 Spot)as(SpA&NibA&_).
pose proof(low_spot_88 start a(proj1 Spot))as A88.
assert(BsArr:w2n bs+8<=w2n arr+128)by lia.
assert(BaseA:Yj7X start u bo arr pl rows n bs a).
{ split;[exact(Yj9E u bo arr pl rows n bs cell a ltac:(lia)ltac:(lia)(proj1(proj1 StateU)))|exact(proj2(proj1 StateU))]. }
exact(proj2(proj2(Yj7b input ctxt s0 k u w lower bo arr pl rows n bs a nib D U P Wroot Withdraw ltac:(pose proof(Yas _ _ _ _(Y8 _ _ _ _ L12));lia)PlU SpA ltac:(lia)Nu(NibA nib Nib)SpPl(Order nib Nib)KeyLo Cat48 Cat56 BaseA))). }
destruct(Yza _ _ _ _ _ _ _ L12 Here eq_refl)as(x&Sk&L13);rewrite evaluate_eqn in Sk;injection Sk as<-.
split;[exact Entered|];exists w,bo,arr,pl,rows,n,bs,cell;split;[exact Facts|split;[|split;[exact(conj(conj Cw(eq_trans Count ZeroU))LowW)|exact L13]]].
eapply reached_child;[exact B8|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.
End Block.
End QdyR.
Module QdyS.
Import QeN Qef QaM Qdc ProtectedGlobal QgW QaX Qax QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz.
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
Import QG QQ QY.
Import SourceSemantics.
Import Qac.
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
Import QNq QYB QYO QT4 QtR Qp1 QbY Qac QeV QeP QdO Qab Qbs QdK Qe8 Qd5 QaQ QT QU QlG QQ QJ QN QED Qat QiN Qas QG QY Qa9 Qae QaT Qad Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh.
Import Qc3m QdO Qc3o.
Import QaYw Qp1 Qc3k QaZc QiE QaYF QeP Qc3l Qc3j.
Import Qaay.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QY QgW Qae Qad QaT QG QU Qax Qbs Qac QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaYu QlG Qc3W Qc3T Qc3Y Qc3X Qc3a Qc3b Qc3c Qc3q Qlc Qdc Q4Z Qc3x Qr5 Qc3p QQb QPz QcqJ Qq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import Q4Z Qr5 QxA Qc3x Qc3b QXq QcqK QPz QcqJ QcJ QdEE QgW.
Import QdEG.
Theorem deposit_path_low(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell lg0 m0 top:let alloc:=DecCall(strlit "dep")One(strlit "alloc")[panLang.Const(n2w 8)]YhRi in top<=w2n bo ->w2n bs+80<=w2n(YE bs) ->base_addr start=n2w sourceBase ->mapped start ->reached QG.entry_call start alloc s ->reached alloc s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached alloc s YqX t/\reached YqX t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ keeps_request_count s t bo arr.
Proof.
intros alloc TopBo KeyLo Base M Site R Catalog;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycw7 BlockAllocate(strlit "dep")[panLang.Const(n2w 8)]YhRi s sys Ms eq_refl R)as(pc&ls&sh&value&fin&Ent&Body&At&Rest).
destruct Ent as(vs&Args&Look&Tick);change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms)in Look;change(YPt BlockAllocate)with(strlit "alloc")in Look;rewrite Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Yd8 entry fin(n2w 8)(ValWord value)(proj1 Ms)eq_refl Body)as(hp&H&Grow&Hi&Eq&Mem&G)end;injection Eq as<-.
destruct Catalog as(Catalog&J0&W0).
pose proof Catalog as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(old&key&log&owner&tab&Ptr&_&_&_&_&_&_&BoArr&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yn s value)in H;unfold Yn in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
set(b:=set_var(strlit "dep")(ValWord value)(set_locals(locals s)fin))in*.
destruct(YhRj _ _ b sys Rest)as(A&R1).
destruct(YhRj _ _ _ sys R1)as(B&R2).
destruct(YhRj _ _ _ sys R2)as(C&R3).
lazymatch type of R3 with reached _ ?st _ _=>set(en:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site At)as E0;pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ E0 A)B)C)as E.
assert(Men:mapped en)by(exact(path_mapped _ _ _ _ M E)).
assert(Inv:Yd3F s en value).
{ exists value,(n2w 0),(n2w 0),(Yac value(n2w 8)).
split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
destruct(YZv en sys QaYw.request_loop YqX ltac:(discriminate)eq_refl Men R3)as(t&Run&Sub&Visit).
destruct(YhRg HostMemory.HostMemory s en t value Men Inv Run)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists t;split.
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ A(reached_trans _ _ _ _ _ _ B(reached_trans _ _ _ _ _ _ C Visit)))).
- split;[exact Sub|].
assert(Count:keeps_request_count s t bo arr).
{ intros limit(j&Small&State);exists j;split;[exact Small|].
apply(Yd3G s t bo arr j value next H State Frame);[destruct Bounds;lia| |].
- rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
- rewrite Byte;change(be fin=be s);exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
split;[|exact Count].
destruct Frame as(Globals&Keep).
assert(Top:Yn t next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 value)by exact(request_heap_aligned start s alloc M Base ltac:(vm_compute;reflexivity)Site value H).
split;[|split].
2:{ rewrite Globals,FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact J0]. }
2:{ intros a L Limit;exact(eq_trans(Keep a ltac:(lia))(W0 a L Limit)). }
apply(Yj9H start s t bo arr pl rows n bs cell value next Ms H Top).
+destruct Bounds;lia.
+intros _;exact Alv.
+exact KeyLo.
+rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
+rewrite Byte;change(be fin=be s);exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
+intros a _ Below _;exact(Keep a Below).
+intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
+exact Catalog.
Qed.
Local Lemma through_request_decl(start:state 64 HostMemory.HostMemory)k sh expr q bo arr pl rows n bs cell lg0 m0 top:w2n bs+80<=w2n(YE bs) ->mapped start -> (forall s sys,reached QG.entry_call start q s ->reached q s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached q s YqX t/\reached YqX t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ keeps_request_count s t bo arr) ->forall s sys,reached QG.entry_call start(Dec k sh expr q)s ->reached(Dec k sh expr q)s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached(Dec k sh expr q)s YqX t/\reached YqX t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ keeps_request_count s t bo arr.
Proof.
intros KeyLo M Tail s sys At R Cat.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Next)];[discriminate Bad|].
inversion Edge;subst.
destruct(Tail _ _(reached_child _ _ _ _ _ _ At Edge)Next(kept_state_frame start bo arr pl rows n bs cell lg0 m0 top KeyLo s(set_var k val s)(path_mapped _ _ _ _ M At)eq_refl Cat))as(t&To&Rest&Ct&Keep).
exists t;split;[|split;[exact Rest|split;[exact Ct|]]].
2: { intros cap C;apply Keep;exact(counted_same bo arr s(set_var k val s)cap eq_refl eq_refl eq_refl eq_refl C). }
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact To].
Qed.
Theorem request_deposit_low(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell lg0 m0 top:top<=w2n bo ->w2n bs+80<=w2n(YE bs) ->base_addr start=n2w sourceBase ->mapped start ->reached QG.entry_call start Yg5 s ->reached Yg5 s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached Yg5 s YqX t/\reached YqX t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ keeps_request_count s t bo arr.
Proof.
intros TopBo KeyLo B M;revert s sys.
do 3(apply through_request_decl;[exact KeyLo|exact M|]).
intros s sys;apply(deposit_path_low start s sys bo arr pl rows n bs cell lg0 m0 top TopBo KeyLo B M).
Qed.
Section RequestSuffix.
Local Abbreviation F:=HostMemory.HostMemory.
Context(start:state 64 F)(lower:N)(bo arr pl rows n bs cell lg0:word 64)(m0:word 64 ->word_lab 64)(top:N).
Hypothesis TopBo:top<=w2n bo.
Local Definition catalog(s:state 64 F):= (low_kept_state start bo arr pl rows n bs cell lg0 m0 top s).
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Hypothesis BlockLow:w2n(YE bs)<=w2n bo.
Hypothesis Base:base_addr start=n2w sourceBase.
Local Abbreviation counted s cap:=(YrF s bo arr cap).
Local Definition inv(s:state 64 F)cap:=forall t:state 64 F,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->counted t cap/\catalog t.
Local Lemma use_inv s cap:inv s cap ->counted s cap/\catalog s.
Proof. intro I;exact(I s eq_refl eq_refl eq_refl eq_refl). Qed.
Local Lemma put_inv s cap:mapped s ->counted s cap ->catalog s ->inv s cap.
Proof.
intros M Count Cat t W G A B;assert(M0:mapped s)by exact M;split;[exact(counted_same bo arr s t cap W G A B Count)|].
destruct Cat as(Cat&J0&W0);split;[|split;[now rewrite G|intros a L E;rewrite W;exact(W0 a L E)]].
pose proof Cat as(((_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_) &_) &_).
destruct Journal as(h&key&log&owner&tab&H&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H';unfold Yn in H,H';rewrite H' in H,Alloc;injection Alloc as<-.
refine(Yj9H start s t bo arr pl rows n bs cell hp hp M H' ltac:(unfold Yn;now rewrite G) (conj(N.le_refl _)(proj2 Range)) (fun A=>A)KeyLo A B _ _ Cat).
- intros a _ _ _;now rewrite W.
- intros nm _;now rewrite G.
Qed.
Theorem request_suffix_low:mapped start ->w2n pl+64<=w2n bo -> (forall s sys,reached QG.entry_call start checked_body s ->reached checked_body s sysbody sys ->lower<=clock sys ->catalog s ->catalog sys) -> (forall cap s t rv,cap<=4 ->reached QG.entry_call start checked_body s ->evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->catalog s ->counted t cap/\catalog t) ->forall s sys,reached QG.entry_call start YqX s ->reached YqX s sysbody sys ->lower<=clock sys ->counted s 0 ->catalog s ->catalog sys.
Proof.
intros M Earlier Inside Returned.
assert(Stable:forall s t cap,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->inv s cap ->inv t cap).
{ intros s t cap W G A B I z Wz Gz Az Bz;apply I;congruence. }
assert(Checked:forall cap key args q,cap<=4 ->YhRl start lower inv catalog cap q ->YhRl start lower inv catalog cap(DecCall key One(strlit "process_checked_system_transaction")args q)).
{ intros cap key args q Bound Tail.
apply(YhRn start lower inv Stable M catalog _ _ _ _ _ _[(strlit "target",One)]checked_body One).
- vm_compute;reflexivity.
- intros s sys At Reach Cut I;exact(Inside s sys At Reach Cut(proj2(use_inv s cap I))).
- intros s ls sh t rv e _ _ At Run Cut I;destruct(use_inv e cap I)as(C&V).
destruct(Returned cap e t rv Bound At Run Cut C V)as(Ct&Vt).
exact(put_inv t cap(YI _ _ _ _ Run(path_mapped _ _ _ _ M At))Ct Vt).
- exact Tail. }
assert(Guard:forall cap g args,cap<8 ->YhRk start lower inv cap(cap+1)(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)).
{ intros cap g args Bound s t At Run Cut I;destruct(use_inv s cap I)as(C&V).
pose proof(path_mapped _ _ _ _ M At)as Ms;apply(put_inv t(cap+1)(YI _ _ _ _ Run Ms)).
- exact(YhR7 s t bo arr cap g args Ms Bound C Run).
- exact(QdEG.guarded_append_kept start bo arr pl rows n bs cell lg0 m0 top KeyLo BlockLow Earlier TopBo s t cap g args Ms Bound C(request_heap_aligned start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)At)V Run). }
assert(Tail:YhRl start lower inv catalog 0 YqX).
{ repeat first[eapply(YhRm start lower inv M catalog);[discriminate|reflexivity|apply Guard;lia|] |apply Checked;[lia|]].
apply(YhRo start lower inv M catalog);reflexivity. }
intros s sys At Reach Cut C V;exact(Tail s sys At Reach Cut(put_inv s 0(path_mapped _ _ _ _ M At)C V)).
Qed.
End RequestSuffix.
Theorem request_body_low(start s sys:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell lg0 m0 top:top<=w2n bo ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)<=w2n bo ->base_addr start=n2w sourceBase ->mapped start ->w2n pl+64<=w2n bo -> (forall e dest,reached QG.entry_call start checked_body e ->reached checked_body e sysbody dest ->lower<=clock dest ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top e ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top dest) -> (forall cap e t rv,cap<=4 ->reached QG.entry_call start checked_body e ->evaluate(checked_body,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->YrF e bo arr cap ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top e ->YrF t bo arr cap/\low_kept_state start bo arr pl rows n bs cell lg0 m0 top t) ->reached QG.entry_call start Yg5 s ->reached Yg5 s sysbody sys ->lower<=clock sys ->YrF s bo arr 0 ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top sys.
Proof.
intros TopBo KeyLo BlockLow Base M Pl Inside Ret At Reach Cut C V.
destruct(request_deposit_low start s sys bo arr pl rows n bs cell lg0 m0 top TopBo KeyLo Base M At Reach V)as(t&To&Rest&Cat&Count).
exact(request_suffix_low start lower bo arr pl rows n bs cell lg0 m0 top TopBo KeyLo BlockLow Base M Pl Inside Ret t sys(reached_trans _ _ _ _ _ _ At To)Rest Cut(Count 0 C)Cat).
Qed.
End QdyS.
Module QdyT.
Import QeN Qef QaM Qdc ProtectedGlobal Qhy QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qai.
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
Import QG QQ QY.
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
Import QNq QYB QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU QlG QQ Qc4 QJ QN QED Qat QiN QaE QZ Qas QG QY Qa9 Qai QaT Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh.
Import Qc3m QdO Qc3o.
Import QaYw Qp1 Qc3k QaZc QiE QaYF QeP Qc3l.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QY Qhy Qah QaT QG Qaw QU Qac QaX Qb8 QeV Qd5 Qe8 Qab QdK Qc4 QaI Qai QaYc QaNd QaYu QlG Qc3W Qc3T Qc3Y Qc3X Qc3a Qc3c Qc3q QZ Qlc Qdc Q4Z Qc3x Qr5 Qc3p QaE QQb QPz QcqJ Qq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import QkP Qc3r Q4Z Qr5 QaE QxA Qc3x Qhv QcvZ QXq QcqK QPz QcqJ QcJ Qyo QdED QdEE QdEA QpQ.
Import QdEG QdyS.
Theorem reached_request_low input ctxt s0 k high b s t bo arr pl rows n bs cell log top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->YjMv start(high+1) ->YkN start bo pl bs cell ->reached QG.entry_call start YaM b ->reached YaM b Yg5 s ->reached Yg5 s sysbody t ->high+1<=clock t ->top<=w2n bs ->Yk4F start top ->Yl s bo 64=panSem.Word(n2w 0) ->Ylr start s bo arr pl rows n bs cell ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ylr start t bo arr pl rows n bs cell/\ forall a,QpQ.Yc1 start a ->w2n a+24<=top ->memory t a=memory s a.
Proof.
intros D start U0 P0 Seeds Inputs Places Rb0 Path Run Cut TopBs TopReady Zero State Log.
pose proof(YjMw input ctxt s0 k high D U0 P0 Seeds Inputs)as Systems.
pose proof Places as(b1&Rb&Pl&Ws&Bs&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(YeT start b b1(proj1 M)Rb0 Rb)as<-.
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Path)as At.
assert(Tb:high+1<=clock b)by(pose proof(Yas _ _ _ _ Path);pose proof(Yas _ _ _ _ Run);lia).
destruct(Ymg input ctxt s0 k b(high+1)D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
pose proof(proj1(proj1 State))as Cat.
assert(Geo:w2n(YE bs)+64<=w2n log/\w2n log+YP<=w2n bo/\w2n pl+64<=w2n bs).
{ pose proof Cat as((Bs1&_&PlB&_) & (idx&h&key&j&block&tab&_&Sk&J1&_&_&K1&K2&_) &_).
destruct(request_output_ancestor start s(proj1 M)At)as(out&Out&Site).
destruct(Yo3 input ctxt s0 k out Yg5 s D Out Site)as(bs0&Bs0&Ad).
rewrite Bs1 in Bs0;injection Bs0 as<-;rewrite Ad in Sk;injection Sk as<-.
rewrite Log in J1;injection J1 as<-;exact(conj K1(conj K2 PlB)). }
destruct Geo as(G1&G2&G3).
pose(m0:=memory s).
assert(Ks:low_kept_state start bo arr pl rows n bs cell log m0 top s)by exact(conj State(conj Log(fun a _ _=>eq_refl))).
assert(Ext:forall e,reached QG.entry_call start checked_body e ->ext_keeps_state start bo arr pl rows n bs cell log m0 top e(high+1)).
{ intros e AtC x y w Direct Visit RunX CutX(Sx&Jx&Wx).
destruct(YOn start e checked_body(proj1 M)eq_refl eq_refl AtC)as(out&Out&Site).
destruct(Yj9c input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell D Out Site U P SpPl Order Low KeyLo Direct Visit RunX CutX Sx)as(Sy&Ly).
split;[|exact Ly].
pose proof(path_mapped _ _ _ _ M AtC)as Me.
split;[exact Sy|split].
+destruct Direct as(mid&ls&rt&Fresh&Ent& ->).
refine(eq_trans(journal_run(Yh guestFn_ext_code_of)_ y _ _ ltac:(vm_compute;reflexivity)RunX)_).
*exact(proj1(path_mapped _ _ _ _ Me Visit)).
*change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
rewrite(journal_run Qc4.fresh_tx_call e mid _(proj1 Me)ltac:(vm_compute;reflexivity)Fresh);exact Jx.
+destruct(YhRu start e x(high+1)bo arr pl rows n bs cell M Base U P ltac:(pose proof(evaluate_clock _ _ _ _ RunX);pose proof(Yas _ _ _ _ Visit);lia)AtC Direct(proj1(proj1 Sx))Low)as(tx&lg&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj9b start e target M Base AtC Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Lown).
intros a L H;refine(eq_trans(checked_ext_keeps_low input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target log top D Out Site U P Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX Sx Jx TopBs a L H)(Wx a L H)).
}
refine((fun V:low_kept_state start bo arr pl rows n bs cell log m0 top t=>conj(proj1 V)(proj2(proj2 V)))_).
refine(request_body_low start s t(high+1)bo arr pl rows n bs cell log m0 top ltac:(lia)KeyLo ltac:(lia)Base M ltac:(lia)_ _ At Run Cut(YhS4 s bo arr pl rows n bs cell(n2w 0)Cat Zero)Ks).
- intros e dest AtC PathC T C;exact(checked_prefix_kept start bo arr pl rows n bs cell log m0 top KeyLo e dest(high+1)M Base U P(Ext e AtC)AtC PathC T C).
- intros cap e f rv Small AtC RunC CutC Ce Ke.
refine(low_checked_return_kept input ctxt s0 k e f(high+1)rv bo arr pl rows n bs cell log m0 top cap D KeyLo AtC RunC CutC U P(Ext e AtC)_ Ce Ke).
intros q g w Vq Eq Tq Cq(Sq&Jq&Wq).
pose proof(reached_trans _ _ _ _ _ _ AtC Vq)as Rq.
destruct(Systems bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj9M input ctxt s0 k b q g w(high+1)bs pl rows n bo arr cell D U P Rb Pl Rq Eq Tq ltac:(lia)Low KeyLo Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq)))as(Sg&Gf).
destruct(Inputs bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(_&Operand).
split;[|split;[exact Sg|split]].
+destruct Cq as(idx&Bound&Out);exists idx;split;[exact Bound|].
exact(YPv g bo arr pl rows n bs cell idx(proj1(proj1 Sg))(eq_trans Gf(YeeM q bo arr idx Out))).
+rewrite(journal_run sysbody q g _(proj1(path_mapped _ _ _ _ M Rq))ltac:(vm_compute;reflexivity)Eq);exact Jq.
+intros a L H;exact(eq_trans(system_call_keeps_low input ctxt s0 k high D U0 P0 Seeds Inputs bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq top TopBs TopReady a L H)(Wq a L H)).
Qed.
End QdyT.
Module QdyU.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qb8 QT Qai QJ QY QN QG QkP.
Import words.
Import QaiF QkP Qby QaH Qaz Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Import QG Qak QQ QY QgW QaX Qaq Qac Qah QaT Qbs QeV QhI QaI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qat QfS Qa9 QbX QtT QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL Qas Qav Qat Qaz Qby Qai QN QT QJ QG QQ QY QaX Qac Qah QaT Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import Qaz QaI QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QY QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qaz Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QkP QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import Qaz.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import QsO Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qbs Qah Qlc Qaq QCF Quj QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qav QG2 QHj QG Qd5 Qb8 QaH QT Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qha QhA Qkb QzZ Qah QfF QUk QgM QbX Qbs Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X Qaz QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab Qak.
Import Qap FrameIterationWork.
Import QY QeG Qcs Qjc QcG Qby Q2V QRp QcK Qac Qaq.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI Qbs QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS Qaz QLA QFD QdO QEC QMa QaM QgW QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Q7l QbRy Qac Qah.
Import QPP QQh Qow Qaq Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak Qpd Qgs QaI Qaz QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh Qab Qac QfW Qfp Ql5 Qa2 Qbp QaP Qjv Qah QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QsO Qgr Qsm Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q4Z Q7Y.
Import QcII Qaz QkP Qh5 Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QgW QaX Qaq QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qak Qac QaI QeV QeP QdO Qab Qbs QdK QaQ QT QQ QJ QN QED Qat QiN Qas QG QY Qai QaT Qav Qtp Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QxA QXq QPz QcqK Qsj Qq2 Q7r Qhv QSB Qe8 Qd5 QbY Qp1 QlG QSa.
Import QQb QcqP QG QJ QN QT QQ Qac QY Qah Qbs Qai QaI Qak QdK QbY Qp1 QlG QtR QAV QeV Qav QxA Qh5 QcqL QcqM.
Import QAV QtR QY9 QcqI QcvS QcvU Qctd QcJ QdDs QdDt QdDu QdO Qqh QJ QaI Qai QQ QG QN QT Qac QeP.
Import Qcpy Qq5 QcvM QPz QcqK.
Import QcvZ Qab Qa9 QaT Qat QdE8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN ProtectedGlobal.
Import Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import Qyj Qsj Qhv QSa QkP QdEB QdDo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import Qdvx QdyR QdyT QdyM Qdds QdEG SiteTracker QdDo.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Lemma count_request_entry_frame(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:w2n bs+80<=w2n(YE bs) ->mapped s ->reached request_site s sysbody sys ->count_state start s bo arr pl rows n bs cell ->exists en,reached request_site s Yg5 en/\reached Yg5 en sysbody sys/\count_state start en bo arr pl rows n bs cell/\memory en=memory s.
Proof.
intros KeyLo M R(Cat&Z);destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&u&E&Next)];[discriminate Bad|].
change request_site with(Seq Yuh YuT)in E;inversion E;subst.
- destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&v&In&Rest)];[discriminate Bad|].
unfold Yuh in In;inversion In;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "process_general_purpose_requests")=Some([],(Yg5,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact In]|].
split;[exact Rest|split;[split;[|exact Z]|reflexivity]].
exact(request_state_frame start u(set_locals ls(dec_clock u))bo arr pl rows n bs cell KeyLo M eq_refl Cat).
- pose proof(YaR _ _(proj1 header_excludes_system)YuT _ _ _(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ s)E)))eq_refl Next)as Bad;discriminate Bad.
Qed.
Lemma request_system_db input ctxt s0 k high b w sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->YjMv start(high+1) ->Yfe start(high+1) ->beacon_low_words start(high+1) ->transaction_low_words start(high+1) ->reached QG.entry_call start YaM b ->lreach YaM b request_site w ->reached request_site w sysbody sys ->high+1<=clock sys ->code_db start sys.
Proof.
intros D start U0 P0 Seeds Inputs Txs BeaconLow TxLow Rb L Path Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Tc:high+1<=clock w)by(pose proof(Yas _ _ _ _ Path);lia).
assert(L0:lreach YaM b Yuh w)by(eapply lrs;[exact L|apply l_seql]).
assert(Here:YJ Yuh(strlit "process_general_purpose_requests")[])by(split;reflexivity).
destruct(QdyR.request_entry_low input ctxt s0 k high D U0 P0 Seeds Txs BeaconLow TxLow b Yuh w _[]Rb L0 Here Tc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))as(Entered&x&bo&arr&pl&rows&n&bs&cell& (_&Places&_) &Rw& (Cw&LowW) &Lw).
assert(w=x)as ->.
{ change request_site with(Seq Yuh YuT)in Lw.
destruct(lreach_seq _ _ _ _ _ _ _ Lw Here)as[A|(t&_&A)]; [exact(proj2(lreach_plain _ _ _ _ _ A))|pose proof(Y5N _ _ _ _ _ _ A Here)as No;vm_compute in No;discriminate No]. }
pose proof Places as(b1&Rb1&_&Ws&Bsb&_&_&_&KeyLo&BlockLow).
pose proof(YeT start b b1(proj1 M)Rb Rb1)as<-.
destruct(count_request_entry_frame start x sys bo arr pl rows n bs cell KeyLo(path_mapped _ _ _ _(path_mapped _ _ _ _ M Rb)Rw)Path Cw)as(en&Ren&Way& (Se&Ze) &Mem).
pose proof(proj1(proj1 Se))as(_& (i&h&key&log&o&tab&_&_&Log&_) &_).
destruct(Qdvx.witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws Bsb Entered)as(Room&Top).
destruct(reached_request_low input ctxt s0 k high b en sys bo arr pl rows n bs cell log(w2n cell+40)D U0 P0 Seeds Inputs Places Rb(reached_trans _ _ _ _ _ _ Rw Ren)Way Cut ltac:(lia)Top Ze Se Log)as(_&Keep).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
refine(system_code_from_low input ctxt s0 k b(high+1)sys cell D U P Rb(reached_trans _ _ _ _ _ _ Rw Path)Ws Entered _).
intros a Spot Le;rewrite(Keep a(proj1 Spot)ltac:(lia)),Mem;exact(LowW a Spot Le).
Qed.
End QdyU.
Module QdyV.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qb8 QT QJ QN QG.
Import words.
Import QaiF Qby QaH.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Import QG Qak QQ QgW QaX Qac QaT Qbs QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qat QfS Qa9 QbX Qq9 QtT QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qc4 QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas Qav Qat Qby QN QT QJ QG QQ QaX Qac QaT Qab QbX Qq9 QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import Qc4 Qq9 QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qby QiB QcYc QcYd QT QQ QaH Qac QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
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
Import Q4J.
Import QsO Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qbs Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qav QG2 QHj QG Qd5 Qb8 QaH QT Qap QN QQ Qum QbM QiZ Qab.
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
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qbs Qq9 Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab Qak.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA Qbs QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj Qc4 QfS QLA QFD QdO QEC QMa QaM QgW QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel QIS.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Q7l QbRy Qac.
Import QPP QQh Qow Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak Qpd Qgs QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq Qkh Qab Qac QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QsO Qgr Qsm Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q4Z Q7Y.
Import QcII Qh5 Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QgW QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qak Qac QeV QeP QdO Qab Qbs QdK QaQ QT QQ QJ QN QED Qat QiN Qas QG QaT Qav Qtp Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QxA QXq QPz QcqK Qsj Qq2 Q7r QSB Qe8 QMn Qd5 Qc4 QbY Qp1 QlG QSa.
Import QQb QcqP QG QJ QN QT QQ Qac Qbs Qak QdK QbY Qp1 QlG Qc4 QtR QAV QeV Qav QxA Qh5 QcqL QcqM.
Import Qc4 QAV QtR QY9 QcqI QcvS QcvU Qctd QcJ QdDs QdDt QdDu QdO Qqh QJ QQ QG QN QT Qac QeP.
Import Qcpy Qq5 QcvM QPz QcqK.
Import Qab Qa9 QaT Qat QdE8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN ProtectedGlobal.
Import Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import Qyj Qsj QSa QdEB QdDo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import SiteTracker Qe8 QdK QlG Qp1.
Section Routes.
Context(b sys:state 64 HostMemory.HostMemory).
Local Abbreviation body0:=(Yh guestFn_process_unchecked_system_transaction).
Definition branches:=memory sys=memory b \/ (exists h,reached YaM b Yja h/\ reached Yja h body0 sys/\ memory sys=memory h) \/exists w,lreach YaM b request_site w/\reached request_site w body0 sys.
Definition locates(p:prog 64):=forall s,mapped s ->lreach YaM b p s ->reached p s body0 sys ->branches.
Lemma Yln7 p q:Seq p q<>body0 ->excludes_site YKa YY7 p=true ->locates q ->locates(Seq p q).
Proof.
intros Diff No Continue s M L R.
destruct(YZv s sys p q Diff No M R)as(t&Run&Rt&At).
exact(Continue t(path_mapped _ _ _ _ M At)(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Run))Rt).
Qed.
Lemma Yln8 key sh e q:locates q ->locates(Dec key sh e q).
Proof.
intros Continue s M L R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst;apply(Continue(set_var key val s));[exact M|eapply lrs;[exact L|apply l_dec;[assumption|reflexivity]]|exact Rest].
Qed.
Lemma call_to args q: (forall s,lreach YaM b(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)q)s ->reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)q)s body0 sys ->memory sys=memory s ->branches) ->locates q ->locates(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)q).
Proof.
intros Here Continue s M L R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst.
- assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body0,One)))by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(part&z&CE&Body)];[discriminate Bad|].
inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(Here _ L R);lazymatch type of Body with reached _ ?en _ _=>rewrite<-(Ycu4 en sys(proj1 M)Body);reflexivity end.
- apply(Continue t);[eapply path_mapped;[exact M|eapply reached_child;[apply reached_root|exact E]]|eapply lrs;[exact L|apply l_seqr;assumption]|exact Rest].
Qed.
Lemma Yln9:locates Yja.
Proof.
change Yja with(Seq Ygk Yhd).
destruct history_call_is_system as(args&A);rewrite A.
apply call_to.
- intros h L R W;right;left;exists h;change Yja with(Seq Ygk Yhd);rewrite A;exact(conj(Y8 _ _ _ _ L)(conj R W)).
- change Yhd with(Seq panLang.Skip(Seq Qc4.fresh_tx_call(Seq YpM YtN))).
do 3(apply Yln7;[discriminate|reflexivity|]).
change YtN with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yeb Yfs))).
do 2 apply Yln8.
change Yfs with(Seq YDJ(Seq panLang.Skip(Seq Yh8(Seq panLang.Skip request_site)))).
do 5(apply Yln7;[discriminate|reflexivity|]).
intros w _ L R;right;right;exists w;auto.
Qed.
Lemma YlnA:mapped b ->reached YaM b body0 sys ->branches.
Proof.
intros M R.
change YaM with(Seq YjF Yof)in R.
rewrite(proj2 beacon_call_shape)in R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst.
- destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(part&z&CE&Body)];[discriminate Bad|].
inversion CE;subst.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body0,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
left;lazymatch type of Body with reached _ ?en _ _=>rewrite<-(Ycu4 en sys(proj1 M)Body);reflexivity end.
- assert(L:lreach YaM b Yof t).
{ change YaM with(Seq YjF Yof);rewrite(proj2 beacon_call_shape);eapply lrs;[apply lr0|apply l_seqr;assumption]. }
assert(H:locates Yof).
{ rewrite(proj1 history_prefix_shape);apply Yln8;apply Yln7;[discriminate|exact(proj1(proj2 history_prefix_shape))|exact Yln9]. }
apply(H t);[eapply path_mapped;[exact M|eapply reached_child;[apply reached_root|exact E]]|exact L|exact Rest].
Qed.
End Routes.
End QdyV.
Module QdyW.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qb8 QT Qai QJ QY QN QG QkP.
Import words.
Import QaiF QkP Qby QaH Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QG QQ QY QgW QaX Qac Qah QaT QeV QhI QaI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qat QfS Qa9 QbX QtT QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL Qas Qat Qby Qai QN QT QJ QG QQ QY QaX Qac Qah QaT Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QaI QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QY QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QkP QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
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
Import QsO Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qah Qlc QCF Quj QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG Qd5 Qb8 QaH QT Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7 Qvr.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qha QhA Qkb QzZ Qah QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QY QeG Qcs Qjc QcG Qby Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QgW QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy Qac Qah.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QaI QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qiq Qkh Qab Qac QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv Qah QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QsO Qgr Qsm Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q4Z Q7Y.
Import QcII QkP Qh5 Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QgW QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qac QaI QeV QeP QdO Qab QdK QaQ QT QQ QJ QN QED Qat QiN Qas QG QY Qai QaT Qtp Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QxA QXq QPz QcqK Qsj Qq2 Q7r Qhv QSB Qe8 Qd5 QNp QbY Qp1 QlG QSa.
Import QQb QcqP QG QJ QN QT QQ Qac QY Qah Qai QaI QdK QbY Qp1 QlG QtR QAV QeV QxA Qh5 QcqL QcqM.
Import QAV QtR QY9 QcqI QcvS QcvU Qctd QcJ QdDs QdDt QdDu QdO Qqh QJ QaI Qai QQ QG QN QT Qac QeP.
Import Qcpy Qq5 QcvM QPz QcqK.
Import Qab Qa9 QaT Qat QdE8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN ProtectedGlobal.
Import Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import Qyj Qsj Qhv QSa QkP QdE9 QdEB QdDo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdeX QcJ QNp Qdds Qdvx QdyM Qdy5 QdyU QdyV QdE9.
Theorem system_database input ctxt s0 k high b sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yfe start(high+1) ->transaction_low_words start(high+1) ->reached QG.entry_call start YaM b ->reached YaM b sysbody sys ->high+1<=clock sys ->code_db start sys.
Proof.
intros D start U0 P0 Seeds Txs TxLow B R Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R0 Call Entry T A0;exact(U0 p st f args bd ls sh Full R0 Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R0 T X Y;exact(P0 tag st scratch frame R0 ltac:(lia)X Y). }
destruct(YlMW input ctxt s0 k b sys(high+1)D U P B R Time)as(cell&bs&lo&hi&_&Ws&_).
pose proof(beacon_low_words_hold input ctxt s0 k high D U0 P0 Seeds)as Beacon.
destruct(YlnA b sys(path_mapped _ _ _ _ M B)R)as[Same|[(h&Bh&Hs&W)|(w&L&Path)]].
- refine(system_code_from_low input ctxt s0 k b(high+1)sys cell D U P B R Ws(ex_intro _ sys(conj R Time))_).
intros a _ _;now rewrite Same.
- pose proof(reached_trans _ _ _ _ _ _ B Bh)as Rh.
assert(Rc:reached QG.entry_call start Ygk h).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change(reached(Seq Ygk Yhd)h Ygk h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(YSJ start h M Rc)as(b1&ret&B1&Run&_&FrameH&Th&_).
pose proof(YeT start b b1(proj1 M)B B1)as<-.
assert(TH:high+1<=clock h)by(pose proof(Yas _ _ _ _ Hs);lia).
destruct(Qdvx.beacon_return input ctxt s0 k high D Beacon b ret cell B Ws Run ltac:(lia))as(Entered&Keep).
refine(system_code_from_low input ctxt s0 k b(high+1)sys cell D U P B R Ws Entered _).
intros a Spot Le;rewrite W,<-(Keep a Spot Le);exact(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)FrameH).
- exact(request_system_db input ctxt s0 k high b w sys D U0 P0 Seeds(Yk4D input ctxt s0 k high D U0 P0 Seeds)Txs Beacon TxLow B L Path Time).
Qed.
End QdyW.
Module QdyX.
Import QdO QlT QcDB Qcoe Qcof Qby QaH Qaz Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QG Qaj Qam QY Qbw QgW Qhy QaX.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QZ Qan QhI QaI QbY Qb8 Qd5 Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT QtV QfF Qgk Qij QaG Qap.
Import QVY Qd8 Qee.
Import extra.
Import option.
Import QbM QaQ Qcb Qas Qt5.
Import SiteTracker QaO QaK.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ Qww.
Import QUk Q4Z Qaa QaO QaK Qam QcDB QcoS Qij QVY QY4 QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ Qcb Qbw QeF Qat Qaz Qby QN QT QJ QU QG QY QaX Qac QaT Qaw Qan Qab QbX QtT QtV.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qaz QaI QNI QYN Qb1F QZ QaH Qgk Qac QJ Qab Qaj QfF QY QN Qby.
Import Base.
Import Qaw Qas QZ Qan QaM Qgk QfF Qat Qaz QU QaK Qam QaO Qij Qby QiB QVY QcYc QcYd QT Qaa QaG QaH Qac Qd8 QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qas QZ QaG Qd8 Qat QiB Qab QN QT QJ QaH QG Qaj QZg Qcoi Q4Z Qaa QaO QaK Qam QcoS Qij QVY QY4 QNI Qb8 Qap QcDB Qcos QjX Qcot.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition system_entry_ready(start sys:state 64 HostMemory.HostMemory):=exists bo arr pl rows n bs cell,YbR sys bo arr pl rows n bs cell/\YdM start sys bs arr/\ w2n bs+80<=w2n(YE bs) /\w2n cell+8<=w2n bs/\ (forall b pl0,reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl0 ->pl0=pl).
  Import Qaa.
Import Qij Qg2 QtU Qpy QY.
Import QaI Qbw Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qaj.
Import asm.
Import QU QiB QaM QaX QZ Qa2 Qa7 Qaj Qam Qbe QbX QaO QaK Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw Qam QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaa Qaj Qab QaH QG.
Import SourceSemantics.
Import QaK QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB QaO QaK Qdx QY QAR Qbw QcTJ Qac Qa2 Qd8 Qcy Qb6 Qaw QU QeW QcoQ QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Import QcyL QaX QGP.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdxU Qcn QcR Qej Qb6 Qcy QbL.
Import Qdy3 Qdy4 QdyA Qddq QdyB QdyD QdyC QdEB QdyE QdyH QdyJ QdyK QZg QcyS Qej QdFo QdBZ QdBo Qdlz QjX QfF QaH QcJ QdyN QdyP QdyQ QdyW Qdvy QdIG Qcpj Qyo Qdvx QTY.
Theorem first_heads_database:first_heads_code.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ Yei process_database)))).
intros input ctxt s0 k(D&Facts& ((Transfer&Meter) &Runs&_) &Db)start head At Time Open.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb start(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call start 0 U0 P0)as(U1&P1).
destruct(Ycd QG.entry_call start(0+1)U1 P1)as(U&P).
destruct(Meter 0 U1 P1)as(((_&_&Later) &Cuts) &_).
destruct(Cuts(N.le_0_l _))as((Seeds& (Systems&Txs&Rest&_) &_) &_).
assert(Seeds2:YbI start(1+1))by(intros high H;apply Seeds;lia).
pose proof(Yas _ _ _ _ At)as Tk;change(clock head<=k)in Tk.
destruct(Meter 1 U P)as(((Prior&_) &Cuts2) &_).
destruct(Cuts2 ltac:(change(1<=k);lia))as(_&Setters&Auth&_).
destruct(Yln4 start head(proj1 M)At)as(x&y&Rx&Run&Eq&XH&Tx&Ty).
destruct(Yj2L input ctxt s0 k x 2 D U P Rx)as(p&s&o&child&t&msg&Rp&Prep&Txs0& (z&Store&Same& (snap&Snap)) &Ro&Msg&Ep&Cases).
destruct Cases as[C|[I|(sc&Rc&Mc&Tpc&ScP&Lay)]].
- exact(created_launch_database input ctxt s0 k 1 x y p head msg D U P Seeds2 Systems Txs Rest Setters Auth(Transfer 2 U P)At Rx Run Eq ltac:(lia)Time C XH Db).
- exact(ordinary_launch_database input ctxt s0 k 1 x y p head msg D U P Seeds2 Systems Txs Rest Setters Auth(Transfer 2 U P)At Rx Run Eq ltac:(lia)Time I XH Db).
- set(lower:=2:N).
assert(L:lower<=clock head)by exact Time.
clear Base.
destruct(Runs 0(N.le_0_l _)U1 P1)as(_&Work0).
destruct(Runs 1 ltac:(change(1<=k);lia)U P)as(Returns&_).
pose proof(Qdvy.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U P Seeds2 Prior Returns Work0)as TxLow.
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
destruct(YedQ input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys&ready&Rs&Rr&Fr&_).
pose proof(reached_trans _ _ _ _ _ _ Rr(YdD _ _ _ _ _ Fr))as Rsc.
pose proof(reached_trans _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(Yas _ _ _ _ Child)as Tps.
destruct(YkJY input ctxt s0 k 1 sys D U P Systems Txs Rs ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&Cat&Cache&Lo&CellFit&Paid).
destruct(Yj6d input ctxt s0 k sys lower D U P Rs ltac:(lia))as(b&first0&B&F0&Frame0&_&Cases0).
assert(Bsys:reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct Cases0 as[<-|(rv&mid&t0&_&_&_&Tail&Path)];[exact F0|].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);exact(reached_trans _ _ _ _ _ _ Tail Path). }
pose proof(Yas _ _ _ _ Bsys)as Tbs.
destruct(Ymg input ctxt s0 k b lower D U P ltac:(lia)B)as(pl0&_&_&_&_&_&_&Pl0&_).
pose proof(Paid b pl0 B Pl0)as ->.
pose proof(system_database input ctxt s0 k 1 b sys D U1 P1 Seeds Txs TxLow B Bsys ltac:(lia))as Ds.
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)as(fence&first&te&tab&ak&Facts&TabLow&TabGap&Layout&_&Link&Handle&Links&tx&log&buf&EndTx&J&KB&world&item&Work&Origin&Cached&Pl&Gap&Group&Gaps&Prefix&KeepP&To24&Packet&FirstEq&TsSc&Rollback&LinksOpen).
pose proof(proj1(proj1 Cat))as Bs.
pose proof(proj1 Work)as Low.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab0&_&_&_&_&Eq0&End&_).
unfold Yl in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
pose proof(Yln6 input ctxt s0 k sys p s z x snap lower child bs pl rows n bo arr tx log buf msg te fence first world item(n2w 0)D Rs Child U P Prep ltac:(lia)Store Same Snap Rx Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Handle Group(conj Lo EndTx)ltac:(lia)Bs Work Cached Pl(fun b len Seg=>proj1(Gap b len Seg)) (Prefix(n2w 0)ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)))as KeepLow.
destruct(Ycd QG.entry_call start 2 U P)as(Ua&Pa).
assert(ActiveQuiet:YF x child/\YkC x child).
{ destruct(YOn start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out&Out&To).
destruct(Yj1p input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg D Out To U P Rsc ltac:(lia)Mc Cat CellFit)as(target&Name&TLow&THigh&Field&Word).
destruct(YhhU input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)as(Ks&Flag&Choice&Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec&Ev&rec&Cur&RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yd8c input ctxt s0 k lower p D Ua Pa PrepSite ltac:(lia))as(rec1&Cur1&Bottom&Top).
rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(YMm p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YMm p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(YfP(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdQ;rewrite Gz;exact Key).
destruct(YbT _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
destruct(Ybr _ _ _ _ Store)as(_&Gs).
pose proof Rec as(_&RTop&_);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in*.
split;[unfold YF;rewrite Gs,Gz;exact KeyEv|].
apply(Yj2m x y child msg(path_mapped _ _ _ _ M Rx)).
- rewrite Gs,Gz;exact KeyEv.
- transitivity(Yl s child 112);[|exact Ks].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yl s msg 136);[|exact Flag].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- exact Run.
- intro Dy;apply Open;refine(YdEA y head _ Dy);change(Yx(Yj head)=Yx y);rewrite Eq;reflexivity. }
destruct ActiveQuiet as(Active&Quiet).
pose proof(Yj2B input ctxt s0 k lower x y head child D Ua Pa Rx ltac:(lia)Active Quiet Run Eq)as HeadLow.
pose proof Group as(hpG& ? & ? & ? &HpG&_&MaxG&BTG&TFG&FMG&MFG&FHG&Bp&_).
change(w2n hpG<=scratchStart)in MaxG.
pose proof(route_database input ctxt s0 k b sys sc p lower bs pl rows n bo arr cell D B Pl0 Bsys Rsc Child U P ltac:(lia)Lo Cat KeepP Ds)as Dp.
pose proof Work as(_&_&_&nib&Nib&_).
exact(startup_db start p s z x head bs M Rp Rx At XH Prep Same Store Bp ltac:(lia) (ex_intro _ nib Nib)KeepLow HeadLow Dp).
Qed.
End QdyX.
Module QdyY.
Import QJ9 QtP QB0 Qzj QZ Qau.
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
Import Qhr Qag Qaf QY QH0.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import Qb9 Qc1 QbR QpH Qd3 QQj QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qzj QV2 Qyq Qa9 QcC QJ9 Qla QKs QTs QB0 QaD Qev Qas QeN QT Qb3 Qan Qht QzC Qba QnJ Qai QJ Qab QGa QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QfA QdZ QGf QcF Qat QZ QaT QU QWD Qbh QeK Q3C QSq Qd4.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QVQ Qd2v Qd38 Qcnd Qcnc.
  Import Qgc Qd3J QdIq QdIu.
Theorem scan_outer_origin input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YLK arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->Yl mid tx 32=Yl b tx 32/\ exists h0 outer sources,Yhu mid tx h0 outer sources/\ Y7 mid bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) /\ (forall p k,Yc9 sources p k ->w2n packet+96<=w2n p) /\ forall inner,reached Ybf mid YgN inner ->lower<=clock inner -> (exists X,Yhf inner h0 sources X) /\YjN mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNc input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&SnapOuter&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ybb b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YdV mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjjE bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Yc9 sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcE tailfin h0(Yo r) (Yaw r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YHp mid bs tx msg fence first owns Q Src _ _).
- exact(Yiy2 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(YeA mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:Ydp mid dir(Ymo Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Ys9 mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yiy1 b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyQ b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
split;[exact(proj1(proj2(proj2 SnapOuter)))|].
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|split;[intros p k J;exact(proj1(SrcSpan p k J))|]]].
assert(NibOrigin:FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBR pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBR pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yew owns lo bs arr buf a).
{ intros a J;refine(YiyS bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybb b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya1 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjjy mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjB;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap].
Qed.
End QdyY.
Module QdyZ.
Import Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP QZ Qaa Qau.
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
Import Qa0.
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QaR QG Qaz Qtz Qr3 QuN QdZ Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ Qau.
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
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QKQ QBs QCc Qlq QN Qat QG Qaz QAW Qtz Qr3 QuN Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz Qr3 QuN Qgc QeN QdIv.
  Import QdyY.
Theorem builder_directory_floor packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->reached Ybb b Ybf z ->exists tx msg fence first h0 outer sources, (forall h,Yn sys h ->w2n h<=w2n tx) /\ w2n tx+72<=w2n(Yo outer) /\Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns/\forall p k,Yc9 sources p k ->owns p k) /\ (forall p k,Yc9 sources p k ->w2n tx+96<=w2n p) /\ forall inner,reached Ybf z YgN inner ->lower<=clock inner -> (exists X,Yhf inner h0 sources X) /\YjN z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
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
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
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
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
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
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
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
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YQV sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(scan_outer_origin input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(OuterKept&h0&outer&sources&Dir0&Rt&High&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Limit|split].
{ apply(Name(Build_record_table 32 20 24 8));[unfold tx_rows;cbn[List.In];tauto|].
change(Yl b tx 32=panSem.Word(Yo outer));rewrite<-OuterKept;exact(proj2(proj1(proj2 Dir0))). }
split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|split;[intros p k J;pose proof(High p k J);lia|exact All]]].
Qed.
End QdyZ.
Module Qdya.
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
Import QJ QN QT QbY QZ Qae Qad Qab Qh5 Qas QET QaM.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qow QOD QZ QaQ Qha Qef.
Import finite_map.
Import panLang.
Import QhA Qkb Qad Qae.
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
Import QZ QT Qqh QJ QN Qat Qae.
Import HostMemory.
Import QaL Qat Qa9 QZ QaQ QaM QJ Qab Qad QvP Qh5 QyK.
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
Import QZ QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QGg QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaR Qa0 QaT Qat QaJ Q3Y Qso Q3l QdIm QBf Qtz QdIw QdPu Q7s.
Open Scope N_scope.
Import QJG Qa9 Qae QaL QPV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Import QXS Qcz Qet.
Lemma outer_space {F}(s:state 64 F)hp r c:table_stride r=24 ->Ybl s hp r ->Yl s(Yo r)24=panSem.Word c ->w2n(Yo r)+88+128*w2n c<=w2n hp.
Proof.
intros Width R C;destruct(YkvA s hp r R)as(_&_&d&D&_&H&W&K).
rewrite C in D;injection D as<-.
destruct R as(_&_&_&_&_&_&_&End&pos&next&live&slots&Layout&_).
destruct Layout as((_&A2&_) &K1&K2&_).
set(cap:=Yde(table_arrays_at r))in*.
rewrite Width in*;lia.
Qed.
Definition outer_delta {F}(sys z:state 64 F):Prop:=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yan z tx 32 out/\Yan z out 24 c/\ room z+160+128*w2n c<=room sys.
Lemma delta_from_directory(sys z:S)bs tx msg fence first owns h0 outer sources: (forall h,Yn sys h ->w2n h<=w2n tx) ->w2n tx+72<=w2n(Yo outer) ->Y7 z bs tx msg fence first owns ->Yhu z tx h0 outer sources ->outer_delta sys z.
Proof.
intros Limit Floor Tabs Dir.
pose proof Dir as(Ts&Slot&_).
pose proof Tabs as(hp&old&fresh&warm&Hp&_&Cap&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&_) &_).
destruct(YA2 _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yan z tx 32(Yo r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&Away).
destruct(single_entries z hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yo r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|]]].
pose proof(proj2 Slot)as So;rewrite(proj2 Sr)in So;injection So as Eq.
rewrite<-Eq in Floor.
pose proof(outer_space z hp r c Width Rr Cc)as End.
unfold room,YoG,Yn in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Cap).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;lia.
Qed.
End Qdya.
Module Qdyb.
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
Lemma skip_fee {F}(s t:state 64 F)r j:evaluate(YLs,s)=(r,t) ->Ykh r=true ->source_work YA YLs s=Some j ->j<=20.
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
Definition remove_fee(n:N):N:=step_fee+60+(20+20)*(n+1).
Lemma remove_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee list_top).
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq(While remove_guard YLs)(panLang.Return(Const(n2w 0)))))))(remove_fee list_top)).
by_dec(step_fee+50+(20+20)*(list_top+1));[unfold remove_fee;fee|].
intros v V _;pose proof(Yl6O s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YEN s l 8 _ v L Nn V)as ->.
by_dec(step_fee+40+(20+20)*(list_top+1));[fee|intros v2 _ _].
by_dec(step_fee+30+(20+20)*(list_top+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
by_seq(step_fee+20+(20+20)*(list_top+1))5;[lia| |intros;by_quote].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YYv _ _ _ _ _(charged_once(walk_inv n l)remove_guard YLs step_fee 20 eq_refl _ n y I)).
{ transitivity(step_fee+20+(20+20)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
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
End Qdyb.
Module Qdyc.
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
Import QdVY Qcz Qcg Q83 QdVU QdVV Qdyb.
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
End Qdyc.
Module Qdyd.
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
Import QN QT QU Qda Qbe Qf0 QTP Q1d QaN Qab QsX Q5M QaQ QQ Qad Qax QarK.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ QaN Qg2 QaP Qbt Qad Qax Qm0 Qcz.
Import Classical.
Import Qcg Qad Qbt QAf QzV.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import Q1d IRPreSettled Q83 QdVU.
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
End Qdyd.
Module Qdye.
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
Import Q0l QSw Qa9 Qat QQ QVI Qatn QdVY Qcz Qcg QzV Q83 QdVU QdVV Qdyd Qdyc QdVb.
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
End Qdye.
Module Qdyf.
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
Import QN QT Qbe Qf0 Qae QaQ Qau QZ7.
Import alignment.
Import Qat Qa9 QG.
Import QN QT QQ Qae Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP.
Import QdVY QtM SiteTracker.
Import QQ Qab QJ QN QT Qayi QeN Qac.
Import list.
Import alist.
Import panSem.
Import QeN QbX QG QJ QaX QQ Qay QT QN QdH QaP Qae Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import QG QQ QJ QN QT Qby QaH QaX Qae Qac QaT QhI QbY Qab Qat QfS Qa9 Qau QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Qas Qt5.
Import SiteTracker.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas Qau Qat Qby QN QT QJ QG QQ QaX Qae Qac QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QN Qae Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qay Qby QiB QcYc QcYd QT QQ QaH Qac QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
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
Import Qj5 Qgr Qot.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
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
Import Q2X QE1 QRk QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Q2V QRp QcK Qac.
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
Import Qat Qau.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l Qae QbRy Qac.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab Qac QfW Qfp Ql5 Qae Qa2 Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr Qsm Qgs QoX QmN QS7.
Import QtW.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q7Y.
Import QcII Qh5.
Import Qcpy Qq5.
Import Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QXL QX6.
Import QYm.
Import QYB QYO Qac QdO Qab QaQ QT QQ QJ QN QED Qat Qau QiN Qas QG Qae QaT Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r QSB QbY QXq QPz QcqK Qsj.
Import QQb QcqP QG QJ QN QT QQ Qac QbY Qae Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QED QbQS Qdc Qlc Qot QaoD QdO Qqh QJ Qab QQ QG QN QT Qac QaT QcvS QcvU Qctd Qat Qae QdE8 Qr5 QcqK QPz QcqJ QcJ QdEE QcvM QdDs QdDt QdDu.
Import Qh5 QeN Qau ProtectedGlobal.
Import SiteTracker Qq2 QXq.
Import Qyj Qsj QdDo QdEF QaM QdE7 QdEB QdEC QdEG QdEH QdEe QdF0 QdFw.
Import QdG0 QdBz Qot Qat.
Import QaP QeQ QT QN QQ Qds Qfl Qyl Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw Qae.
Import QdDo QdG0 QcJg QcJq QdIf QdKM QrN QdKQ QdKS Qf0.
Import Qsx QoT Qhj Qem QeQ Qg2.
Import QAf Qay QbM QaP.
Import IRPreSettled.
Import Qm0.
Import SiteTracker Qjy.
Import QaM.
Import ProtectedGlobal.
Import Q0l Qa9 Qat QN QT Qa7 QmZ Qbe Qr7 Qab Qha QaT.
Import Qau Qac QaQ QQ Qae QJ Qef QdVY Qcg Qayi QdgU QdVb Qdyc Qdye Q83 QdVU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate source_work.
  Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma index_at_entry y:mapped y ->YSf y ->calm y(Yh guestFn_idx_start_storage)Yl6Y.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct Ts as(RS&_).
pose proof RS as((h1&old&fresh&warm&H1&_&_&_&_&_&_&_&_&_&Old&Fresh&_& (Rdy&_) &_) &hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Name&Size& (Ready&_))) &_).
assert(h1=hp)as ->by(unfold Yn in H,H1;rewrite H in H1;injection H1 as ->;reflexivity).
refine(Yl6Z y hp ix buf M K Fit Name Ready Size _).
destruct(Pr hp old fresh ix H Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_&_&Ap).
intros b k Seg;pose proof(Ap buf 64 b k(conj eq_refl eq_refl)Seg)as Q;unfold YU in*;tauto.
Qed.
Lemma remove_at_entry start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_remove_storage_write)y ->YSf y ->calm y(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeNW start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(Yl6H y hp dir _ _ M AS)(YeM2 y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_add_storage_write)y ->YSf y ->calm y(Yh guestFn_add_storage_write)add_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeNQ start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(Yl6H y hp dir _ _ M AS)(YeM2 y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End Qdyf.
Module Qdyg.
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
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg.
Open Scope N_scope.
Import QAf.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import IRPreSettled.
Import Qdgg.
  Lemma YlnB {F} root(start:state 64 F)body n a b c:floor_ok body=true ->a+b<=c ->settled root start a b body n ->normal_paid c root start body n.
Proof.
intros Fl Big Run s r t k At M H E Nm W.
destruct(Run s t r k At M H E ltac:(destruct Nm as[->| ->];reflexivity)W)as[Bound _].
destruct(YdS body s t r Fl M H E ltac:(destruct Nm as[->| ->];reflexivity))as[Less _].
pose proof(N.mul_le_mono_l _ _(c-(a+b))Less);nia.
Qed.
End Qdyg.
Module Qdyh.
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
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcg Qvu.
Open Scope N_scope.
Import QbM QAf.
Open Scope N_scope.
Import IRPreSettled QdKr QdKs QeC Qfo Q7h.
Local Opaque evaluate Yi guestAst source_work.
Import QeN.
  Definition scan_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YHv trial_text accounted 60 p[])else None.
Definition scan_open:=[strlit "idx_start_account"].
Definition account_rate:N:=67000000000000.
Definition scan_cost:=squote account_rate scan_quote scan_open(fun _=>None)60 YbX.
Definition scan_fee:=Eval vm_compute in match scan_cost with Some n=>n|None=>0 end.
Print scan_fee.
Lemma scan_cost_ok:squote account_rate scan_quote scan_open(fun _=>None)60 YbX=Some scan_fee.
Proof. vm_cast_no_check(eq_refl(Some scan_fee)). Qed.
Section Account.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma scan_quote_ok p n:scan_quote p=Some n ->Ybt 0 root start p n.
Proof.
unfold scan_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YHv _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Yri _ _ _ _ _ Fl),Ydr;intros s r t k M E Nt W;destruct(accounted_good F)as(Nm&All).
exact(proj1(cost_sound(known(fst accounted)(snd accounted))_ 60 p s[]o(known_ok F(fst accounted)(snd accounted)Nm All)(Ykg0 F trial_text 60(fst accounted)(snd accounted)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Local Opaque squote scan_quote account_rate scan_fee YbX.
Theorem account_settled:settled root start 0 account_rate YbX scan_fee.
Proof.
refine(Yl5x root start 0 account_rate scan_quote scan_open scan_quote_ok(fun _=>None)_ 60 YbX scan_fee scan_cost_ok).
intros;discriminate.
Qed.
End Account.
Print scan_fee.
End Qdyh.
Module Qdyi.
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
Import QhT Qdgq Qdgp Qdck.
Definition economical_price:N:=Eval vm_compute in match entry_rate witness_rate with Some n=>n|None=>0 end.
Print economical_price.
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
End Qdyi.
Module Qdyj.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav QG2 QHj QaH.
Import Qa3 Qf0 FrameIterationWork QbY.
Import panProps.
Import words.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QTW QdgT Qgc QeN QcL.
Definition catches_driver(p:prog 64):=match p with|Call(Some(_,Some _))f _=>negb(YRm f) |_=>false end.
Lemma round_only:item_mark Yg6=true/\ forallb(YaD item_mark YRm)(functions guestAst)=true/\ forallb(YaD catches_driver YRm)(functions guestAst)=true/\ excludes_site catches_driver YRm YEf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition clean(r:option(result 64)):=match r with|None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>True|_=>False end.
Local Ltac resume_entry H:=destruct H as(vs&Args&Lookup&Nonzero);rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma clean_edge {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->catches_driver p=false ->clean(fst(evaluate(p,s))) ->clean(fst(evaluate(q,u))) \/excludes_site item_mark YRm q=true.
Proof.
intros C Edge Safe;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s|+ (x,val))s).
destruct(evaluate(p,set_locals(locals s|+ (x,val))s));auto.
- destruct(evaluate(p,s))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct kind as[[dst[[tag[k h]]|]]|].
+intros;right;refine(YeI _ _(proj1(proj2 round_only))_ _ _ _ _ _ C H _).
exact(proj1(Bool.negb_false_iff _)Safe).
+resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
+resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false)by(destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false)by(destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb];rewrite H2;destruct H3 as[->| ->];auto.
- resume_entry H;rewrite H0,(proj2(bool_decide_spec _)eq_refl),H1,(proj2(bool_decide_spec _)H2),H3;auto.
- resume_entry H;rewrite H0,(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_));auto.
Qed.
Theorem YlnC {F} (s t x:state 64 F)r0:code s=Yi ->evaluate(YEf,s)=(r0,t) ->(r0=None \/r0=Some panSem.Continue) ->reached YEf s Yg6 x ->exists y,evaluate(Yg6,x)=(None,y).
Proof.
intros C Run Mode Path.
destruct round_only as(Mark&Closed&Tables&Top).
assert(W:forall q u,reached YEf s q u ->clean(fst(evaluate(q,u))) \/excludes_site item_mark YRm q=true).
{ intros q u R;induction R.
- left;rewrite Run;destruct Mode as[->| ->];exact I.
- pose proof(YN _ _ C _ _ R)as Cp.
destruct IHR as[Ok|No].
+exact(clean_edge _ _ _ _ Cp H(YaR _ _ Tables _ _ _ _ C Top R)Ok).
+right;exact(Yy5 _ _ Closed _ _ _ _ Cp H No). }
destruct(W _ _ Path)as[Yes|No].
- destruct(evaluate(Yg6,x))as[[r|]y]eqn:E;[|eauto].
pose proof(YiM Yg6 eq_refl _ _ _ E)as Flow;destruct r;contradiction.
- change(excludes_site item_mark YRm Yg6=true)in No;vm_compute in No;discriminate.
Qed.
End Qdyj.
Module Qdyk.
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
Import QU QT Qao QQ QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ Qgc QJ QY QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QyL QNZ Qcg.
Open Scope N_scope.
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
Import QU QT Qao QQ QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ Qgc QJ QY QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QyL QNZ Qcg Qac QdPt.
Open Scope N_scope.
Import QdPt Q8E.
Local Opaque evaluate Yi guestAst.
Import Qdgg Qdyj.
  Definition tail_once Z R m:N:=YA Ybf+(1+(YA Ye6L+(1+(YA Ye6M+(1+((Z+YA outer_loop+(YA outer_loop+R)*m)+YA Ye6J)))))).
Section Shared.
Context {F:Type}(C terminal:N).
Lemma YlnD root(z:state 64 F)e c:Ybt C root z Yg6 terminal ->normal_paid C root z Yg6 e -> (forall st,reached root z YgN st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\w2n d<=c) ->normal_paid C root z YEf(e+row_cost e c).
Proof.
intros Pay Back Counts s r t k At M H Run Mode W.
assert(Local:Ybt C YEf s Yg6 e).
{ intros x Rx Mx Hx o y j E Nt Work.
pose proof(reached_trans _ _ _ _ _ _ At Rx)as A.
destruct(YlnC s t x r(proj1 M)Run Mode Rx)as(u&U).
rewrite E in U;injection U as U1 U2;subst o u.
split;[exact(Back x None y j A Mx Hx E(or_introl eq_refl)Work)|exact(proj2(Pay x A Mx Hx None y j E Nt Work))]. }
assert(B:normal_paid C YEf s Yg6 e).
{ intros x o y j Rx;exact(Back x o y j(reached_trans _ _ _ _ _ _ At Rx)). }
pose proof(YlQZ C e YEf s e c Local B(fun st R=>Counts st(reached_trans _ _ _ _ _ _ At R))s(reached_root _ _)M H)as Bound.
destruct Mode as[->| ->];exact(proj1(Bound _ _ _ Run ltac:(discriminate)W)).
Qed.
Theorem YlnE(z:state 64 F)Z R tx out m:mapped z ->has_heap z ->Ybt C Ybf z YEf Z ->normal_paid C Ybf z YEf R ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yan z tx 32 out ->Yan z out 24 m ->YdR C z Ybf(tail_once Z R(w2n m)).
Proof.
intros M H Row Reg Ts Slot Cell.
assert(R0:reached Ybf z(Dec(strlit "outer")One Ye6Q YtJ)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold tail_once;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold Ye6Q in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds&Gs);cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yl in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as<-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in*.
assert(Oy:Ya y(strlit "outer")out)by(unfold Ya;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:Yan y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply Ykv0;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w&Ew& ->).
pose proof(YLq y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply Ykv0;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x&Ex& ->).
cbn[eval]in Ex;injection Ex as<-.
unfold Ye6N in R3|-*;change(While outer_guard YEf)with outer_loop in*.
apply at_seq;[|intros p Ep Hp;apply Ykv0;[reflexivity| |exact Hp]].
- refine(YlQX C Z Ybf z _(strlit "i")(strlit "cap")YEf _ m(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row Reg(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq outer_loop Ye6J)_)(seq_right_run _ _ _ _ Ep)));exact My.
Qed.
End Shared.
Section Combined.
Context {F:Type}(C terminal:N).
Definition single_tail e:N:=terminal+row_cost e 1747626+e*2097152+tail_joint e.
End Combined.
End Qdyk.
Module Qdyl.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QaM QQ QbF QJ QN QUY Qsj QlT Qyj QGg QFF QeN QaT Qat Q3l QBf Q7s Qgc QdPw QXS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QQ QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QdPt QXS Qdya Qcz QhT Q8E.
Import QdWs IRPreSettled Qdgg.
Import words alignment.
Import QQ.
Import Qao QT.
Import option.
Import QN QT.
Import QQ Qao Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl Qcz Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import Qbx.
Import QdVb QdVZ QdVc QdhY Q83 IRPreSettled.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qdgl.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Import Qdyi.
Definition scan_limit:N:=119798105.
Import Qdyk.
Definition YlnF:=economical_price+row_cost scan_limit 1747626.
Definition YlnG:=tail_once YlnF 0 0.
Definition low_scan_byte:N:=Eval vm_compute in(YA outer_loop+(scan_limit+row_cost scan_limit 1747626))/128+1.
Print low_scan_byte.
Lemma low_unit:YA outer_loop+(scan_limit+row_cost scan_limit 1747626)<=low_scan_byte*128.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:tail_once YlnF(scan_limit+row_cost scan_limit 1747626)n<=YlnG+low_scan_byte*(128*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
unfold YlnG.
rewrite N.mul_assoc;unfold tail_once;rewrite N.mul_0_r.
revert H;generalize((YA outer_loop+(scan_limit+row_cost scan_limit 1747626))*n).
generalize(low_scan_byte*128*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->Ybt C Ybf z Yg6 economical_price ->normal_paid C Ybf z Yg6 scan_limit ->YdR C z Ybf(YlnG+low_scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(YWJ C z _ _ _(YlnE C z YlnF(scan_limit+row_cost scan_limit 1747626)tx out m M H(YlQZ C economical_price Ybf z scan_limit 1747626 Pay Back _)(YlnD C economical_price Ybf z scan_limit 1747626 Pay Back _)Ts Slot Cell)_).
1,2:intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum);exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qdyl.
Module Qdym.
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
Import QU QT Qao QQ QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qgc.
Import Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QyL QNZ Qcg Qac QdPt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKs QdPw.
Import HostMemory.
Import Qfl IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QCZ Qdgg QdjN.
Definition counted_price m tail:N:=YA YhQ+(YA YKn+(YA YLS+(YA Y08+ (1+((account_row_price+YA account_loop+(YA account_loop+scan_fee)*m)+tail))))).
Theorem builder_counted {F}(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 16 acc ->Yan s acc 24 m -> (forall z,reached YhQ s Ybf z ->mapped z ->has_heap z ->YdR account_rate z Ybf tail) ->YdR account_rate s YhQ(counted_price(w2n m)tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root YhQ s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YA YhQ)with(YA(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YKn))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YKn in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(YkvL y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yan z acc 24 m)by exact Cell.
replace(YA YLS)with(YA(Dec(strlit "cap")One(Ye6K(strlit "aw"))Y08))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YLq z _ acc m c Az Cz Vc)as ->.
rewrite YkvK in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YWJ account_rate u _ _ _(YlQX account_rate account_row_price YhQ s u(strlit "i")(strlit "cap")YbX scan_fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Yri account_rate _ _ _ _ YkvJ(Ydr _ _ _ _(account_row_work F)))(fun x r y w Rx Mx Hx E Nm W=>proj1(account_settled YhQ s x y r w Rx Mx Hx E ltac:(destruct Nm as[->| ->];reflexivity)W))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop Ybf)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End Qdym.
Module Qdyn.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ.
Import Qcg ProtectedGlobal Q83 IRPreSettled Qdgo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition removal:=Yh guestFn_remove_storage_write.
Local Abbreviation heap_key:=(strlit "heap_ptr").
Lemma removal_keeps:globals_check heap_key(routine_keeps_global heap_key 8)removal=true.
Proof. vm_compute;reflexivity. Qed.
Lemma remove_at_rate {F} root(start:state 64 F) (a b n:N):3000000000000<=a+b -> (forall s,reached root start removal s ->calm s removal n) ->settled root start a b removal n.
Proof.
intros _ Calm s t r k At M H E S W.
destruct(@Qdgo.same F s t(globals_check_sound heap_key _(Yuj heap_key 8)removal removal_keeps s t r(proj1 M)E))as[Eq Ht].
split;[|exact(Ht H)].
pose proof(Calm s At M H t r k E S ltac:(rewrite Eq;apply N.le_refl)W)as L.
rewrite Eq;apply N.add_le_mono_r;exact L.
Qed.
End Qdyn.
Module Qdyo.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qao Qdc QPM QaP QaX QWA QbY Qas Qax QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QbB QJ QN QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QN Qbx Qbn QbM.
Import extra.
Import list.
Import Qk5 Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qbt Qax Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import Qbn Qao QT.
Import option.
Import QN QT.
Import Qao Qbx Qbn FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl Qcg Qvu QbM QdKt QAf.
Import QhT QdWr QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg Qbt QAf QzV.
Import List.
Import Qbx.
Import QdgZ QdVb Qdgb Qdgd Qdge Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qao Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas Qax QET QaM QT QN QJ QbB Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QbB QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT Qao QN Qbx Qbn QbM.
Import list.
Import Qk5 Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qbt Qax Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QvJ.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdck Qdgq Qdgr QhT QiA.
Import Qdha QdhZ QdVb QzS.
  Definition read_extra:N:=350000000000.
Definition kept_part:N:=Eval vm_compute in(witness_rate+read_extra)*56-QdhX.made_fee.
Definition behind:N:=Eval vm_compute in N.max(200+QdhX.self_fee)(rest_fee+101-kept_part).
Definition world_fee:N:=Eval vm_compute in 800+QdhX.leaf_fee+behind.
Print rest_fee. Print kept_part. Print behind. Print world_fee.
Definition world_only(f:mlstring):option N:=if bool_decide(f=strlit "ws_get_storage")then Some world_fee else None.
Definition pre:=Yh guestFn_get_pre_tx_storage.
Definition pre_rows(f:mlstring):option N:=if bool_decide(f=strlit "htab_set")then Some QdVR.YJ9 else row_rows f.
Definition pre_quote:=cquote read_extra row_quote[strlit "record_pre_state_read"]pre_rows world_only 60 pre.
Definition pre_price:=Eval vm_compute in match pre_quote with Some v=>v|None=>0 end.
Print pre_price.
Import QzV QarM Qax.
Definition rec_row(f:mlstring):option N:=if bool_decide(f=strlit "htab_set")then Some QdVR.YJ9 else None.
Definition rec_quote:=squote 0 stride_quote[]rec_row 60(Ye0h true).
Definition fields_price:=Eval vm_compute in match rec_quote with Some v=>v|None=>0 end.
Print fields_price.
Lemma rec_ok:rec_quote=Some fields_price. Proof. vm_cast_no_check(eq_refl(Some fields_price)). Qed.
Definition rec_price:=Eval vm_compute in YA(YhT true)+(84+fields_price).
Print rec_price.
Local Opaque stride_quote squote.
Lemma rec_flat {F} root(start:state 64 F):settled root start 0 0(YhT true)rec_price.
Proof.
change rec_price with(YA(YhT true)+(84+fields_price)).
unfold YhT.
refine(Yl5s root start 0 0 _ _ _ _ _ 84 fields_price _ _).
{ intros s body ls rt z v j Re M H En B W;pose proof En as(vs&Args&L&_);rewrite(proj1 M)in L.
destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(w0& -> &Lw).
pose proof(Yte s "alloc" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
split.
- rewrite !N.add_0_r.
assert(A:@Yb1 F YA(Yh guestFn_alloc)84).
{ refine(Yamv _ _ _ _ _ Yey _);vm_compute;reflexivity. }
exact(A(set_locals ls(dec_clock s))_ _ _ M B ltac:(discriminate)W).
- exact(proj2(YTL(set_locals ls(dec_clock s))z w0 v M H(proj1 Lw)B)). }
refine(Yl5x root start 0 0 stride_quote[] (stride_free root start)rec_row _ 60(Ye0h true)fields_price rec_ok).
intros f ps body rt n Lookup Fl R.
unfold rec_row in R;destruct(bool_decide _)eqn:B;[|discriminate].
apply bool_decide_spec in B;subst f;injection R as<-.
assert(J:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set))by(vm_compute;reflexivity).
rewrite Lookup in J;injection J as ->.
exact(Yri 0 _ _ _ _ Fl(Ydr _ _ _ _(QdVR.YWs F))).
Qed.
Local Opaque row_quote leaf_rows YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote rest_quote read_rest.
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->Ybt witness_rate root start p n.
Hypothesis Rows:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->Ybt witness_rate root start body n.
Hypothesis Rest:Ybt witness_rate root start read_rest rest_fee.
End Index.
End Qdyo.
Module Qdyp.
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
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg.
Open Scope N_scope.
Import QAf.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import IRPreSettled.
  End Qdyp.
Module Qdyq.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcg Qvu QbM QAf.
Import QhT QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdgb Qdgd Qdge Q83 Qdgf IRPreSettled.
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
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QvJ.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdck Qdgr QhT QiA.
Import Qdha QdhZ QdVb Qdyo.
Local Opaque row_quote stride_quote cquote squote Yi.
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->Ybt witness_rate root start p n.
Hypothesis Rows:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->Ybt witness_rate root start body n.
Hypothesis Rest:Ybt witness_rate root start read_rest rest_fee.
Definition small_piece p:=squote read_extra row_quote[]row_rows 10 p.
Definition amount p:=match small_piece p with Some m=>m|None=>0 end.
Lemma piece p:small_piece p=Some(amount p) ->settled root start witness_rate read_extra p(amount p).
Proof. intro H;unfold small_piece in H;exact(Yl5x root start witness_rate read_extra row_quote[]Quote row_rows Rows 10 _ _ H). Qed.
End Index.
End Qdyq.
Module Qdyr.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcg Qvu QbM QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdgb Qdgd Qdge Q83 Qdgf IRPreSettled.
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
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdgr QiA.
Import QdVc Qdha QdhZ Q83.
Import ProtectedGlobal.
Definition setter_row(f:mlstring):option N:=if bool_decide(f=strlit "htab_set")then Some QdVR.YJ9 else None.
Definition staged p:=squote 1000000000000 stride_quote[strlit "bal_ensure_account"]setter_row 60 p.
Definition insertion:=Yh guestFn_add_storage_write.
Definition total:=Eval vm_compute in match staged insertion with Some m=>m|None=>0 end.
Local Opaque stride_quote squote insertion.
  End Qdyr.
Module Qdys.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import Qbx.
Import QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN Qbx QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QvJ.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdck Qdgq Qdgr.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl6Y else if bool_decide(f=strlit "add_storage_write")then Some add_fee else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Yl6Y) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=400000000000.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yg6 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yg6 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque row_quote leaf_rows YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Print lean_price.
Print lean_price.
End Qdys.
Module Qdyt.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qb6 Qem QbL Qcl Qcn Qfl QrC Qwq QsZ QPV Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh Qai QaL Qa9 QaQ Qcv Qab QbU QvP Qh5 QyK Qaf QZ QaM QQ QbF QJ QN QG QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QY QRP QGg QFF QaI QSQ QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaR Qa0 QaT Qat QaJ Q3Y Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw Q7s QMv QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qao QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QZ Qgc Qj2 QJ QY QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QRC Qcg QdPt QXS QdTj Qcz Q8E.
Import QdWs IRPreSettled.
Import words alignment.
Import QU QQ.
Import QNJ Qao QT.
Import option.
Import QN QT.
Import QQ Qao FrameIterationWork QY QJ.
Import Qa5j QaM QU Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl Qxm Qcz Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY Qao QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QN QJ QQ QbU Qaf QU Qai Qow QOD QZ QaQ Qcy Qha Qef Qcv QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QZ QT QU Qqh QQ Qai Qaf QJ QN Qat QG.
Import HostMemory.
Import QaL Qa9 QaQ Qab QvP Qh5 QyK Qaf QZ QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QY QRP QGg QFF QaI QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaR Qa0 QaT Qat QaJ Q3Y QJG Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw Q7s QMv QcJ Qhv Qai QbL Qcv QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL Qgc QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QMv QPV QdJE.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem QZ Qgc Qj2 QJ QY QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QRC Qcg QdPt QXS Q8E Qcv QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qaf QdPy QdQ9 QCZ QdPx QdPz QdQ0 Q8E QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QdWs.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdyk Qdym Qdyi.
Import Qgc QeN QaR Qa0 QaT Qat QaJ Q3Y Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw QdPu Q7s QMv.
Open Scope N_scope.
Import QJG Qa9 QaL QdPv QrC QPV.
Open Scope N_scope.
  Theorem joint_entries {F}(s u:state 64 F)hp h0 r q:table_stride r=24 ->Ybl s hp r ->Ybl u h0 q ->Yaw q=32 ->Yau(YV q)r ->exists c d,Yl s(Yo r)24=panSem.Word c/\memaddrs s(Yo r+n2w 24)%w/\Yl u(Yo q)24=panSem.Word d/\memaddrs u(Yo q+n2w 24)%w/\ 128*w2n c+144*w2n d<=251658240.
Proof.
intros Width R Q W Apart.
destruct(YkvA s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(YkvA u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q)).
{ apply YkvB;[exact Pr|exact Pq|].
intros x y I J;destruct(Ykv9 r x I)as(b&n&Sb& ->);destruct(Ykv9 q y J)as(e&m&Se& ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L. }
pose proof(Ykv8 _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pairs(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ir x A|or_intror B=>Iq x B end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
set(cr:=Yde(table_arrays_at r))in*;set(cq:=Yde(table_arrays_at q))in*;rewrite W in Wd.
assert(Mr:(cr+1)*24<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;rewrite Width;lia).
assert(Mq:(cq+1)*32<=(cq+1)*table_stride q)by(apply N.mul_le_mono_l;exact Wd).
clear -Sum Mr Mq Hc Hd;lia.
Qed.
Lemma single_entries {F}(s:state 64 F)hp r:table_stride r=24 ->Ybl s hp r ->exists c,Yl s(Yo r)24=panSem.Word c/\memaddrs s(Yo r+n2w 24)%w/\w2n c<=1966078.
Proof.
intros Width R;destruct(YkvA s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
exists c;split;[exact Cc|split;[exact Dc|]].
pose proof(Ykv8 _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pr Ir)as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[total fold_right snd]in Sum.
set(cr:=Yde(table_arrays_at r))in*.
assert(Mr:(cr+1)*24<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;rewrite Width;lia).
clear -Sum Mr Hc;lia.
Qed.
  Definition joint_at {F}(low:N)(z:state 64 F):=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yan z tx 32 out/\Yan z out 24 c/\ w2n c<=1966078/\ forall st,reached Ybf z YgN st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\128*w2n c+144*w2n d<=251658240.
Definition joint_counts {F}(z:state 64 F):=joint_at 0 z.
Lemma joint_more {F}(c:N)(z:state 64 F):joint_at c(Ycw c z) ->joint_counts z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|]]]].
intros st At _;exact(All(Ycw c st)(Yg3 c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Lemma joint_from_directory(initial z:S)bs tx msg fence first owns h0 outer sources low:mapped initial ->reached QG.entry_call initial Ybf z ->Y7 z bs tx msg fence first owns ->(forall p k,Yc9 sources p k ->owns p k) ->Yhu z tx h0 outer sources -> (forall st,reached Ybf z YgN st ->low<=clock st ->(exists X,Yhf st h0 sources X) /\YjN z st tx) ->joint_at low z.
Proof.
intros M Root Tabs Cover Dir All.
pose proof Dir as(Ts&Slot&_).
pose proof Tabs as(hp&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&_) &_).
destruct(YA2 _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yan z tx 32(Yo r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&Away).
destruct(single_entries z hp r Width Rr)as(c&Cc&Dc&Le).
exists tx,(Yo r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeNE Ybf initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&a&ptr0&_&_&Item&_&Ptr&_).
destruct(YkNm en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkN9 initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:Yau(YV q)r)by(intros b n e k J Seg;exact(Away b n e k(Cover b n(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(joint_entries z st hp h0 r q Width Rr Rq Wd Apart)as(c1&d&C1&_&Cn&Dd&Sum).
rewrite Cc in C1;injection C1 as<-;exists ptr,d;rewrite<-Ad in*.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|exact Sum]].
Qed.
Definition accounts_at {F}(b:state 64 F):=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yan b tx 16 acc/\Yan b acc 24 c/\w2n c<=1966078.
Lemma owned_accounts(b:S)bs tx msg fence first owns:Y7 b bs tx msg fence first owns ->accounts_at b.
Proof.
intros(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YA2 _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yan b tx 16(Yo r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries b hp r Width Rr)as(c&Cc&Dc&Le).
exists tx,(Yo r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Lemma accounts_clock {F}(c:N)(b:state 64 F):accounts_at(Ycw c b) ->accounts_at b.
Proof. exact(fun H=>H). Qed.
Lemma accounts_frame {F}(b s:state 64 F):Yj s=Yj b ->accounts_at b ->accounts_at s.
Proof. intros E H;change(accounts_at(Yj s));rewrite E;exact H. Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem system_accounts sys0 inc(b:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->lower+1+1<=clock inc ->accounts_at b.
Proof.
intros Root Route Build Frame Time.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root Route)Time)as(sys&out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
do 41(let H:=fresh in destruct Facts as[H Facts];clear H).
destruct(Facts b Build Frame)as(_&_&initialX&_&_&_&_&_&_&Input).
exact(owned_accounts b _ _ _ _ _ _(proj1 Input)).
Qed.
Theorem joint_outer sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Ybf z ->lower+1+1<=clock z ->joint_at(lower+1+1)z.
Proof.
intros Root0 At Time.
pose proof(Yaa _ _ _ D)as Base.
destruct(Ykve sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(joint_system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs&Cover) &All).
refine(joint_from_directory start z1 bs tx msg fence first owns h0 outer sources _ M(reached_trans _ _ _ _ _ _ Root0 At)Tabs Cover Dir _).
intros st R L;exact(All st R ltac:(lia)).
Qed.
End At.
Theorem joint_system_tables:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->accounts_at b) /\ (forall z,reached sys_body sys Ybf z ->joint_counts z)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split.
- intros inc b Route Build Frame.
exact(accounts_clock 2 b(system_accounts input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 inc)(Ycw 2 b) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ Route)(Yg3 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros z At.
exact(joint_more 2 z(joint_outer input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 z) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At)(N.le_add_l _ _))).
Qed.
Definition joint_product:N:=858993459200.
Lemma joint_bound m c:128*m+144*c<=251658240 ->m*c<=joint_product.
Proof.
intro J;unfold joint_product.
assert(Sq:forall a b,4*(a*b)<=(a+b)*(a+b)).
{ intros a b;destruct(N.le_ge_cases a b)as[L|L];[replace b with(a+(b-a))by lia;generalize(b-a)|replace a with(b+(a-b))by lia;generalize(a-b)];intro d;ring_simplify;nia. }
pose proof(Sq(128*m)(144*c))as A;pose proof(N.mul_le_mono _ _ _ _ J J)as B.
replace(4*(128*m*(144*c)))with(73728*(m*c))in A by ring.
pose proof(N.le_trans _ _ _ A B)as D;clear -D;change(251658240*251658240)with 63331869759897600 in D;lia.
Qed.
  Definition row_fixed:N:=YA YEf+(item_price+(1+(YA YeN3+(YA YeN4+Ykv1 0 0+YA(@panLang.Skip 64))+YA YeN5))).
Definition tail_joint e:N:=tail_cost 0 0 0+(YA outer_loop+row_fixed)*1966078+(YA YJy+e)*joint_product.
Lemma tail_joint_cost e m c:m<=1966078 ->128*m+144*c<=251658240 ->tail_cost e m c<=tail_joint e.
Proof.
intros L J;pose proof(joint_bound m c J)as Pr.
assert(Row:row_cost e c<=row_fixed+(YA YJy+e)*c).
{ unfold row_cost,row_fixed,Ykv1;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(YA outer_loop+row_cost e c)*m).
{ unfold tail_cost;generalize(YA outer_loop+row_cost e c)(YA outer_loop+row_cost 0 0);intros;lia. }
rewrite A;unfold tail_joint.
clear A;revert Row;generalize(tail_cost 0 0 0)(row_cost e c)row_fixed(YA YJy+e);intros base row fixed w Row.
generalize(YA outer_loop);intro o.
transitivity(base+(o+(fixed+w*c))*m).
- apply N.add_le_mono_l,N.mul_le_mono_r;lia.
- assert(X:(o+fixed)*m<=(o+fixed)*1966078)by(apply N.mul_le_mono_l;exact L).
assert(Y:w*(m*c)<=w*joint_product)by(apply N.mul_le_mono_l;exact Pr).
clear -X Y;replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Section Combined.
Context {F:Type}(C terminal:N).
Definition single_tail e:N:=terminal+row_cost e 1747626+e*1966078+tail_joint e.
End Combined.
Definition low_system_tail:N:=single_tail economical_price Qdys.lean_price.
Definition low_system_literal:N:=Eval vm_compute in Qdym.counted_price 1966078 low_system_tail.
Section Systems.
  End Systems.
Print low_system_literal.
End Qdyt.
Module Qdyu.
Import Base Classical.
Import words.
Import panSem.
Import QaJ QXS QdPv Qa9 Qad QZ Qat.
Open Scope N_scope.
Import ListNotations.
Lemma YlnH r q:Yau(YV q)r ->forall x y,List.In x(blocks r) ->List.In y(blocks q) ->beside x y.
Proof.
intros Apart x y I J;destruct(Ykv9 r x I)as(b&n&Sb& ->);destruct(Ykv9 q y J)as(e&m&Se& ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L.
Qed.
Lemma YlnI {F}(s:state 64 F)hp a:Ybl s hp a ->Yl s(Yo a)80=panSem.Word(n2w(Yde(table_arrays_at a))) /\ Yde(table_arrays_at a)<dimword 64.
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots& ((A&B&C) &_) &Header&_).
split;[exact(proj2(Header 80 _(or_intror(or_intror(or_introl eq_refl)))))|].
change(dimword 64)with 18446744073709551616.
change(w2n Qad.Yy)with 2952790016 in C;lia.
Qed.
Definition YlnJ a:=64*Yde(table_arrays_at a).
Theorem YlnK {F}(s u:state 64 F)hp h0 a r q:table_stride a=24 ->table_stride r=24 ->Ybl s hp a ->Ybl s hp r ->Ybl u h0 q ->Yaw q=32 ->Yau(YV r)a ->Yau(YV q)a ->Yau(YV q)r ->exists c d,Yl s(Yo r)24=panSem.Word c/\memaddrs s(Yo r+n2w 24)%w/\Yl u(Yo q)24=panSem.Word d/\memaddrs u(Yo q+n2w 24)%w/\ YlnJ a+128*w2n c+144*w2n d<=251658240.
Proof.
intros Wa Width A R Q W Ar Aq Rq.
destruct(YkvA s hp a A)as(Pa&Ia&_).
destruct(YkvA s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(YkvA u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks a++blocks r++blocks q)).
{ apply YkvB;[exact Pa|exact(YkvB _ _ _ Pr Pq(YlnH r q Rq))|].
intros x y I J;destruct(List.in_app_or _ _ _ J)as[Jr|Jq].
- exact(YlnH a r Ar x y I Jr).
- exact(YlnH a q Aq x y I Jq). }
pose proof(Ykv8 _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pairs(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ia x A|or_intror B=>match List.in_app_or _ _ _ B with or_introl J=>Ir x J|or_intror J=>Iq x J end end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
rewrite Width,Wa in Sum;rewrite W in Wd.
pose proof(N.mul_le_mono_l _ _(Yde(table_arrays_at q)+1)Wd)as Mq.
unfold YlnJ;clear -Sum Mq Hc Hd;lia.
Qed.
End Qdyu.
Module Qdyv.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import QaJ Qa9 QaL QZ Qat.
Open Scope N_scope.
Import ListNotations.
Import Qdyu Qa0 Qbi QaT QJ2.
Lemma YlnL {F}(s:state 64 F)tx old rows warm:List.Forall2(YaU s tx)tx_rows rows ->List.NoDup(List.map Yo((old++rows)++warm)) ->exists a r,List.In a rows/\List.In r rows/\Yo a<>Yo r/\ Yan s tx 16(Yo a) /\table_stride a=24/\ Yan s tx 32(Yo r) /\table_stride r=24.
Proof.
intros R N;rewrite !List.map_app in N.
pose proof(proj2(YOZ _ _(proj1(YOZ _ _ N))))as ND.
clear N;unfold tx_rows in R.
inversion R as[|? s1 u t H1 T1];subst;clear R.
inversion T1 as[|? s2 a t2 H2 T2];subst;clear T1.
inversion T2 as[|? s3 v t3 H3 T3];subst;clear T2.
inversion T3 as[|? s4 r t4 H4 T4];subst;clear T3.
cbn[List.map]in ND;inversion ND as[|? ? _ D];subst;inversion D as[|? ? X _];subst.
destruct H2 as(Sa&_&Wa);destruct H4 as(Sr&_&Wr).
eexists;eexists;split;[shelve|split;[shelve|]].
split;[shelve|exact(conj Sa(conj Wa(conj Sr Wr)))].
Unshelve.
all:try solve[cbn[List.In];tauto].
intro E;apply X;right;left;symmetry;exact E.
Qed.
Definition charged {F}(s:state 64 F)n:=exists tx acc cap,FLOOKUP(globals s)(strlit "ts")=Some(panSem.Val(panSem.Word tx)) /\ Yl s tx 16=panSem.Word acc/\Yl s acc 80=panSem.Word cap/\2*n<=w2n cap.
Lemma YlnM {F}(s:state 64 F)hp a tx n:charged s n ->FLOOKUP(globals s)(strlit "ts")=Some(panSem.Val(panSem.Word tx)) ->Yan s tx 16(Yo a) ->Ybl s hp a ->128*n<=YlnJ a.
Proof.
intros(tx' &acc&cap&T&Slot&Read&B)T' (_&Cell)Ready.
rewrite T' in T;injection T as<-;rewrite Cell in Slot;injection Slot as<-.
destruct(YlnI s hp a Ready)as(C&H);rewrite C in Read;injection Read as<-.
rewrite w2n_n2w,N.mod_small in B by exact H.
unfold YlnJ;lia.
Qed.
End Qdyv.
Module Qdyw.
Import Base.
Open Scope N_scope.
  Definition inner_limit a m:=(251658240-128*a-128*m)/144.
End Qdyw.
Module Qdyx.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QRC QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qao QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QRC Qcg QdPt QXS QdTj Q8E.
Import QdWs IRPreSettled.
Import words alignment.
Import QU.
Import Qao QT.
Import option.
Import QN QT.
Import Qao FrameIterationWork QJ.
Import Qa5j QaM QU Qds QeC Qhc Qfo QmY Q7h Qfl Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY Qao Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ QU Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT QU Qqh QJ QN Qat.
Import HostMemory.
Import QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QRC QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QU QT Qao QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QRC Qcg QdPt QXS Q8E QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz Q8E QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QdWs.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdyk Qdyi.
Import Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QRC QdIw QdPu Q7s.
Open Scope N_scope.
Import Qa9 QaL QPV.
Open Scope N_scope.
Definition joint_at {F}(a:N)(low:N)(z:state 64 F):=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yan z tx 32 out/\Yan z out 24 c/\ w2n c<=1966078/\ forall st,reached Ybf z YgN st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\128*a+128*w2n c+144*w2n d<=251658240.
Definition joint_counts {F}(a:N)(z:state 64 F):=joint_at a 0 z.
Definition YlnN a:=858993459200-436906*a.
Definition row_fixed:N:=YA YEf+(item_price+(1+(YA YeN3+(YA YeN4+Ykv1 0 0+YA(@panLang.Skip 64))+YA YeN5))).
Definition tail_joint a e:N:=tail_cost 0 0 0+(YA outer_loop+row_fixed)*1966078+(YA YJy+e)*(YlnN a).
Lemma tail_joint_cost a e m c:m<=1966078 ->m*c<=YlnN a ->tail_cost e m c<=tail_joint a e.
Proof.
intros L Pr.
assert(Row:row_cost e c<=row_fixed+(YA YJy+e)*c).
{ unfold row_cost,row_fixed,Ykv1;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(YA outer_loop+row_cost e c)*m).
{ unfold tail_cost;generalize(YA outer_loop+row_cost e c)(YA outer_loop+row_cost 0 0);intros;lia. }
rewrite A;unfold tail_joint.
clear A;revert Row;generalize(tail_cost 0 0 0)(row_cost e c)row_fixed(YA YJy+e);intros base row fixed w Row.
generalize(YA outer_loop);intro o.
transitivity(base+(o+(fixed+w*c))*m).
- apply N.add_le_mono_l,N.mul_le_mono_r;lia.
- assert(X:(o+fixed)*m<=(o+fixed)*1966078)by(apply N.mul_le_mono_l;exact L).
assert(Y:w*(m*c)<=w*(YlnN a))by(apply N.mul_le_mono_l;exact Pr).
clear -X Y;replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Section Combined.
Context {F:Type}(C terminal:N).
Definition single_tail a e:N:=terminal+row_cost e 1747626+e*1966078+tail_joint a e.
End Combined.
Definition YlnO a:=single_tail economical_price a Qdys.lean_price.
End Qdyx.
Module Qdyy.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl QrC Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaR Qa0 QaT Qat Q3Y Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw Q7s QMv QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QRC Qcg QXS QdTj Qcz.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QNJ QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcz Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY QQ Qdc QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QG QT QN QJ QQ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QQ QJ QN Qat QG.
Import HostMemory.
Import QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaR Qa0 QaT Qat Q3Y QJG Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw Q7s QMv QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ Qem Qgc QeN Qfl QrC Qso Qwq QsZ QMv QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QRC Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QCZ QdPx QdPz QdQ0 QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ QdQA QdTl QXS.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qgc QeN QaR Qa0 QaT Qat Q3Y Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw QdPu Q7s QMv.
Open Scope N_scope.
Import QJG Qa9 QaL QrC QPV.
Open Scope N_scope.
Import lemmas.
Import Qdyx Qdyu Qdyv.
Lemma joint_from_directory(initial z:S)bs tx msg fence first owns h0 outer sources low n:charged z n ->mapped initial ->reached QG.entry_call initial Ybf z ->Y7 z bs tx msg fence first owns ->(forall p k,Yc9 sources p k ->owns p k) ->Yhu z tx h0 outer sources -> (forall st,reached Ybf z YgN st ->low<=clock st ->(exists X,Yhf st h0 sources X) /\YjN z st tx) ->joint_at n low z.
Proof.
intros Charged M Root Tabs Cover Dir All.
pose proof Dir as(Ts&Slot&_).
pose proof Tabs as(hp&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&Sep) &ND&_).
destruct(YlnL z tx old fresh warm Fresh ND)as(a&r&Ia&Ir&Ne&Sa&Wa&Sr&Width).
assert(Each:forall x,List.In x fresh ->List.In x((old++fresh)++warm)).
{ intros x Ix;apply List.in_or_app;left;apply List.in_or_app;right;exact Ix. }
destruct(Rdy r(Each r Ir))as(Rr&Away).
destruct(Rdy a(Each a Ia))as(Ra&Clear).
pose proof(YlnM z hp a tx n Charged Ts Sa Ra)as Bound.
destruct(Qdyt.single_entries z hp r Width Rr)as(c&Cc&Dc&Le).
exists tx,(Yo r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeNE Ybf initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&key0&ptr0&_&_&Item&_&Ptr&_).
destruct(YkNm en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkN9 initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:Yau(YV q)r)by(intros b len e k J Seg;exact(Away b len e k(Cover b len(ex_intro _ q(conj I(conj Wd J))))Seg)).
assert(Aq:Yau(YV q)a)by(intros b k e l J Seg;exact(Clear b k e l(Cover b k(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(YlnK z st hp h0 a r q Wa Width Ra Rr Rq Wd(Sep a r(Each a Ia)(Each r Ir)Ne)Aq Apart)as(c1&d&C1&_&Cn&Dd&Sum).
rewrite Cc in C1;injection C1 as<-;exists ptr,d;rewrite<-Ad in*.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|clear -Bound Sum;lia]].
Qed.
Definition accounts_at {F}(b:state 64 F):=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yan b tx 16 acc/\Yan b acc 24 c/\w2n c<=1966078/\charged b(w2n c).
Lemma owned_accounts(b:S)bs tx msg fence first owns:Y7 b bs tx msg fence first owns ->accounts_at b.
Proof.
intros(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YA2 _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yan b tx 16(Yo r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(Qdyt.single_entries b hp r Width Rr)as(c&Cc&Dc&Le).
exists tx,(Yo r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
destruct(YkvA b hp r Rr)as(_&_&c1&Same&_&Count&_).
rewrite Cc in Same;injection Same as<-.
destruct(YlnI b hp r Rr)as(Read&Small).
exists tx,(Yo r), (n2w(Yde(table_arrays_at r))).
split;[exact Ts|split;[exact(proj2 Sr)|split;[exact Read|]]].
rewrite w2n_n2w,N.mod_small by exact Small;exact Count.
Qed.
Lemma accounts_clock {F}(c:N)(b:state 64 F):accounts_at(Ycw c b) ->accounts_at b.
Proof. exact(fun H=>H). Qed.
Lemma accounts_frame {F}(b s:state 64 F):Yj s=Yj b ->accounts_at b ->accounts_at s.
Proof. intros E H;change(accounts_at(Yj s));rewrite E;exact H. Qed.
Lemma joint_more {F}(a c:N)(z:state 64 F):joint_at a c(Ycw c z) ->joint_counts a z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|]]]].
intros st At _;exact(All(Ycw c st)(Yg3 c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
End Qdyy.
Module Qdyz.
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
Import QT QN QJ QbY QQ Qdc QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ QbY QZ Qae Qad Qab Qh5 Qas QET QaM.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Import finite_map.
Import panLang.
Import QhA Qkb Qad Qae.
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
Import QZ QT QU Qqh QQ QJ QN Qat QG Qae.
Import HostMemory.
Import QaL Qat Qa9 QZ QaQ QaM QJ Qab QQ Qad QvP Qh5 QyK.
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
Import QZ QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QGg QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaR QaT Qat QaJ Q3Y Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw QdPu Q7s QMv.
Open Scope N_scope.
Import Qkk Qa9 Qae QaL QdPv QPV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Import QXS Qcz Qet QH0 Qbh Qdyt Qdyu Qdyv Qdya.
  Definition pair_at {F}(low:N)(sys z:state 64 F):Prop:=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yan z tx 32 out/\Yan z out 24 c/\ w2n c<=1966078/\room z+160+128*w2n c<=room sys/\ forall st,reached Ybf z YgN st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\128*w2n c+144*w2n d<=251658240/\room z+128*w2n c+144*w2n d<=room sys.
Lemma YlnP {F}(s u:state 64 F)hp h0 r q(lo:N):table_stride r=24 ->Ybl s hp r ->Ybl u h0 q ->Yaw q=32 ->Yau(YV q)r ->lo<=w2n hp -> (forall b n,YV r b n ->lo<=w2n b/\w2n b+n<=w2n hp) -> (forall b n,YV q b n ->lo<=w2n b/\w2n b+n<=w2n hp) ->exists c d,Yl s(Yo r)24=panSem.Word c/\Yl u(Yo q)24=panSem.Word d/\memaddrs u(Yo q+n2w 24)%w/\ lo+128*w2n c+144*w2n d<=w2n hp.
Proof.
intros Width R Q W Apart Order Br Bq.
destruct(YkvA s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(YkvA u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Cn|split;[exact Dd|]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q))by exact(YkvB _ _ _ Pr Pq(YlnH r q Apart)).
pose proof(Ykv8 _ _ lo(w2n hp) (le_n _)Order Pairs(fun x I=>match List.in_app_or _ _ _ I with or_introl J=>match Ykv9 r x J with ex_intro _ b(ex_intro _ n(conj Seg E))=>eq_ind_r(fun y=>0<snd y/\lo<=fst y/\fst y+snd y<=w2n hp) (conj(eq_ind x(fun y=>0<snd y)(proj1(Ir x J))_ E) (Br b n Seg))E end|or_intror J=>match Ykv9 q x J with ex_intro _ b(ex_intro _ n(conj Seg E))=>eq_ind_r(fun y=>0<snd y/\lo<=fst y/\fst y+snd y<=w2n hp) (conj(eq_ind x(fun y=>0<snd y)(proj1(Iq x J))_ E) (Bq b n Seg))E end end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
rewrite Width in Sum;rewrite W in Wd.
pose proof(N.mul_le_mono_l _ _(Yde(table_arrays_at q)+1)Wd)as Mq.
clear -Sum Mq Hc Hd Order;lia.
Qed.
Lemma YlnQ(initial sys z:S)bs tx msg fence first owns h0 outer sources low:mapped initial ->reached QG.entry_call initial Ybf z -> (forall h,Yn sys h ->w2n h<=w2n tx) ->w2n tx+72<=w2n(Yo outer) ->Y7 z bs tx msg fence first owns ->(forall p k,Yc9 sources p k ->owns p k) -> (forall p k,Yc9 sources p k ->w2n tx+96<=w2n p) ->Yhu z tx h0 outer sources -> (forall st,reached Ybf z YgN st ->low<=clock st ->(exists X,Yhf st h0 sources X) /\YjN z st tx) ->pair_at low sys z.
Proof.
intros M Root Limit Floor Tabs Cover High Dir All.
destruct(delta_from_directory sys z bs tx msg fence first owns h0 outer sources Limit Floor Tabs Dir)as(tx1&out&c&Ts1&Slot1&Cell&Took).
pose proof Dir as(Ts&Slot&_);rewrite Ts in Ts1;injection Ts1 as<-.
pose proof Tabs as(hp&old&fresh&warm&Hp&_&Cap&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&_) &ND&Fit).
destruct(YlnL z tx old fresh warm Fresh ND)as(a&r&_&Ir&_&_&_&Sr&Width).
destruct(Rdy r ltac:(apply List.in_or_app;left;apply List.in_or_app;right;exact Ir))as(Rr&Away).
pose proof(proj2 Slot)as So;rewrite(proj2 Sr)in So;injection So as Eq.
pose proof(proj2 Slot1)as So;rewrite(proj2 Sr)in So;injection So as Eo.
rewrite<-Eq in Floor.
assert(Few:w2n c<=1966078).
{ destruct(Qdyt.single_entries z hp r Width Rr)as(c0&Cc&_&Le).
pose proof(proj2 Cell)as C2;rewrite<-Eo,Cc in C2;injection C2 as<-;exact Le. }
exists tx,out,c;split;[exact Ts|split;[exact Slot1|split;[exact Cell|split;[exact Few|split;[exact Took|]]]]].
assert(Br:forall b n,YV r b n ->w2n tx+72<=w2n b/\w2n b+n<=w2n hp).
{ intros b n Seg;pose proof(Ymk z hp r b n Rr Seg);split;[lia|].
destruct Rr as(Base&Key&Wide&Cont).
exact(proj2(proj2(YcE z hp _ _ _ _ Cont Base Wide b n Seg))). }
assert(Order:w2n tx+72<=w2n hp).
{ destruct(Br(Yo r)88 ltac:(unfold YV,Yr5;left;split;reflexivity));lia. }
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeNE Ybf initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&key0&ptr0&_&_&Item&_&Ptr&_).
destruct(YkNm en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkN9 initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Own:forall b n,YV q b n ->Yc9 sources b n)by(intros b n J;exact(ex_intro _ q(conj I(conj Wd J)))).
assert(Apart:Yau(YV q)r)by(intros b len e k J Seg;exact(Away b len e k(Cover b len(Own b len J))Seg)).
assert(Bq:forall b n,YV q b n ->w2n tx+72<=w2n b/\w2n b+n<=w2n hp).
{ intros b n J;pose proof(High b n(Own b n J));pose proof(Fit b n(Cover b n(Own b n J)))as(_&_&End);split;lia. }
destruct(YlnP z st hp h0 r q(w2n tx+72)Width Rr Rq Wd Apart Order Br Bq)as(c1&d&C1&Cn&Dd&Sum).
pose proof(proj2 Cell)as C2;rewrite<-Eo,C1 in C2;injection C2 as ->.
destruct(Qdyt.joint_entries z st hp h0 r q Width Rr Rq Wd Apart)as(c2&d2&E1&_&E2&_&Whole).
rewrite C1 in E1;injection E1 as<-;rewrite Cn in E2;injection E2 as<-.
exists ptr,d;rewrite<-Ad in*;split;[exact Ptr|split;[split;[exact Dd|exact Cn]|split;[exact Whole|]]].
unfold room,YoG,Yn in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Cap).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;clear -Sum Limit Cap Order;lia.
Qed.
End Qdyz.
Module Qdz0.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdyZ Qdya Qdyz.
Lemma YlnR {F}(c:N)(sys z:state 64 F):pair_at c(Ycw c sys)(Ycw c z) ->pair_at 0 sys z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Few&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Few|split;[exact Le|]]]]].
intros st At _;exact(All(Ycw c st)(Yg3 c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Theorem YlnS input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(z:S),reached QG.entry_call start Yae sys ->reached Yae sys Ybf z ->lower+1<=clock z ->pair_at(lower+1)sys z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YkvI sys z(YN _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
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
destruct(builder_directory_floor out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Limit&Floor&Dir& (owns&Tabs&Cover) &High&All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)). }
refine(YlnQ start sys z1 bs tx msg fence first owns h0 outer sources(lower+1)M(reached_trans _ _ _ _ _ _ Root At)Limit Floor Tabs Cover High Dir All).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem Yb5t:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys Ybf z ->pair_at 0 sys z).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
refine(YlnR 1 sys z(YlnS input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At) (N.le_add_l _ _))).
Qed.
End Facts.
End Qdz0.
Module Qdz1.
Import QT QbT Qao QQ QN QbM Qay QaP QJ Qcz Qcg.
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
Import QbT QaP QeQ Qay QbM Qao QT QN QaN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QiA.
  Section Rules.
Context {F:Type}.
Variables C E:N.
Implicit Types s t u z:state 64 F.
Definition pot(r:option(panSem.result 64))t:N:=if alive r then C*room t+E else 0.
Definition reserved s p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k+pot r t<=b+(C*room s+E) /\(alive r=true ->has_heap t).
Lemma YlnT s p a b:reserved s p a ->a<=b ->reserved s p b.
Proof. intros P L r t k Ev Nt W;destruct(P r t k Ev Nt W)as(X&Y);split;[lia|exact Y]. Qed.
Lemma YlnU s p b:floor_ok p=true ->mapped s ->has_heap s ->QbT.Ybq s p b ->reserved s p b.
Proof.
intros Ok M H B r t k Ev Nt W;pose proof(B r t k Ev Nt W)as X.
destruct(alive r)eqn:A;[|split;[unfold pot;rewrite A;lia|congruence]].
destruct(YdS p s t r Ok M H Ev(YkZ3 _ A))as(U&Y);split;[|intros _;exact Y].
unfold pot;rewrite A;pose proof(N.mul_le_mono_l _ _ C U);lia.
Qed.
  Lemma YlnV s p b f:Ycl C s p b ->QbT.Ybq s p f ->f<=b+E ->reserved s p b.
Proof.
intros A B Le r t k Ev Nt W;pose proof(B r t k Ev Nt W)as X;unfold pot;destruct(alive r)eqn:Al.
- destruct(A r t k Ev Nt W Al)as(U&Y);split;[lia|intros _;exact Y].
- split;[lia|discriminate].
Qed.
Lemma YlnW s p b:reserved s p b ->QbT.Ybq s p(b+(C*room s+E)).
Proof. intros P r t k Ev Nt W;destruct(P r t k Ev Nt W)as(X&_);lia. Qed.
Local Ltac failed:=split;[unfold pot;cbn[alive resumes];lia|discriminate].
Lemma YlnX s key sh e q n:has_heap s ->(forall v,eval s e=Some v ->sh=shape_of v ->reserved(set_var key v s)q n) ->reserved s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Hs Q r t k Ev Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval s e)as[v|]eqn:V;[|injection Ev as<- <-;injection W as<-;failed].
destruct(bool_decide _)eqn:Bs;[|injection Ev as<- <-;try(injection W as<-;failed)].
- assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection Ev as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl Shp o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[lazymatch goal with|-_+pot ?r ?w<=_=>change(pot r w)with(pot r z)end;lia|exact G].
Qed.
Lemma YlnY s p q a b:reserved s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->reserved u q b) ->reserved s(Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k Ev Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev;rewrite fix_clock_evaluate in Ev.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection Ev as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[lazymatch goal with|-?w+_<=_=>change w with(1+j)end;lia|exact Y].
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);change(pot None u)with(C*room u+E)in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ Ev Nt Hw)as(X2&Y2).
injection W as<-;split;[lazymatch goal with|-?w+_<=_=>change w with(1+(j+h))end;lia|exact Y2].
Qed.
Lemma res_if s e p q n:(forall w,eval s e=Some(ValWord w) ->reserved s(if negb(bool_decide(w=n2w 0))then p else q)n) ->reserved s(If e p q) (YA(If e p q)+n).
Proof.
intros P r t k Ev Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection Ev as<- <-;injection W as<-;failed].
rewrite<-?YaO in W;specialize(P w eq_refl).
destruct(bool_decide(w=n2w 0));cbn[negb]in*.
- destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
destruct(P _ _ _ Ev Nt J)as(X&Y);split;[lia|exact Y].
- destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
destruct(P _ _ _ Ev Nt J)as(X&Y);split;[lia|exact Y].
Qed.
Local Ltac ended W X Y:=injection W as<-;split;[lazymatch goal with|-_+pot ?r ?w<=_=>first[change(pot r w)with 0|idtac]end;repeat match goal with|-context[pot ?r(empty_locals ?z)]=>change(pot r(empty_locals z))with(pot r z)end;lia|first[discriminate|exact Y]].
Lemma YlnZ s key sh f args q a b:mapped s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->reserved(set_locals ls(dec_clock s))body a) -> (forall en z v body ls rt,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->sh=shape_of v ->en=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->reserved en q b) ->reserved s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros M P Q r t k Ev good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Ev as<- <-;injection W as<-;failed].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection Ev as<- <-;injection W as<-;failed].
destruct(clock s=?0)eqn:Z;[injection Ev as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in Ev.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection Ev as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection Ev as<- <-;ended W X Y].
change(pot(Some(panSem.Return v))z)with(C*room z+E)in X.
destruct(andb _ _)eqn:Sh;[|injection Ev as<- <-;injection W as<-;failed].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection Ev as<- <-;destruct(Q entry z v body ls rt En B ltac:(congruence)eq_refl ltac:(eapply continuation_run;eassumption)Mz(Y eq_refl)o2 y h Qe good Hw)as(X2&Y2);change(room entry)with(room z)in X2 end.
injection W as<-;split;[lazymatch goal with|-_+pot ?r ?w<=_=>change(pot r w)with(pot r y)end;lia|exact Y2].
Qed.
  Lemma Ylna s f args a:mapped s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->reserved(set_locals ls(dec_clock s))body a) ->reserved s(panLang.Call(Some(None,None))f args) (YA(panLang.Call(Some(None,None))f args)+a).
Proof.
intros M P r t k Ev good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Ev as<- <-;injection W as<-;failed].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection Ev as<- <-;injection W as<-;failed].
destruct(clock s=?0)eqn:Z;[injection Ev as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in Ev.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection Ev as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(W0:Some(YA(panLang.Call(Some(None,None))f args)+(j+0))=Some k)by(destruct o as[[]|];exact W);rewrite N.add_0_r in W0;clear W;rename W0 into W.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Ev;try solve[injection Ev as<- <-;ended W X Y].
change(pot(Some(panSem.Return v))z)with(C*room z+E)in X.
destruct(negb _)in Ev;injection Ev as<- <-;injection W as<-;[failed|].
split;[lazymatch goal with|-_+pot _ ?w<=_=>change(pot None w)with(C*room z+E)end;lia|intros _;exact(Y eq_refl)].
Qed.
Theorem Ylnb g body(inv:state 64 F ->N ->Prop)price: (forall s n v,inv s n ->mapped s ->has_heap s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->reserved(dec_clock s)body price/\ forall r u,evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->forall n s,inv s n ->mapped s ->has_heap s ->reserved s(While g body) (YA(While g body)+(YA(While g body)+price)*n).
Proof.
intros step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I M H r t k Ev good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite Ev in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;failed].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[change(pot None s)with(C*room s+E);lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(step s n v I M H G Nz K)as(Pay&Next);specialize(Next res u B nt).
destruct(Yaz YA body(dec_clock s))as[j J].
destruct(Pay _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaO,J in W.
assert(Grow:forall m,m<n ->(YA(While g body)+price)*m+(YA(While g body)+price)<=(YA(While g body)+price)*n).
{ intros m Lt;rewrite<-N.mul_succ_r;apply N.mul_le_mono_l;lia. }
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[pose proof(Grow 0 Next)as G0;rewrite N.mul_0_r in G0;injection W as<-;injection E0 as -> ->;split;[first[lia|unfold pot in*;cbn[alive resumes]in*;lia]|first[discriminate|exact Y|intros _;exact(Y eq_refl)]]].
- lazymatch type of X with _+pot ?r ?w<=_=>change(pot r w)with(C*room w+E)in X end;destruct Next as(m&smaller&next);pose proof(Grow m smaller)as G0;destruct(Yaz YA(While g body)u)as[h Hw];destruct(IH _ smaller u next(YI _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[lia|exact Y2].
- lazymatch type of X with _+pot ?r ?w<=_=>change(pot r w)with(C*room w+E)in X end;destruct Next as(m&smaller&next);pose proof(Grow m smaller)as G0;destruct(Yaz YA(While g body)u)as[h Hw];destruct(IH _ smaller u next(YI _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[lia|exact Y2].
Qed.
End Rules.
End Qdz1.
Module Qdz2.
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
Import QT QN QU QZ Qny QQ Qk9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDz Qdo QaN QbAa Qef QVb.
Import Parameters.
Import QnC Qat Qcg QbM Qao QJ.
Open Scope N_scope.
Import QdK7 Qa8 QcQ QcL QdLG QdJO QRM Qbn.
Import lemmas.
Import QZ Qny Qk9 QaDz Qdo QaN QbAa Qcg QbM Qao QdK7 Qa8 QcQ QcL QdLG QdJO QRM Qbn QdXj Q2U Qat Qek QoC QmI Qa9 QQ QG QJ Qab Qac QU Qad Qae QT QN QaJ QEH QVb Qok QnC Qap Qef QdLI Qca QiA Qdz1.
Import panSem panProps.
  Definition heap_rate:N:=12.
Definition trap:N:=QdVR.YJ9.
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Lemma YOk {F}(s:state 64 F)args b ls rt:code s=Yi ->QJ.entry_call s(strlit "htab_set")args b ls rt ->b=set_body/\exists v,FLOOKUP ls(strlit "value")=Some(Val v).
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(set_body,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in L;destruct(andb _ _)eqn:B in L;[|discriminate L];injection L as<- <- <-;split;[reflexivity|].
apply andb_true_iff in B as[_ B];apply bool_decide_spec in B.
inversion B as[|? a0 ? l0 _ B0];subst;inversion B0 as[|? a1 ? l1 _ B1];subst;inversion B1 as[|? c ? l2 X B2];subst;inversion B2;subst.
destruct c as[x| |];cbn[snd shape_of]in X;try discriminate X;exists x;reflexivity.
Qed.
Lemma Ylnc {F}(s:state 64 F)p n:floor_ok p=true ->mapped s ->has_heap s ->@Yb1 F YA p n ->reserved heap_rate trap s p n.
Proof. intros Fl M H B;exact(YlnU _ _ _ _ _ Fl M H(fun r t k=>B s r t k M)). Qed.
Lemma Ylnd {F}(s:state 64 F)args b ls rt:mapped s ->has_heap s ->QJ.entry_call s(strlit "htab_set")args b ls rt -> (exists hp r,YGP(set_locals ls(dec_clock s))hp r) ->reserved heap_rate trap(set_locals ls(dec_clock s))b QM3.YmN.
Proof.
intros M H En(hp&r&Rd);destruct(YOk s args b ls rt(proj1 M)En)as(-> &v&V).
apply(YlnV _ _ _ _ _ trap).
- refine(QM3.YkbU heap_rate _ hp r v _ Rd H V);vm_compute;discriminate.
- intros r0 t0 k0;exact(QdVR.YWs F(set_locals ls(dec_clock s))r0 t0 k0 M).
- lia.
Qed.
Lemma Ylne {F}(s:state 64 F)f args b ls rt n:mapped s ->has_heap s ->QJ.entry_call s f args b ls rt ->floor_ok(bodyof f)=true ->@Yb1 F YA(bodyof f)n ->reserved heap_rate trap(set_locals ls(dec_clock s))b n.
Proof.
intros M H En Fl B;pose proof(Qca.entry_body _ _ _ _ _ _(proj1 M)En)as Eb;assert(b=bodyof f)as ->by(first[exact Eb|exact(eq_sym Eb)]).
exact(Ylnc(set_locals ls(dec_clock s))_ _ Fl M H B).
Qed.
Lemma Ylnf {F}root(start s:state 64 F):YkZa root start ->reached root start YCg s ->mapped s ->has_heap s ->reserved heap_rate trap s YCg 60794.
Proof.
intros P At M H;pose proof YblS as Bs;rewrite Bs in At|-*.
eapply YlnT;[apply(YlnZ _ _ _ _ _ _ _ _ 53 60738);[exact M| |]|].
- intros b ls rt En;apply(Ylne s _ _ b ls rt 53 M H En);[vm_compute;reflexivity|].
exact(YdY Ytj Ywd(Yh guestFn_htab_item)53 eq_refl).
- intros en z v b ls rt _ _ _ _ Ed Me He;pose proof(reached_child _ _ _ _ _ _ At Ed)as Ae;rewrite YblT in Ae|-*.
apply(YlnY _ _ _ _ _ 60733 4).
+assert(Is:exists g args,item_if=If g(panLang.Call(Some(None,None))(strlit "htab_set")args)panLang.Skip)by(vm_compute;eauto).
destruct Is as(g&args&Is);pose proof(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))as Ai;rewrite Is in Ai|-*.
set(call:=(panLang.Call(Some(None,None))(strlit "htab_set")args):prog 64)in*.
assert(Sc:YA(If g call panLang.Skip)+(YA call+QM3.YmN)<=60733/\1<=YA call+QM3.YmN).
{ assert(Q:(YA item_if+(YA(match item_if with If _ c _=>c|_=>panLang.Skip end)+QM3.YmN)<=?60733)=true)by(vm_compute;reflexivity).
rewrite Is in Q;apply N.leb_le in Q;split;[exact Q|unfold QM3.YmN;lia]. }
refine(YlnT _ _ _ _ _ _(res_if _ _ _ _ _ _(YA call+QM3.YmN)_)(proj1 Sc));intros w G;pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ G))as Ab.
destruct(bool_decide(w=n2w 0))eqn:Bw;cbn[negb]in*.
*apply(YlnT _ _ _ _ 1);[|exact(proj2 Sc)].
apply Ylnc;[vm_compute;reflexivity|exact Me|exact He|exact(@YdY F _ YFD panLang.Skip 1 eq_refl)].
*apply Ylna;[exact Me|];intros b1 ls1 rt1 En1;apply(Ylnd en args b1 ls1 rt1 Me He En1).
destruct(YOk en args b1 ls1 rt1(proj1 Me)En1)as(-> &_).
exact(P _(reached_child _ _ _ _ _ _ Ab(called_run _ _ _ en _ _ _ En1))).
+intros u E Hu;apply Ylnc;[vm_compute;reflexivity|exact(YI _ _ _ _ E Me)|exact Hu|].
exact(YdY Ytj Ywd YblR 4 eq_refl).
- vm_compute;discriminate.
Qed.
Local Opaque YCg.
Theorem scan_reserved {F} root(start s:state 64 F)count:YkZa root start ->reached root start union_scan s ->mapped s ->has_heap s ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->reserved heap_rate trap s union_scan(4+60798*YD3 count).
Proof.
intros P A M H Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCg).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>reached root start union_scan st/\Ya st bound count/\ exists i,Ya st index_key i/\ fuel=YeS count-YeS i).
refine(Ylnb heap_rate trap scan_guard body Inv 60794 _(YD3 count)s _ M H).
- intros st fuel flag(Rs&Nval&i&Ival& ->)Ms Hs G NZ Live.
pose proof(reached_child _ _ _ _ _ _ Rs(while_body_run scan_guard body st flag G NZ Live))as Rb.
split;[exact(Ylnf root start(dec_clock st)P Rb Ms Hs)|intros res u B Good].
pose proof(fun W=>reached_child _ _ _ _ _ _ Rs(while_next_run scan_guard body st flag res u G NZ Live B W))as Rn.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:YeS i<YeS count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiM body Falls _ _ _ B)|].
pose proof(YhI index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YO9 i 1(YeS count)Lt ltac:(rewrite N.add_0_r;unfold YeS;apply N.mod_lt;discriminate))as Step.
exists(YeS count-YeS(i+n2w 1)%w);split;[lia|].
split;[exact(Rn ltac:(auto))|split;[unfold Ya;rewrite(Ybg bound body Keeps _ _ _ B Logic.I);exact Nval|]].
exists(i+n2w 1)%w;auto.
- split;[exact A|split;[exact Count|exists(n2w 0);auto]].
Qed.
Definition Ylng n:=20+60798*n.
Theorem union_reserved {F}(s:state 64 F)src count n:mapped s ->has_heap s ->YkZa YxV s ->Ya s(strlit "src")src ->Yl s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->reserved heap_rate trap s YxV(Ylng n).
Proof.
intros M H P Src Count Le Small.
set(e:=panLang.Load One(increment(strlit "src")(n2w 24)):exp 64).
assert(Sh:YxV=Dec(strlit "cap")One e(Dec(strlit "i")One(Const(n2w 0))(Seq union_scan(panLang.Return(Const(n2w 0))))) /\YA YxV=5)by(split;vm_compute;reflexivity).
destruct Sh as(Sh&St);pose proof(reached_root YxV s)as R0;rewrite Sh in R0 at 2.
eapply YlnT;[rewrite Sh at 1;apply YlnX;[exact H|];intros cap A Sv|].
- pose proof A as A0;assert(Ee:exists c0,cap=ValWord c0/\c0=count).
{ exists count;split;[|reflexivity].
exact(YsQ _ _ _ _ _ _ Src Count A). }
destruct Ee as(c0& -> & ->).
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ A0 Sv))as R1.
apply YlnX;[exact H|];intros i Ei Si;pose proof Ei as Ei0;cbn[eval]in Ei;injection Ei as<-.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Ei0 Si))as R2.
apply(YlnY _ _ _ _ _(4+60798*YD3 count)2).
+refine(scan_reserved YxV s _ count P(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M H _ _);unfold Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+intros u E Hu;apply Ylnc;[vm_compute;reflexivity|exact(YI _ _ _ _ E M)|exact Hu|].
exact(@YdY F _ YFD(panLang.Return(Const(n2w 0)))2 eq_refl).
- rewrite<-Sh,St;change(YA(Dec(strlit "i")One(Const(n2w 0))(Seq union_scan(panLang.Return(Const(n2w 0)))):prog 64))with 2.
pose proof(YkTR count n Le Small);unfold Ylng;lia.
Qed.
Import alignment.
Theorem Ylnh {F} (initial s:state 64 F)hp owns dst rows src count n:mapped initial ->reached QG.entry_call initial YxV s ->Ya s(strlit "src")(Yo src) ->Ya s(strlit "dst")(Yo dst) ->List.In src rows ->Yaw src=Yaw dst -> (forall q,List.In q rows ->Yo dst<>Yo q) -> (forall b m,owns b m ->88<=w2n b/\24<=m/\w2n b+m<=w2n hp) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB s hp dst ->Ydn s hp owns(dst::rows) ->Yl s(Yo src)24=panSem.Word count ->w2n count<=n ->n<2^63 ->reserved heap_rate trap s YxV(Ylng n).
Proof.
intros M R Src Dst Peer Width Unique Bounds H A Hi Strong G.
refine(union_reserved s(Yo src)count n(path_mapped _ _ _ _ M R)_(Ykhx initial s hp owns dst rows src M R Src Dst Peer Width Unique Bounds H A Hi Strong G)Src).
exists 0,hp;split;[exact H|lia].
Qed.
End Qdz2.
Module Qdz3.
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
Import SiteTracker QY Qaq QdXk Qdz1 Qdz2 QdLK.
Lemma direct_credit {F}(initial s:state 64 F)hp owns bs ts arr old others off args ls rt:mapped initial ->reached QG.entry_call initial union_code(set_locals ls(dec_clock s)) ->code s=Yi ->Yh7 s hp owns bs ts arr old others ->List.In off YT1 ->YJ(Yy3 off)(strlit "htab_union_into")args ->QJ.entry_call s(strlit "htab_union_into")args union_code ls rt ->reserved heap_rate trap(set_locals ls(dec_clock s))union_code(Ylng inner_limit).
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
exact(Ylnh initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem inner_credit {F}(initial s en:state 64 F)hp owns bs ts arr old o1 dst o2 src n:mapped initial ->reached QG.entry_call initial union_body en ->Yj en=Yj s ->Ya en(strlit "src")(Yo src) ->Ya en(strlit "dst")(Yo dst) ->List.In src(old++o1++o2) ->Yaw src=Yaw dst ->YaB s hp dst ->Yh7 s hp owns bs ts arr old(o1++dst::o2) ->Yl en(Yo src)24=panSem.Word n ->w2n n<=inner_limit ->reserved heap_rate trap en union_body(Ylng inner_limit).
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
exact(Ylnh initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem direct_credits {F}(initial x:state 64 F)hp owns bs ts arr old others q c:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->YkiE q=true ->lreach merge_program x q c -> (exists off,List.In off YT1/\q=Yy3 off/\ forall args ls rt,YJ q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->reached QG.entry_call initial union_code(set_locals ls(dec_clock c)) ->reserved heap_rate trap(set_locals ls(dec_clock c))union_code(Ylng inner_limit)) \/exists y,reached merge_program x Yuo y/\YkiI owns bs ts arr others y/\lreach Yuo y q c.
Proof.
intros M At T N L.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L)))as Cc.
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(YkiF(YkiI owns bs ts arr others)initial(YkiJ initial owns bs ts arr others M)Yuo YT1 x q c(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off&I& -> &h&old2&Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
intros Root;exact(direct_credit initial c h owns bs ts arr old2 others off args ls rt M Root Cc Tc I Here En).
Qed.
End Qdz3.
Module Qdz4.
Import QaX QaCs.
Import Qem QeN QMv QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal QbM.
Import Qax1 Qa9 Qat QaJ Qbh QT QU QQ QN Qha Qab QaT QJ Qau Qax2 QKz Qef Qax5.
Import SiteTracker.
Import Qawz QiN QaQ.
Import Qpa.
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
Import Qab QaM QaX QaQ Qat QaCs.
Import QN QT QJ Qem QeN QMv QdJH Qfl.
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
Import Qax1 Qa9 Qat QaJ Qbh QT QU QQ QN Qha Qab QaT QJ Qau.
Import Qax2 QKz Qef Qax5.
Import SiteTracker.
Import Permutation.
Import Qawz.
Import lemmas.
Import QiN QaQ.
Import Qpa.
Import QG QbX QaM.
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
Import Qdz1 Qdz2 Qdz3.
Lemma miss_credit {F}(initial u2 w2:state 64 F)owns bs ts arr o b flag key src:mapped u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->Yf3N owns bs ts arr o b key src(Yj u2) ->evaluate(miss_arm,u2)=(None,w2) ->forall locals2 dw,mapped initial ->reached QG.entry_call initial union_code(set_locals locals2(dec_clock w2)) ->FLOOKUP(locals w2)(strlit "binner")=Some(ValWord dw) ->FLOOKUP locals2(strlit "dst")=Some(ValWord dw) ->FLOOKUP locals2(strlit "src")=Some(ValWord src) ->reserved heap_rate trap(set_locals locals2(dec_clock w2))union_code(Ylng inner_limit).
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
End Qdz4.
Module Qdz5.
Import QaX QaCs.
Import Qem QeN QMv QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal QbM.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT Qaq QJ Qef Qax5 Q56.
Import SiteTracker.
Import Qax9 Qax8 QiN QZ QaQ.
Import QbC.
Import QG QFU QbX Qvg QaM QaN QtX QBh QE1 Q4b Qbp QhK QfI.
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
Import QU QaN QQ ProtectedGlobal QbM.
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
Import QaN.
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
Import Qdz1 Qdz2 Qdz3 QbC Qdz4 QdPP.
Theorem round_credit {F}(initial s:state 64 F)owns bs ts arr o b site c args ls rt:mapped s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->YKV owns bs ts arr o b(Yj s) ->lreach YS6 s site c ->YJ site(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->mapped initial ->reached QG.entry_call initial union_code(set_locals ls(dec_clock c)) ->reserved heap_rate trap(set_locals ls(dec_clock c))union_code(Ylng inner_limit).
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
End Qdz5.
Module Qdz6.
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
Import Qdz1 Qdz2 Qdz3 Qdz5 QdPP.
Theorem merge_union_credits {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->YUV x hp old others Src bs ts bw ow -> (forall u,reached merge_program x union_code u ->reserved heap_rate trap u union_code(Ylng inner_limit)).
Proof.
intros M At T S;pose proof(YN _ _(proj1 M)_ _ At)as Cx.
intros u Ru;pose proof(reached_trans _ _ _ _ _ _ At Ru)as Root.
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
End Qdz6.
Module Qdz7.
Import Qk9 Qcg QnC Qca QiA Qdz1 QaX QaCs.
Import Qem QeN QMv QdJ6 QdJH Qfl QbY QdJG QdJI QdJO Qhj Qa8.
Import ProtectedGlobal Qao QbM.
Import Qax1 Qa9 Qat QT QU QQ QN Qha Qab QaT QJ Qax2 Qef Qax5 Q56 QEH.
Import SiteTracker.
Import Qax8 QiN QaQ.
Import QG QbX Qvg QaM Qsu QtX QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
Import QRM.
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
Import QN QT QJ Qem QeN QMv QdJ6 QdJH Qfl.
Import QbY QdJG QdJI QdJO Qhj Qa8 FrameIterationWork QG.
Import QU QQ ProtectedGlobal Qao QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qax1 Qa9 Qat QT QU QQ QN Qha Qab QaT QJ.
Import Qax2 Qef Qax5 Q56 QEH.
Import Qvg SiteTracker.
Import Permutation.
Import Qax8.
Import lemmas.
Import QiN QaQ.
Import QG QbX Qvg QaM.
  Import Qaso QRM.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QJ QQ QbY Qab Qh5 QJc QN QT QaX QvP QG.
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
Import QN QT QU QQ Qdb QaQ QiF Qef QJ Qnj QG Qha QgV Qkb Qab.
Import alignment.
Import QiP.
Import Qvg QzI Qkb QEH Qa9 Qat QaT QaX QJ.
Import Qe0 Qax8 Qb9d Qb9g Qb9h Qb9f Qwm Qax5 QWI QRM QdLF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvg QbX Q56 QzI QdLK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdX2 Qax1 Qax2 Qca Qb9e Qb9h Qb9f Qcg QdPP QiA Qdz1 Qdz2.
Import panSem panProps.
  Local Opaque Ylng trap heap_rate.
Local Opaque inner_limit.
Lemma Ylni {F}(u w:state 64 F)owns bs ts arr o b body ls rt:mapped u ->YKV owns bs ts arr o b(Yj u) ->FLOOKUP(locals u)(strlit "bouter")=Some b ->evaluate(YRh,u)=(None,w) ->QJ.entry_call w(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]body ls rt ->exists hp r,YGP(set_locals ls(dec_clock w))hp r.
Proof.
intros M Inv Lb Ba Es.
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&T&Eb&Cb&_).
assert(Fx2:Yj x0=Yj u)by(rewrite Fx;reflexivity).
pose proof(Yf3g x0 u h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u w h owns bs ts arr old others M Tu Ba)as(top&dst&_&T1&_&_&_&_&_&_&Loc1&_).
destruct(YZM x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&_).
pose proof(YI _ _ _ _ Ba M)as Mw.
destruct(Yf3f w body ls rt(proj1 Mw)Es)as(_&tw&kw&vw&Ltw&_&_&Lt&_).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
destruct T1 as(H1&_&Hi1&_&_&_&_&_&Grp1&_).
exists top,rb;split;[exact Mw|split;[|split;[exact H1|split;[exact Hi1|]]]].
- unfold Ya;rewrite Arb,<-Etw;exact Lt.
- refine(QRV.Yv5 w _ top rb _(proj1(proj1 Grp1 rb(List.in_or_app _ _ _(or_introl Irb)))));reflexivity.
Qed.
Lemma Ylnj {F}(u:state 64 F)owns bs ts arr o b:YKV owns bs ts arr o b(Yj u) ->has_heap u.
Proof.
intros(x0&Fx&h&old&others&Src&bw&ow&T&_).
assert(Fx2:Yj x0=Yj u)by(rewrite Fx;reflexivity).
destruct(Yf3g x0 u h owns bs ts arr old others Fx2 T)as(H&_&Hi&_).
exists 0,h;split;[exact H|split;[apply N.le_0_l|exact Hi]].
Qed.
Local Abbreviation listing:=(listed(YkRo++YkRm)).
Definition Ylnk:N:=Eval vm_compute in Ylng inner_limit.
Definition get_fee:N:=1255862677210.
Definition alloc_fee:N:=Eval vm_compute in match Yda listing YRh with Some n=>n|None=>0 end.
Definition hit_fee:N:=Eval vm_compute in match Yda listing Y3c with Some n=>n|None=>0 end.
Definition Ylnl:prog 64:=match YeGz with Seq _ q=>q|_=>panLang.Skip end.
Lemma Ylnm:(Yda listing Y3c=Some hit_fee/\Yda listing YRh=Some alloc_fee/\Yda listing Ylnl=Some 4) /\ hit_fee<=1+(alloc_fee+(YA YeGm+QM3.YmN)).
Proof. split;[vm_compute;repeat split;reflexivity|vm_compute;discriminate]. Qed.
Definition arm_fee:N:=Eval vm_compute in YA YHK+(get_fee+(YA Y7H+(1+((YA(If YKP Y5r Y3c)+(1+(alloc_fee+(YA YeGm+QM3.YmN))))+(YA Ybms+Ylnk))))).
Definition round_fee:N:=Eval vm_compute in YA YS6+(53+(1+((YA(If YeGy YHK panLang.Skip)+arm_fee)+4))).
Print round_fee.
Section Loop.
Context {F:Type}(initial x:state 64 F).
Hypothesis Mi:mapped initial.
Hypothesis At:reached QG.entry_call initial merge_program x.
Hypothesis Unions:forall u,reached merge_program x(Yh guestFn_htab_union_into)u ->reserved heap_rate trap u(Yh guestFn_htab_union_into)(Ylng inner_limit).
Lemma union_call_reserved u args:mapped u ->reached merge_program x(panLang.Call(Some(None,None))(strlit "htab_union_into")args)u ->reserved heap_rate trap u(panLang.Call(Some(None,None))(strlit "htab_union_into")args)(YA(panLang.Call(Some(None,None))(strlit "htab_union_into")args)+Ylnk).
Proof.
intros M R;apply Ylna;[exact M|];intros b ls rt En.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 M)En)as Eb.
assert(b=Yh guestFn_htab_union_into)as ->by(first[exact Eb|exact(eq_sym Eb)]).
change Ylnk with(Ylng inner_limit);exact(Unions _(reached_child _ _ _ _ _ _ R(called_run _ _ _ u _ _ _ En))).
Qed.
Lemma Ylnn u owns bs ts arr o b:mapped u ->reached merge_program x YHK u ->YKV owns bs ts arr o b(Yj u) ->FLOOKUP(locals u)(strlit "bouter")=Some b ->reserved heap_rate trap u YHK arm_fee.
Proof.
intros M R Inv Lb;pose proof(Ylnj u _ _ _ _ _ _ Inv)as H.
change arm_fee with(YA YHK+(get_fee+(YA Y7H+(1+((YA(If YKP Y5r Y3c)+(1+(alloc_fee+(YA YeGm+QM3.YmN))))+(YA Ybms+Ylnk)))))).
unfold YHK in R|-*;apply YlnZ;[exact M| |].
- intros body ls rt En;apply(Ylne u _ _ body ls rt get_fee M H En);[vm_compute;reflexivity|].
assert(D:exists ps sh,FLOOKUP Yi(strlit "htab_get")=Some(ps,(bodyof(strlit "htab_get"),sh)))by(eexists;eexists;vm_compute;reflexivity).
assert(G:listing(strlit "htab_get")=Some get_fee)by(vm_compute;reflexivity).
destruct D as(ps&sh&D);exact(YFD _ _ _ _ _ D G).
- intros en z v body ls rt En B Sv Een Ed Me He;pose proof(reached_child _ _ _ _ _ _ R Ed)as Re.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 M)En)as Eb.
assert(body=Yh guestFn_htab_get)as ->by(first[exact Eb|exact(eq_sym Eb)]).
pose proof(Ysl(set_locals ls(dec_clock u))z _(proj1 M)B)as Frame.
assert(Fe:Yj en=Yj u)by(rewrite Een;change(Yj z=Yj u);first[exact Frame|exact(eq_sym Frame)|rewrite Frame;reflexivity]).
assert(Le:FLOOKUP(locals en)(strlit "bouter")=Some b)by(rewrite Een;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact Lb]).
change(YA Y7H)with(YA(Dec(strlit "binner")One(panLang.Const(n2w 0))(Seq(If YKP Y5r Y3c)Ybms))).
change Y7H with(Dec(strlit "binner")One(panLang.Const(n2w 0))(Seq(If YKP Y5r Y3c)Ybms))in Re|-*.
apply YlnX;[exact He|];intros c Ec Sc;pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ Ec Sc))as Rc.
set(st:=set_var(strlit "binner")c en)in*.
assert(Fst:YKV owns bs ts arr o b(Yj st))by(change(Yj st)with(Yj en);rewrite Fe;exact Inv).
assert(Lst:FLOOKUP(locals st)(strlit "bouter")=Some b)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact Le]).
apply YlnY.
+pose proof(reached_child _ _ _ _ _ _ Rc(seq_left_run _ _ _))as Ri.
apply(res_if _ _ _ _ _ _(1+(alloc_fee+(YA YeGm+QM3.YmN))));intros w G;destruct(bool_decide(w=n2w 0));cbn[negb].
*apply(YlnT _ _ _ _ hit_fee);[|exact(proj2 Ylnm)].
apply Ylnc;[vm_compute;reflexivity|exact Me|exact He|].
exact(@YdY F _ YFD Y3c hit_fee(proj1(proj1 Ylnm))).
*change Y5r with(Seq YRh YeGm);apply YlnY.
-- apply Ylnc;[vm_compute;reflexivity|exact Me|exact He|].
exact(@YdY F _ YFD YRh alloc_fee(proj1(proj2(proj1 Ylnm)))).
-- intros q Eq Hq;pose proof(YI _ _ _ _ Eq Me)as Mq.
unfold YeGm;apply Ylna;[exact Mq|];intros b1 ls1 rt1 En1.
exact(Ylnd q _ b1 ls1 rt1 Mq Hq En1(Ylni st q owns bs ts arr o b b1 ls1 rt1 Me Fst Lst Eq En1)).
+intros q Eq Hq;exact(union_call_reserved q _(YI _ _ _ _ Eq Me)(reached_child _ _ _ _ _ _ Rc(seq_right_run _ _ _ _ Eq))).
Qed.
Lemma Ylno u owns bs ts arr o b:mapped u ->reached merge_program x storage_body u ->YKV owns bs ts arr o b(Yj u) ->FLOOKUP(locals u)(strlit "bouter")=Some b ->reserved heap_rate trap u storage_body round_fee.
Proof.
intros M R Inv Lb;pose proof(Ylnj u _ _ _ _ _ _ Inv)as H.
rewrite storage_body_iteration in R|-*.
change round_fee with(YA YS6+(53+(1+((YA(If YeGy YHK panLang.Skip)+arm_fee)+4)))).
unfold YS6 in R|-*;apply YlnZ;[exact M| |].
- intros body ls rt En;apply(Ylne u _ _ body ls rt 53 M H En);[vm_compute;reflexivity|].
exact(YdY Ytj Ywd(Yh guestFn_htab_item)53 eq_refl).
- intros en z v body ls rt En B Sv Een Ed Me He;pose proof(reached_child _ _ _ _ _ _ R Ed)as Re.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 M)En)as Eb.
assert(body=Yh guestFn_htab_item)as ->by(first[exact Eb|exact(eq_sym Eb)]).
assert(Same:Yj z=Yj(set_locals ls(dec_clock u)))by exact(YCM(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9e.item_read_only(set_locals ls(dec_clock u))z _(proj1 M)B).
assert(Fe:Yj en=Yj u)by(rewrite Een;change(Yj z=Yj u);rewrite Same;reflexivity).
assert(Le:FLOOKUP(locals en)(strlit "bouter")=Some b)by(rewrite Een;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact Lb]).
unfold YeGz in Re|-*;apply YlnY.
+pose proof(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))as Ri.
apply res_if;intros w G;pose proof(reached_child _ _ _ _ _ _ Ri(branch_run _ _ _ _ _ G))as Rb.
destruct(bool_decide(w=n2w 0));cbn[negb]in Rb|-*.
*apply(YlnT _ _ _ _ 1);[|unfold arm_fee;lia].
apply Ylnc;[vm_compute;reflexivity|exact Me|exact He|exact(@YdY F _ YFD panLang.Skip 1 eq_refl)].
*refine(Ylnn en owns bs ts arr o b Me Rb _ Le);rewrite Fe;exact Inv.
+intros q Eq Hq;apply Ylnc;[vm_compute;reflexivity|exact(YI _ _ _ _ Eq Me)|exact Hq|].
exact(@YdY F _ YFD Ylnl 4(proj2(proj2(proj1 Ylnm)))).
Qed.
End Loop.
End Qdz7.
Module Qdz8.
Import QaZ Qcg QnC QiA Qdz1 QaX QaCs.
Import Qem QeN QMv QdJ6 QdJH Qfl QbY QdJG QdJI QdJO Qhj Qa8.
Import ProtectedGlobal Qao QbM.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT QJ Qaf QY Qef Qax5.
Import SiteTracker.
Import QiN QZ QaQ.
Import Qac.
Import QG QbX QaM Qny Qdo QcL QaN QcQ QtX QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
Import QRM.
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
Import Qaf QZ Qab QaM QaX QaQ Qat QaCs Qac.
Import QN QT QJ Qem QeN QMv QdJ6 QdJH Qfl.
Import QbY QdJG QdJI QdJO Qhj QY Qa8 FrameIterationWork QG.
Import QU QcL QaN QQ ProtectedGlobal Qao QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT QJ Qaf QY.
Import Qef Qax5.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QZ QaQ.
Import Qac.
Import QG QbX QaM.
Import Qny Qdo QcL QaN QcQ.
  Import Qaso QRM Qj2.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoN Qat QZ QJ Qaf QQ Qac QY QbY Qab Qh5 QN QT QaX QvP QG.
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
Import QN QT QU QQ QaN QaQ QiF Qef QJ Qaf Qnj QG Qha QgV QY Qkb Qab.
Import alignment.
Import QiP QZ.
Import QaZ Qkb Qa9 Qat QaT QaX QJ.
Import Qe0 Qb9d Qc68 Qb9g Qb9h Qb9f Qwm QpZ Qax5 QWI QRM QdLF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZ QbX QdLK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdX2 Qb9h Qb9f Qcg QdPP QiA Qdz1 Qdz2.
Import panSem panProps.
Import Qdz7.
Import lemmas.
  Local Opaque Ylng trap heap_rate round_fee inner_limit.
Local Abbreviation listing:=(listed(YkRo++YkRm)).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Example after_shape:Yuo=Dec(strlit "outer")One Yf3A(Dec(strlit "bouter")One Yf3B merge_stage).
Proof. reflexivity. Qed.
Definition Ylnp:N:=Eval vm_compute in YA(Yy3 24)+Ylnk.
Definition front_fee:N:=Eval vm_compute in YA Yuo+(YA(match Yuo with Dec _ _ _ q=>q|_=>panLang.Skip end)+(YA merge_stage+ (YA(match merge_stage with Dec _ _ _ q=>q|_=>panLang.Skip end)+(1+(YA storage_loop+2))))).
Definition row_fee:N:=Eval vm_compute in YA storage_loop+round_fee.
Definition Ylnq:N:=Eval vm_compute in 5*(1+Ylnp)+front_fee.
Print row_fee.
Print Ylnq.
Section Stage.
Context {F:Type}(initial x:state 64 F)(owns:word 64 ->N ->Prop)(bs ts arr:word 64)(others:list table_instance)(Src:word 64 ->Prop)(bw ow m:word 64).
Hypothesis Mi:mapped initial.
Hypothesis At:reached QG.entry_call initial merge_program x.
Hypothesis Unions:forall u,reached merge_program x(Yh guestFn_htab_union_into)u ->reserved heap_rate trap u(Yh guestFn_htab_union_into)(Ylng inner_limit).
Hypothesis Rows:outer_entries x(w2n m).
Local Abbreviation known z:=(seeded owns bs ts arr others Src bw ow z/\Yl z ow 24=panSem.Word m).
Lemma Ylnr(y:state 64 F):seeded owns bs ts arr others Src bw ow y ->has_heap y.
Proof.
intros(h&old& (H&_&Hi&_) &_);exists 0,h;split;[exact H|split;[apply N.le_0_l|exact Hi]].
Qed.
Lemma Ylns y:reached merge_program x Yuo y ->known y ->reserved heap_rate trap y Yuo(front_fee+row_fee*w2n m).
Proof.
intros Ry(Sy&Cy).
pose proof(YN _ _(proj1 Mi)_ _ At)as Cx.
pose proof(path_mapped _ _ _ _ Mi(reached_trans _ _ _ _ _ _ At Ry))as My.
pose proof(Ylnr y Sy)as Hy.
assert(Fees:front_fee+row_fee*w2n m=YA Yuo+(YA(Dec(strlit "bouter")One Yf3B merge_stage)+(YA merge_stage+ (YA(Dec(strlit "i")One(Const(n2w 0))(Seq storage_loop finish))+(1+((YA storage_loop+(YA storage_loop+round_fee)*w2n m)+2)))))).
{ assert(A:front_fee=YA Yuo+(YA(Dec(strlit "bouter")One Yf3B merge_stage)+(YA merge_stage+ (YA(Dec(strlit "i")One(Const(n2w 0))(Seq storage_loop finish))+(1+(YA storage_loop+2))))))by(vm_compute;reflexivity).
assert(B:row_fee=YA storage_loop+round_fee)by(vm_compute;reflexivity).
rewrite A,B;lia. }
rewrite Fees;clear Fees;rewrite after_shape in Ry|-*.
apply YlnX;[exact Hy|];intros o Eo So;pose proof(reached_child _ _ _ _ _ _ Ry(dec_run _ _ _ _ _ _ Eo So))as R1.
apply YlnX;[exact Hy|];intros b Eb Sb;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Eb Sb))as R2.
destruct(Yks5 y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(Io&Ib&Inv0).
set(e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y))in*.
rewrite merge_stage_shape in R2|-*;change(While guard merge_round)with storage_loop in R2|-*.
apply YlnX;[exact Hy|];intros v Ev Sv;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Ev Sv))as R3.
destruct(Rows e v R2 Ev)as(c& -> &Le).
apply YlnX;[exact Hy|];intros z Ez Sz;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Ez Sz))as R4.
cbn[eval]in Ez;injection Ez as<-.
set(e2:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)e))in*.
pose proof(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))as R5.
assert(M2:mapped e2)by exact My.
assert(C2:code e2=Yi)by exact(proj1 My).
assert(Lo2:FLOOKUP(locals e2)(strlit "outer")=Some o)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb2:FLOOKUP(locals e2)(strlit "bouter")=Some b)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
apply YlnY.
2:{ intros q Eq Hq;apply Ylnc;[vm_compute;reflexivity|exact(YI _ _ _ _ Eq M2)|exact Hq|exact(@YdY F _ YFD finish 2 eq_refl)]. }
refine(YlnT _ _ _ _(YA storage_loop+(YA storage_loop+round_fee)*YD3 c)_ _ _).
2:{ apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye63 c)Le). }
assert(Stride:nested_stride(strlit "i")storage_body=Some 1)by(vm_compute;reflexivity).
assert(Keeps:framed(strlit "cap")storage_body=true)by(vm_compute;reflexivity).
assert(Falls:falls_through storage_body=true)by(vm_compute;reflexivity).
change(reserved heap_rate trap e2(While guard storage_body)(YA(While guard storage_body)+(YA(While guard storage_body)+round_fee)*YD3 c)).
set(Inv:=fun(st:state 64 F)fuel=>reached storage_loop e2 storage_loop st/\YKV owns bs ts arr o b(Yj st) /\Ya st(strlit "cap")c/\ exists i,Ya st(strlit "i")i/\fuel=YeS c-YeS i).
refine(Ylnb heap_rate trap guard storage_body Inv round_fee _(YD3 c)e2 _ M2 Hy).
- intros st fuel flag(Rs&Is&Nval&i&Ival& ->)Ms Hs G NZ Live.
pose proof(reached_child _ _ _ _ _ _ Rs(while_body_run guard storage_body st flag G NZ Live))as Rb.
pose proof(Yf3E e2(dec_clock st)_ C2 Rb(or_introl eq_refl))as Lo3;rewrite Lo2 in Lo3.
pose proof(Yf3E e2(dec_clock st)_ C2 Rb(or_intror eq_refl))as Lb3;rewrite Lb2 in Lb3.
pose proof(reached_trans _ _ _ _ _ _ R5 Rb)as Rx.
split;[exact(Ylno x Unions(dec_clock st)owns bs ts arr o b Ms Rx Is Lb3)|intros res u B Good].
assert(Next:(res=None \/res=Some panSem.Continue) ->reached storage_loop e2 storage_loop u/\YKV owns bs ts arr o b(Yj u)).
{ intros Nr;split;[exact(reached_child _ _ _ _ _ _ Rs(while_next_run guard storage_body st flag res u G NZ Live B Nr))|].
refine(proj1(YhVA merge_program x owns bs ts arr o b Cx(fun u v r' flag key src Ru=>Yf3a initial owns bs ts arr _ _ Mi(Qb9h.miss_arm initial owns bs ts arr _ _ Mi)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru)) (dec_clock st)u res Rx Lo3 Lb3 B _ Is));destruct Nr as[-> | ->];exact Logic.I. }
change(eval st(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs c));[|injection G as<-;contradiction].
assert(Lt:YeS i<YeS c)by(pose proof(signed_index_Z i);pose proof(signed_index_Z c);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiM storage_body Falls _ _ _ B)|].
pose proof(YhI(strlit "i")storage_body 1 Stride(dec_clock st)i Ival)as Nx;rewrite B in Nx.
pose proof(YO9 i 1(YeS c)Lt ltac:(rewrite N.add_0_r;unfold YeS;apply N.mod_lt;discriminate))as Step.
destruct(Next(or_introl eq_refl))as(Rn&In).
exists(YeS c-YeS(i+n2w 1)%w);split;[lia|].
split;[exact Rn|split;[exact In|split;[unfold Ya;rewrite(Ybg(strlit "cap")storage_body Keeps _ _ _ B Logic.I);exact Nval|]]].
exists(i+n2w 1)%w;auto.
- split;[apply reached_root|split;[exact Inv0|split;[|exists(n2w 0);split;[|reflexivity]]]];unfold Ya,e2;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ylnt offs:(forall off,List.In off offs ->List.In off YT1) ->forall y,reached merge_program x(fold_right(fun off tail=>Seq(Yy3 off)tail)Yuo offs)y ->known y ->reserved heap_rate trap y(fold_right(fun off tail=>Seq(Yy3 off)tail)Yuo offs)(N.of_nat(List.length offs)*(1+Ylnp)+(front_fee+row_fee*w2n m)).
Proof.
induction offs as[|off offs IH];intros Sub y Ry Ky.
- refine(YlnT _ _ _ _ _ _(Ylns y Ry Ky)_);cbn[List.length];lia.
- cbn[fold_right]in Ry|-*.
pose proof(path_mapped _ _ _ _ Mi(reached_trans _ _ _ _ _ _ At Ry))as My.
pose proof(reached_child _ _ _ _ _ _ Ry(seq_left_run _ _ _))as Rd.
refine(YlnT _ _ _ _(1+(Ylnp+(N.of_nat(List.length offs)*(1+Ylnp)+(front_fee+row_fee*w2n m))))_(YlnY _ _ _ _ _ _ _ _ _)_).
+change Ylnp with(YA(Yy3 off)+Ylnk);unfold Yy3 in Rd|-*.
exact(union_call_reserved x Unions y _ My Rd).
+intros z Ez Hz;apply IH;[intros q Iq;apply Sub;right;exact Iq|exact(reached_child _ _ _ _ _ _ Ry(seq_right_run _ _ _ _ Ez))|].
exact(Yl9o initial owns bs ts arr others Src bw ow m Mi off y z(Sub off(or_introl eq_refl))(reached_trans _ _ _ _ _ _ At Rd)Ky Ez).
+cbn[List.length];rewrite Nat2N.inj_succ,N.mul_succ_l;lia.
Qed.
Theorem Ylnu:known x ->reserved heap_rate trap x merge_program(Ylnq+row_fee*w2n m).
Proof.
intros K;pose proof(Ylnt YT1(fun _ I=>I)x)as P.
change merge_program with(Yh guestFn_merge_tx_into_block)in P|-*.
rewrite installed_union_order in P|-*;refine(YlnT _ _ _ _ _ _(P _ K)_).
- rewrite<-installed_union_order;apply reached_root.
- assert(A:Ylnq=N.of_nat(List.length YT1)*(1+Ylnp)+front_fee)by(vm_compute;reflexivity).
rewrite A;lia.
Qed.
End Stage.
End Qdz8.
Module Qdz9.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qak Qem QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qay Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab Qad QvP Qh5 QyK QZ QaM QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdLF QdPP QdPU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y5O.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdX1 QdX0 QdTj QdTk QdPV Qcz QZ QeN.
Import finite_map.
Import mlstring.
Definition outer_receipt(sys s:S)tx:Prop:=exists z tab,reached Yae sys Ybf z/\ FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\ Yl z tx 32=panSem.Word tab/\Yl s tx 32=panSem.Word tab/\ Yl s tab 24=Yl z tab 24.
Import QdX2 QdX3.
Import words.
Import Qcz Qcg QnC QiA Qdz1 QaX QaCs.
Import Qak Qem QeN Qcl Qcn QrC Qso Qwq QsZ Quc QPV Qej QdJH QcR Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal Qay QbM.
Import Qa9 Qat QT QN Qha Qab QaT QJ QY Qef.
Import SiteTracker.
Import QiN QZ QaQ.
Import QG QbX QaM QbT Qsu QtX QBh QE1 Q4b Qbp QhK QfI Qad.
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
Import QZ Qab QaM QaX QaQ Qad Qat QaCs.
Import QN QT QJ Qak Qem QeN Qcl Qcn QrC Qso Qwq QsZ Quc QPV Qej QdJH QcR Qfl.
Import QbY QdJG QdJI Qhj QY FrameIterationWork QG.
Import ProtectedGlobal Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat Qad QT QN Qha Qab QaT QJ QY Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QZ QaQ.
Import QG QbX QaM.
Import QbT Qaso.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QZ QJ QY Qak QbY Qab Qad Qh5 QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qad QaT Qat QJ Qef.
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
Import QN QT QaQ Qad QiF Qef QJ Qnj QG Qha QgV QY Qkb Qab.
Import alignment.
Import QiP.
Import Qkb Qa9 Qat QaT QaX QJ Qe0 QdLF QZ QbX QdX0 QdX2 Qcz Qcg QdPP QiA Qdz1 Qdz2.
Import panSem panProps.
Import Qdz1 Qdz2 Qdz8.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y5O reserved Ylng.
  Definition merge_base:N:=Eval vm_compute in Ylnq+(heap_rate*(1+w2n Yy)+trap).
Definition merge_byte:N:=Eval vm_compute in row_fee/128+1.
Print merge_base.
Print merge_byte.
Lemma merge_affine m d h:128*m<=d ->h<=1+w2n Yy ->Ylnq+row_fee*m+(heap_rate*h+trap)<=merge_base+merge_byte*d.
Proof.
intros D H.
assert(Unit:row_fee<=merge_byte*128)by(vm_compute;discriminate).
assert(Base:merge_base=Ylnq+(heap_rate*(1+w2n Yy)+trap))by(vm_compute;reflexivity).
pose proof(N.mul_le_mono_r _ _ m Unit)as A;pose proof(N.mul_le_mono_l _ _ merge_byte D)as B;pose proof(N.mul_le_mono_l _ _ heap_rate H)as X.
rewrite N.mul_assoc in B;rewrite Base;lia.
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_merge_delta:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys merge_program s ->forall d,(forall z,reached Yae(Ycw 1 sys)Ybf z ->room sys<=room z+d) ->QbT.Ybq s merge_program(merge_base+merge_byte*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(Yl9r Ycn Yei) (Yi9 1 _(Qdz0.Yb5t Ycn Yei))))).
intros input ctxt s0 k(Facts&Link&Delta)sys s Root At d Bound.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Link sys s Root At)as(bs&tx&arr&extra&H&Old& (hp&old&others&Src&bw&ow&T&Seed&_) &z&tab&Rz&Tz&Oz&Os&Same).
destruct(Delta(Ycw 1 sys)z(Yg3 1 _ _ _ _ Root)Rz)as(tx0&tab0&m&G& (_&O) & (_&Count) &_&Budget&_).
rewrite Tz in G;injection G as<-;rewrite Oz in O;injection O as<-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as<-.
change(room z+160+128*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Qdz6.merge_union_credits _ s hp _ bs tx arr old others Src bw tab M Site T Seed)as U.
pose proof(Yl9p _ s hp _ bs tx arr old others Src bw tab m M Site T Seed(eq_trans Same Count))as Outer.
pose proof(Ylnu _ s _ bs tx arr others Src bw tab m M Site U Outer(conj(ex_intro _ hp(ex_intro _ old(conj T Seed)))(eq_trans Same Count)))as Paid.
intros r t j E Good W;refine(N.le_trans _ _ _(YlnW _ _ _ _ _ Paid r t j E Good W)_).
apply merge_affine;[lia|].
pose proof T as(H0&_&Hi&_).
assert(Hs:Qcg.has_heap s)by(exists 0,hp;split;[exact H0|split;[apply N.le_0_l|exact Hi]]).
destruct Hs as(low&Fl);pose proof(Qcg.YkUq low s Fl);lia.
Qed.
End Facts.
End Qdz9.
Module QdzA.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Submission.
Import QbY QwD QpE Qsy.
Import lemmas.
Import asm.
Import Qbe Qa7 Qum QF2.
Import QI1.
Import panSem panProps.
Import extra.
Import Qsx QoT Qhj Qg2.
Import Classical.
Import QAf.
Import words.
Import QbT QeQ QaN Qm0 QGO QFy QGt QaS.
Import QpU QhD Qgp Qcs QzL Qaa Qap QaX Qbp Qbu QHs Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq Qkz QeG Qa3 QaQ QAa QoL QdH QFO QAv QAZ QfW Qac QyS Qee.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QcJ QkV QaH Qzk Qar Qa2 Qdx.
Import Qsp QGP QeW QKA QKB.
Import Base.
Import QU.
Import Lia List.
Import QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import Qdi7 Qdi6 QT3 QUT QWv QWP.
Import QiA.
Import Qdhs QlM QnC QM3.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qfl QQ Qcz Qcg Qvu Qhf Qfo QeC FrameIterationWork Qab QdiK.
Import QyD QdiJ Qdim QlQ.
Import QdiL QdiM.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QiA QlQ QyD QwW QJ QeC Qfo.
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
Import Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem Qar.
Import Qfl QaP QbT QbM QY.
Import Qcz QJ QY.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qaa Qap QN QQ Qay Qa7 Qum QbM Qab.
Import QU Qsp.
Import Qcz Qds Qfo Qcg QF2 Qdhs QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT QbT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QbT QaS QJ QY QeQ Qar QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QbT QaP QeQ QU Qay QbM QT QN QaN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ QY QaS.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qaa Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QU QeG Qa3 QaQ QAa QoL QQ QdH QFO QAv QAZ QfW Qac QyS Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qar Qa2 Qdx Qcz Qcg.
Import Qsp QGP QeW QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdi6.
Import Qdi7.
Import Qdi6 QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import Qdhs QdiJ QlM QnC QM3.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qfl QQ Qcz Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import QyD QdiJ Qdim QlQ QdiM.
Import QdiL QdiM.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdiy QdbF QdiC Qdj6.
Import Qdj8 QdbF.
Import panSem.
Import QdjD.
  Import QdjE QdjG.
Import Qem Qfl Qay Qar Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb Qaa QzZ QaH Qap QfF QT QU Qqh Qa9 QaQ Qab QvP Qh5 QaM QQ QbF Qac QJ QN QUY Qhv Qsj QA2 QlT Qyj QC6 QY QFF QfA Qyp QeN QaT Qat Q3l QBf Q7s QdPw.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT QbT QQ QN QbM Qay.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QbT QaS QJ QY QeQ Qar QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg Qac Qcz.
Import IRPreSettled.
Import words alignment.
Import QU QQ.
Import QaN Qaa Qay QT.
Import option.
Import QN QT.
Import QQ Qay FrameIterationWork QY QJ.
Import QaM QU Qds QeC Qhc Qfo QmY Q7h Qfl Qcz Qcg Qvu QbM QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdVb Qdgb Qdgd Qdge Q83 IRPreSettled.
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
Import QT QN QJ QbY Qay Qac QQ Qar Qdc Qaa QY.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import Qac QbY Qh5 Qas QET QaM QT QN QJ QQ QU Qow QOD QaQ Qha Qef QhA Qkb Qaa QY QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT QU Qqh QQ QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QaM QQ QbF Qac QJ QN QUY Qsj QA2 QlT Qyj QC6 QY QFF QfA Qyp QeN QaT Qat Q3l QBf Q7s QcJ Qhv QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QQ QJ QY Qem QeN Qfl QdJE.
Import panSem.
Import panProps.
Import QU QT QbT QQ QN QbM Qay.
Import list.
Import Qsx QoT Qhj Qem QbT QaS QJ QY QeQ Qar QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg Qac QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdQ9 QdJE QdJC QdJB QdJ8 QdJD QdQA QdTl.
Import IRPreSettled.
Import QdTm Q83 Qdgn.
Open Scope N_scope.
Import QdwK Qdve Qhe QaXA QaWd QdjE QdjG QaWe.
Open Scope N_scope.
  Definition Ylnv {F}(s:state 64 F)(ws tab:word 64)lo hi:Prop:=forall t:state 64 F,YaJ(N.max(w2n ws+40)(w2n tab))(globals t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a:word 64,w2n ws+24<=w2n a ->w2n a+8<=N.max(w2n ws+40)(w2n tab) ->memory t a=memory s a) ->Y6d t ws lo hi.
  Definition held {F}(s:state 64 F)(ws bs:word 64):Prop:=exists tab lo hi,memory s(ws+n2w 32)%w=panSem.Word tab/\N.max(w2n ws+40)(w2n tab)<=w2n bs/\ Ylnv s ws tab lo hi/\hi<=w2n ws.
Lemma held_step {F}(s t:state 64 F)ws bs:held s ws bs ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall tab,memory s(ws+n2w 32)%w=panSem.Word tab ->N.max(w2n ws+40)(w2n tab)<=w2n bs ->forall a:word 64,w2n ws+24<=w2n a ->w2n a+8<=N.max(w2n ws+40)(w2n tab) ->memory t a=memory s a) ->held t ws bs.
Proof.
intros(tab&lo&hi&C&Up&R&Hi)G K0;pose proof(K0 tab C Up)as K;pose proof(w2n_lt bs)as Tb;exists tab,lo,hi.
split;[rewrite K;[exact C| |];rewrite Yq by lia;lia|].
split;[exact Up|split;[|exact Hi]];intros u Al Gu Ku.
refine(R u Al(eq_trans Gu G)_);intros a La Ua;rewrite(Ku a La Ua);exact(K a La Ua).
Qed.
Lemma Ylnw {F}(s t:state 64 F)ws bs:held s ws bs ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a:word 64,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->held t ws bs.
Proof. intros H G K;refine(held_step s t ws bs H G _);intros tab _ Up a La Ua;apply K;lia. Qed.
Lemma held_frame {F}(s t:state 64 F)ws bs:held s ws bs ->Yj t=Yj s ->held t ws bs.
Proof.
intros H E;refine(Ylnw s t ws bs H _ _);[exact(f_equal(fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws"))E)|intros a _ _;exact(f_equal(fun x:state 64 F=>memory x a)E)].
Qed.
Theorem Ylnx {F}(e:state 64 F)ws bs:Ycm e ws bs ->FLOOKUP(globals e)(strlit "ws")=Some(ValWord ws) ->held e ws bs.
Proof.
intros(lo&hi&_&tab&bound&kinds&live&child&C32&End&Le&Ch&Top&Forest&Sep&Lc&Hi)G.
pose proof(w2n_lt bs)as Tw.
exists tab,lo,hi;split;[exact C32|split;[lia|split;[|exact Hi]]];intros t(hp&Hp&Up&Lim)Gt Kt.
exists bound,kinds,live,child;split;[rewrite Gt;exact G|split;[|split;[exists hp;split;[exact Hp|lia]|split;[|exact(conj Sep Lc)]]]].
- rewrite Kt;[exact Ch| |];rewrite Yq by lia;lia.
- apply(Ycn5 e t bound(w2n ws+40)lo hi kinds live Forest Sep).
intros a Above Below;apply Kt;lia.
Qed.
  Local Abbreviation acctb:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation leafb:=(Yh guestFn_decode_account_from_leaf).
Import QbTr QdjF QdjG.
Local Opaque evaluate Yi guestAst source_work fixed got_shape got_args got_test got_rest walk awalk lwalk op_rows op_loops few_paid.
  Definition Ylny {F}(root:prog 64)(s:state 64 F):Prop:=forall u,reached root s leafb u ->YZ u.
Lemma Ylnz {F} root q(s x:state 64 F):Ylny root s ->reached root s q x ->Ylny q x.
Proof. intros A R u U;exact(A u(reached_trans _ _ _ _ _ _ R U)). Qed.
  Definition Ylo0 {F}(w:state 64 F):Prop:=exists top lo hi,YgGl w lo hi/\YaJ top(globals w) /\hi<=top.
Lemma world_leaves {F}(e u:state 64 F):mapped e ->Ylo0 e ->Ylny acctb e ->reached acctb e leafb u ->QdbB.YlHU u.
Proof.
intros Me(top&lo&hi&Ie&Al&Hi)Ar At;destruct QdcW.mark_scopes as(Mk&_&_&_&So).
destruct(QuF.Yh9 QdcW.decode_mark _ QdcW.Y7p QdcW.mark_closed acctb e _ u(proj1 Me)So At Mk)as(f&c3&x3&args3&b3&l3&r3&N3&L3&Here3&En3&In3).
apply QdcW.one_name in N3;subst f.
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ L3))as Mx.
assert(D:exists ps r0,FLOOKUP Yi QdcV.YlKD=Some(ps,(leafb,r0)))by(vm_compute;do 2 eexists;reflexivity).
pose proof(body_is _ _ _ _ _ _ _(proj1 Mx)D En3)as ->.
pose proof(QdcW.YlKI(set_locals l3(dec_clock x3))u(proj1 Mx)In3)as ->.
exact(QdcV.YlKF e e c3 x3 args3 leafb l3 r3 lo hi top Me Ie Al Hi L3 Here3 En3(Ar _ At)).
Qed.
  Definition Ylo1(L:N):N:=400+L+made_bound.
Definition Ylo2 {F}(L:N)(e:state 64 F):Prop:=forall ls w,Ya(set_locals ls(dec_clock e))(strlit "addr")w ->QbT.Ybq(set_locals ls(dec_clock e))(Yh guestFn_ws_account_leaf)L.
Lemma Ylo3 {F} L C(e:state 64 F):Y8x+301<=C*120 ->Y7z acctb e ->mapped e ->has_heap e ->Ylo2 L e ->YlSm acctb e ->pays C no_account e acctb(Ylo1 L)301.
Proof.
intro Big;assert(Fits:Y8x+301<=C*120/\101+(0+200)<=301)by(split;[exact Big|vm_compute;discriminate]).
intros Ww M H Lf Rd;pose proof Ww as Given.
pose proof heads as(P1&_);pose proof smalls as(Q1&_).
assert(R0:reached acctb e(DecCall(strlit "leaf")got_shape(strlit "ws_account_leaf")got_args(Seq got_none got_made))e)by(rewrite<-acct_shape;apply reached_root).
set(ab:=acctb)in R0,Ww,Given,Rd;rewrite acct_shape in P1;rewrite acct_shape.
refine(pays_more C no_account e _ _ _ _ _(pays_bind C no_account e _ _ _ _ _ L(1+(100+made_bound))301 M _ _)_(N.le_refl _));[| |unfold Ylo1;lia].
- intros b ls rt En;destruct(entry_word e _ _ _ _ b ls rt(proj1 M)leaf_known En)as(-> &w&Wd).
exact(YoA C(set_locals ls(dec_clock e)) (Yh guestFn_ws_account_leaf)L leaf_floor M H(Lf ls w Wd)).
- intros en Step Me He;pose proof(reached_child _ _ _ _ _ _ R0 Step)as Re.
refine(pays_seq C no_account en _ _ _ _ _(small_alive C ab e en got_none Q1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ en))Me He)_ _).
+intros v t Ev;destruct(guard_returns en _ _ v t Ev)as(V&_);injection V as<-;reflexivity.
+intros u Eu Hu;exact(quick_made_pays C 0 301 Fits ab e u Rd Given(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu)) (YI _ _ _ _ Eu Me)Hu).
Qed.
Lemma Ylo4 {F}(e:state 64 F)ws bs child nib kinds live:mapped e ->QJe.slab_forest e ws bs child nib kinds live ->YaJ(w2n bs)(globals e) ->Ylo2 Q9R.leaf_price e.
Proof.
intros M Fo(hp&Hp&Up&Lim)ls w Wd.
refine(Q9R.leaf_forest_work(set_locals ls(dec_clock e))ws bs child nib kinds live hp w M _ Wd Hp Up Lim).
exact(QJe.slab_move e(set_locals ls(dec_clock e))ws bs child nib kinds live Fo(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)).
Qed.
Lemma Ylo5 {F}(e:state 64 F)ws bs child nib kinds live:mapped e ->QdbE.slab_forest e ws bs child nib kinds live ->YaJ(w2n bs)(globals e) ->Ylo2 QdbF.leaf_price e.
Proof.
intros M Fo(hp&Hp&Up&Lim)ls w Wd.
refine(QdbF.leaf_forest_work(set_locals ls(dec_clock e))ws bs child nib kinds live hp w M _ Wd Hp Up Lim).
exact(QdbE.slab_move e(set_locals ls(dec_clock e))ws bs child nib kinds live Fo(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)).
Qed.
Lemma Ylo6 {F}(w:state 64 F)ws bs child nib kinds live:mapped w ->QJe.slab_forest w ws bs child nib kinds live ->held w ws bs ->YaJ(w2n bs)(globals w) ->Ylo0 w.
Proof.
intros M Fo(tab&lo&hi&_&Tb&R&Hi)(hp&Hp&Up&Lim).
assert(Al:YaJ(N.max(w2n ws+40)(w2n tab))(globals w))by(exists hp;split;[exact Hp|lia]).
pose proof Fo as(Ws&Nib&Sc&_&_&_&_&_&Room&_&Fr&Nl).
exists(N.max(w2n ws+40)(w2n tab)),lo,hi;split;[|split;[exact Al|lia]].
exact(QbTt.YgGt w hp ws nib lo hi M Hp Lim Sc(R w Al eq_refl(fun _ _ _=>eq_refl))Fr Nib Nl).
Qed.
Lemma Ylo7 {F}(w:state 64 F)ws bs child nib kinds live:mapped w ->QdbE.slab_forest w ws bs child nib kinds live ->held w ws bs ->YaJ(w2n bs)(globals w) ->Ylo0 w.
Proof.
intros M Fo(tab&lo&hi&_&Tb&R&Hi)(hp&Hp&Up&Lim).
assert(Al:YaJ(N.max(w2n ws+40)(w2n tab))(globals w))by(exists hp;split;[exact Hp|lia]).
pose proof Fo as(Ws&Nib&Sc&_&_&_&_&_&Room&_&Fr&Nl).
exists(N.max(w2n ws+40)(w2n tab)),lo,hi;split;[|split;[exact Al|lia]].
exact(QbTt.YgGt w hp ws nib lo hi M Hp Lim Sc(R w Al eq_refl(fun _ _ _=>eq_refl))Fr Nib Nl).
Qed.
Definition Ylo8 {F}(L:N)(w:state 64 F):Prop:=Ylo2 L w/\Ylo0 w.
Lemma Ylo9:Qcg.floor_ok acctb=true. Proof. vm_compute;reflexivity. Qed.
Definition YloA(L:N):YbJ:=(strlit "ws_get_account_optional",([top],Ylo1 L)).
Theorem YloB {F}(root:prog 64)(start:state 64 F)L C:QdjH.Yz0<=C ->QdjG.Y7z root start -> (forall w,reached root start acctb w ->mapped w ->Ylo8 L w) ->Ylny root start ->QlQ.Ybs C root start(YloA L).
Proof.
intros Le Ex World Ar ps body sh Dl s vs Rs Ms Hs _ _ _.
assert(D:exists p0 r0,FLOOKUP Yi(strlit "ws_get_account_optional")=Some(p0,(acctb,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(p0&r0&D);change(fst(YloA L))with(strlit "ws_get_account_optional")in Dl;rewrite D in Dl;injection Dl as _<- _.
pose proof(World s Rs Ms)as Wr.
assert(Low:QiA.Ycl QdjH.Yz0 s acctb(Ylo1 L)).
{ eapply QdjF.pays_done;refine(Ylo3 L QdjH.Yz0 s ltac:(vm_compute;discriminate)(QdjG.YlSq root start acctb s Ex Rs)Ms Hs(proj1 Wr)_).
intros u Ru _;exact(world_leaves s u Ms(proj2 Wr)(Ylnz root acctb start s Ar Rs)Ru). }
intros r t k E Nt W A;destruct(Low r t k E Nt W A)as(P&Ht);split;[|exact Ht].
assert(Rr:resumes r=true)by(destruct r as[[]|];try discriminate A;try reflexivity;contradiction).
destruct(Qcg.YdS acctb s t r Ylo9 Ms Hs E Rr)as(Down&_).
pose proof(N.mul_le_mono_r _ _(C-QdjH.Yz0)Down)as Extra.
change(snd(snd(YloA L)))with(Ylo1 L).
revert P Extra Le;generalize(Ylo1 L)(room s)(room t);intros q a b P Extra Le.
replace C with(QdjH.Yz0+(C-QdjH.Yz0))by lia;rewrite !N.mul_add_distr_r.
rewrite(N.mul_comm b),(N.mul_comm a)in Extra;lia.
Qed.
End QdzA.
Module QdzB.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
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
Import Qap.
Import SiteTracker.
Import Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab Qng Qaw QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX Qb6 Qcl Qcn QcR Qcy.
Open Scope N_scope.
Import IRBackCapBuilderShift QhE.
Import Qff QhT QdzA Qcg.
Open Scope N_scope.
  Definition YoS {F} C root(start:state 64 F)(rate:mlstring ->option N):Prop:=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ybt C root start body n/\Ylny root start.
Lemma hot_inside {F} C root(start:state 64 F)q z p n:reached root start q z ->Ybt C root start p n/\Ylny root start ->Ybt C q z p n/\Ylny q z.
Proof. intros At(P&Ar);split;[exact(YlS C root start q z p n At P)|exact(Ylnz root q start z Ar At)]. Qed.
Lemma YloC {F} C root(start:state 64 F)rate n:rate(strlit "_decode_witness_node")=Some n ->YoS C root start rate ->Ylny root start.
Proof.
intros Q H;assert(D:exists ps b rt,FLOOKUP Yi(strlit "_decode_witness_node")=Some(ps,(b,rt)))by(vm_compute;do 3 eexists;reflexivity).
destruct D as(ps&b&rt&D);exact(proj2(H _ _ _ _ _ D Q)).
Qed.
Lemma YloD {F} C root(start:state 64 F)rate:YcM C root start rate ->Ylny root start ->YoS C root start rate.
Proof. intros H A f ps b rt n D Q;exact(conj(H f ps b rt n D Q)A). Qed.
Theorem YloE:covered_starts(fun _ _ s0 k=>Ylny QG.entry_call(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts)u At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U0&P0).
exact(QdcW.decoder_arenas(set_clock k s0)u M B U0 P0 At).
Qed.
Theorem YloF C rate:covered_starts(fun _ _ s0 k=>YcM C QG.entry_call(set_clock k s0)rate) ->covered_starts(fun _ _ s0 k=>YoS C QG.entry_call(set_clock k s0)rate).
Proof.
intro H;refine(Ya8 _ _ _(Yab _ _ H YloE)).
intros input ctxt s0 k(P&Ar);exact(YloD _ _ _ _ P Ar).
Qed.
End QdzB.
Module QdzC.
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
Import Qgr Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU QdMJ Qhc Q7h QdMN.
  Import QdaG QdaI QdaJ QmP QmY QdJd QaM Qa68 Qbl Qa6X.
Definition fee_rate:N:=485000000000.
Definition pair_plan:=QdaJ.take_cost trial_text(YyL,Yzt) (Row 400 "bls_pairing_exec" [top;(0,920);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdaJ.cost_good F trial_text(trial_text_ok F)).
split;[exact YGu|exact YG6].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,920))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YyL Yzt 400(before_mark charge_cut blue_pair) [].
Import QdbL.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@Qbn.Yb1 F YA(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YyL Yzt 400(before_mark charge_cut blue_pair) []2329 s YGu YG6 front_ok M(knows_none F s)r t k).
Qed.
Import Qhf QdPt.
Definition pair_debit:prog 64:=match charge_tail with Seq head _=>head|_=>panLang.Skip end.
Definition pair_after:prog 64:=match charge_tail with Seq _ q=>q|_=>panLang.Skip end.
Lemma debit_ok:tier fee_rate tail_table no_loops 100[]pair_debit=Some 39.
Proof. vm_compute;reflexivity. Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->YdR fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YGu|exact YG6]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);exact(YU2 fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
- change(YdR fee_rate s(Seq pair_debit pair_after) (1+(39+86))).
refine(Qhf.at_seq _ _ _ _ _ _ _ _).
+exact(YU2 fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]39 s debit_ok(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End QdzC.
Module QdzD.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3V QQ QaM.
Import extra.
Import Qa3V Qa2X QkO Qa7.
Import lemmas.
Import Qa7 QaA.
Import alignment.
Import Qr7 Qbe Qa5A Qa2i.
Import QaM QJ Qam QN.
Import Qa6l QU QT QQ Qaj.
Import Classical.
Import Qac.
Import Base Classical.
Import QbM QT QN QQ QJ QSS QaM Qa2i Qa5n Qa5A QU Qa5m Qpo.
Import Qc9 Qap QmZ QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ QaA QaM QfQ Qa1 QJ Qpo Qc9 Qac Qa6o.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdzC QdaI QdbQ QdaH QeC Qds QdbP.
Import ListNotations.
Definition bls_amount:exp 64:=Op asm.Add[Panop Mul[Const(n2w 32600);Var Local(strlit "k")];Const(n2w 37700)].
Lemma successful_bls {F}(s t:state 64 F)ev gas n:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 64=panSem.Word gas ->w2n gas<=30002500 ->Ya s(strlit "k")(n2w n) ->n<=11184810 ->evaluate(pair_debit,s)=(None,t) ->n<=919.
Proof.
intros C V G Cap K Lim Run.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[bls_amount],s)=(None,t))in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
assert(A:eval s bls_amount=Some(ValWord(n2w(32600*n+37700)))).
{ cbn[bls_amount eval extra.OPT_MMAP];unfold Ya in K;rewrite K.
change(Some(ValWord(((n2w 32600:word 64)*n2w n)+(n2w 37700+n2w 0))%w)=Some(ValWord(n2w(32600*n+37700)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,Y73 in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>pose proof(YMf entry(YfP(strlit "ev")64)_ v(YdQ entry _ ev 64 V)Loaded)as DM;pose proof(Yfl entry ev 64 gas V DM G)as Gas;destruct(YWQ entry mid ev gas(n2w(32600*n+37700))ret V eq_refl Gas Call0)as(after&_&Paid)end.
rewrite w2n_n2w,N.mod_small in Paid;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->globals caller=globals s/\ (forall t,evaluate(pair_debit,caller)=(None,t)->knows caller at_k).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Y7o _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YMf s(YfP(strlit "ev")112)_ v(YdQ s _ ev _ Ev)Read).
pose proof(Yfl s ev 112 msg Ev DM Msg)as M.
pose proof(YOt _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Y7o _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YMf st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybj st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybj st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(YOt _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlJ7 _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb5a _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdbQ.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlJ7 _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(YOt _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yx in Keep;injection Keep as Mem Gl;exact Gl.
- intros t Paid.
assert(C:code caller=Yi).
{ exact(proj1(path_mapped blue_pair s charge_tail caller Map(YJm _ _ _ _ _ Path blue_pair s(reached_root _ _)))). }
rewrite(Here _ Hit)in C.
unfold Yx in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yl in Gas;rewrite<-Mem in Gas.
assert(Lim:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
pose proof(successful_bls _ t ev gas(w2n n/384)C Ev Gas Cap eq_refl Lim Paid)as Small.
intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(Yc8 x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdzD.
Module QdzE.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys Qcz QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU Qhc Q7h Qa6o.
  Import QdaG QdaI QmY QSS QaM Qbl Qa6X QdzD QdzC QdaH QbM Qay.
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
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->YdR fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3x _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(Yyv fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(Yaz YA charge_tail u)as(j&J).
destruct(YaoY _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YJm _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qcz.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdzE.
Module QdzF.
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
Import Qgr Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU QdMJ Qhc Q7h QdMN.
  Import QdaG QdaJ QmP QmY QdJd QaM Qa68 Qbl Qa6X QddC QddD Qdd8 QddB QdbL.
Definition exec_name(g:bool):=if g then "bls_g1_msm_exec" else "bls_g2_msm_exec".
Definition msm_plan g:=QdaJ.take_cost trial_text(YyL,Yzt) (Row 400(exec_name g) [top;(0,limit g);top]).
Lemma msm_good g F:good F(msm_plan g).
Proof.
unfold msm_plan;apply(QdaJ.cost_good F trial_text(trial_text_ok F)).
split;[exact YGu|exact YG6].
Qed.
Definition charge_tail g:=Seq YlKe(YlKj g).
Lemma cut_ok g:normal_tail YlKg(strlit "") (msm g)=Some(charge_tail g).
Proof. destruct g;reflexivity. Qed.
Definition tail_table g:=least curves(known(fst(msm_plan g))(snd(msm_plan g))).
Definition fee_rate:N:=485000000000.
Definition paid_tail g:=tier fee_rate(tail_table g)no_loops 100(at_count g) (charge_tail g).
Definition paid_front g:=body_price YyL Yzt 400(before_mark YlKg(msm g)) [].
Import Qhf QdPt.
Definition front_fee(g:bool):N:=if g then 4651 else 4653.
Lemma tail_ok g:paid_tail g=Some 123.
Proof. destruct g;vm_cast_no_check(eq_refl(Some 123)). Qed.
Lemma front_ok g:match paid_front g with Some o=>rc o=?front_fee g|None=>false end=true.
Proof. destruct g;vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine g {F}:@Qbn.Yb1 F YA(before_mark YlKg(msm g)) (front_fee g).
Proof.
intros s r t k M;exact(body_from_known YyL Yzt 400(before_mark YlKg(msm g)) [] (front_fee g)s YGu YG6(front_ok g)M(knows_none F s)r t k).
Qed.
Lemma debit_ok g:tier fee_rate(tail_table g)no_loops 100[]YlKe=Some 36.
Proof. destruct g;vm_compute;reflexivity. Qed.
Local Opaque tier at_count.
Lemma priced_tail g {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(YlKe,s)=(None,t)->knows s(at_count g))->YdR fee_rate s(charge_tail g)123.
Proof.
intros M H K;pose proof(msm_good g F)as[Env Rows].
assert(T:holds(charge_tail g)s(tail_table g)).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YGu|exact YG6]. }
destruct(classic(exists u,evaluate(YlKe,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);pose proof(tail_ok g)as Fee;unfold paid_tail in Fee.
exact(YU2 fee_rate(tail_table g)no_loops(charge_tail g)s T(no_loops_hold _ _)100%nat(charge_tail g) (at_count g)123 s Fee(reached_root _ _)M H K).
- change(YdR fee_rate s(Seq YlKe(YlKj g)) (1+(36+86))).
refine(Qhf.at_seq _ _ _ _ _ _ _ _).
+exact(YU2 fee_rate(tail_table g)no_loops(charge_tail g)s T(no_loops_hold _ _)100%nat YlKe[]36 s(debit_ok g) (reached_child _ _ _ _ _ _(reached_root(Seq YlKe(YlKj g))s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End QdzF.
Module QdzG.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys Qcz QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU Qhc Q7h Qa6o.
  Import QdaG QmY QSS QaM Qbl Qa6X QdbS QddF QddC QddD QdzF QdaH QbM Qay.
Lemma msm_paid {F} g(s:state 64 F):mapped s->has_heap s->frame_values s->YdR fee_rate s(msm g)4775.
Proof.
intros M H V r t k E Nt W.
assert(Floor:floor_ok(before_mark YlKg(msm g))=true)by(destruct g;vm_compute;reflexivity).
assert(Cap:front_fee g<=4653)by(destruct g;cbn[front_fee];lia).
destruct(Yb3x _ _ _ _(cut_ok g)s)as[[BE BW]|(u&Path)].
- refine(Yyv fee_rate s _ 4775 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine g s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(Yaz YA(charge_tail g)u)as(j&J).
destruct(YaoY _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine g s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped(msm g)s(charge_tail g)u M(YJm _ _ _ _ _ Path(msm g)s(reached_root _ _)))as Mu.
pose proof(YlKm _ _ _ _ _ Path z PE)as Same.
destruct(YdS _ s z _ Floor M H PE eq_refl)as[Le Hu].
unfold has_heap in Hu;rewrite<-Same in Hu.
destruct(priced_tail g u Mu Hu(fun v=>YlKl g s u v M V Path)r last j Run Nt J)as[Paid G].
pose proof(N.mul_le_mono_l _ _ fee_rate Le)as Bound.
split;[unfold owed,Qcz.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdzG.
Module QdzH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qf0 Qbn Qao Qay Qa8 Qbx Qcg.
Import Q7t QdmC QbM.
Definition slow {F}(s:state 64 F):N:=match FLOOKUP(locals s)YeL with Some(Val(panSem.Word w)) =>if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma slow_max {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)YeL)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd YhK with If _ _ b=>b|_=>panLang.Skip end.
Definition other_price:N:=Eval vm_compute in match Yda(YaI capped_prices)other with Some k=>k|None=>0 end.
Print other_price.
Lemma other_quote:Yda(YaI capped_prices)other=Some other_price.
Proof. vm_compute;reflexivity. Qed.
Lemma other_cost {F}(s t:state 64 F)j w:Ya s YeL w ->w<>n2w 1 ->mapped s ->evaluate(snd YhK,s)=(None,t) ->source_work YA(snd YhK)s=Some j ->j<=17000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd YhK,s)=evaluate(other,s))by(apply Ynk;exact G).
rewrite A in E.
destruct(Yaz YA other s)as[k K].
assert(B:@Yb1 F YA other other_price)by exact(YdY _(capped_prices_sound F)_ _ other_quote).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaO in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End QdzH.
Module QdzI.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 Qk7 QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdmA.
Definition string_item:spec:=fun _ _ kx kr=> (forall k,k<=item_cost ->kx k) /\ (forall v w' k,k<=1000 ->kr v w' k) /\ (forall p n t w' k,k<=item_cost ->kr(panSem.RStruct[ValWord(n2w 1);p;n;t])w' k).
Lemma item_decl:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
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
End QdzI.
Module QdzJ.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdmA QdzI QdTu QdmC.
Definition pair_piece:prog 64:=match Yh guestFn__decode_step with|Dec _ _ _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Dec _ _ _(Seq(If _ q _)_))))))=>q|_=>Skip end.
Definition fee f:=match YaI capped_prices(strlit f)with Some n=>n|None=>0 end.
Definition nib:=Eval vm_compute in fee "compact_to_nibbles".
Definition leaf:=Eval vm_compute in fee "node_new_leaf".
Definition scratch:=Eval vm_compute in fee "scratch_alloc".
Print nib. Print leaf. Print scratch.
Definition charges:specs:=[(strlit "rlp_item",string_item);(strlit "mpt_fail",fails 10); (strlit "compact_to_nibbles",Ye4 nib);(strlit "node_new_leaf",Ye4 leaf);(strlit "scratch_alloc",Ye4 scratch)].
Theorem charges_ok F:@specs_ok F charges.
Proof.
apply specs_cons;[exact(string_ok F)|apply specs_cons;[exact(mpt_fail_ok F)|]].
assert(Dcompact_to_nibbles:exists ps sh,FLOOKUP Yi(strlit "compact_to_nibbles")=Some(ps,(Yh guestFn_compact_to_nibbles,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dcompact_to_nibbles as(pscompact_to_nibbles&shcompact_to_nibbles&Dcompact_to_nibbles).
apply specs_cons;[refine(Yt8 F _ _ _ _ _ Dcompact_to_nibbles(capped_prices_sound F _ _ _ _ _ Dcompact_to_nibbles _));vm_compute;reflexivity|].
assert(Dnode_new_leaf:exists ps sh,FLOOKUP Yi(strlit "node_new_leaf")=Some(ps,(Yh guestFn_node_new_leaf,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dnode_new_leaf as(psnode_new_leaf&shnode_new_leaf&Dnode_new_leaf).
apply specs_cons;[refine(Yt8 F _ _ _ _ _ Dnode_new_leaf(capped_prices_sound F _ _ _ _ _ Dnode_new_leaf _));vm_compute;reflexivity|].
assert(Dscratch_alloc:exists ps sh,FLOOKUP Yi(strlit "scratch_alloc")=Some(ps,(Yh guestFn_scratch_alloc,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dscratch_alloc as(psscratch_alloc&shscratch_alloc&Dscratch_alloc).
apply specs_cons;[refine(Yt8 F _ _ _ _ _ Dscratch_alloc(capped_prices_sound F _ _ _ _ _ Dscratch_alloc _));vm_compute;reflexivity|].
apply specs_nil.
Qed.
Definition pair_fee:=item_cost+nib+leaf+scratch+10000.
Ltac field_case:=match goal with|-context[EL ?i ?xs]=>is_var xs;destruct(EL i xs)as[[?]|?|? ?]end.
Theorem pair_budget F:@Yb1 F YA pair_piece pair_fee.
Proof.
refine(Ypa F charges 40 _[]_(charges_ok F)_).
intros vs w L;destruct vs;[|discriminate].
unfold pair_piece;cbn[Yh guestFn__decode_step body].
open_step;unfold charges;repeat first[progress visit|progress unfold string_item,Ye4,priced|field_case].
all:unfold after,pair_fee in*;try lia.
all:match goal with|-context[EL 0[?x;?y;?z;?b]]=>change(EL 0[x;y;z;b])with x end.
all:cbn beta iota;split;[intros;split;intros;lia|intro Bad;vm_compute in Bad;discriminate].
Qed.
End QdzJ.
Module QdzK.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 Qk7 Qbx QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdmA QdzI QdmC QdzJ QdYG QkT.
  Definition light_fee:=nib+leaf+scratch+10000.
Lemma pair_returns w:goes charges 40 pair_piece[]w 0(fun _=>True) (fun _ _ _=>True) (fun _ _ k=>k<=light_fee) (fun _ _ k=>k<=light_fee).
Proof.
unfold pair_piece;cbn[Yh guestFn__decode_step body].
open_step;unfold charges;repeat first[progress visit|progress unfold string_item,Ye4,priced|field_case].
all:unfold after,light_fee in*;try exact I;try lia.
all:match goal with|-context[EL 0[?x;?y;?z;?b]]=>change(EL 0[x;y;z;b])with x end.
all:cbn beta iota;split;[intros;split;intros;exact I|intro Bad;vm_compute in Bad;discriminate].
Qed.
Lemma pair_light F:@YlAl F pair_piece light_fee.
Proof.
intros s r t k M E G W.
assert(Nt:r<>Some TimeOut)by(intros ->;exact G).
pose proof(goes_sound charges 40(charges_ok F)pair_piece s[]_ 0 _ _ _ _ M(Yhsa s) (YB4 F s) (pair_returns _)r t k E Nt W)as Out.
rewrite N.add_0_l in Out.
destruct r as[[]|];try contradiction;cbn[outcome]in Out;first[destruct Out as(? &_&H);exact H|destruct Out as(? & ? &_&_&H);exact H].
Qed.
Definition tag_pair(p:prog 64):option N:=match p with|DecCall x _ _ _ _=>if bool_decide(x=strlit "pi")then Some light_fee else None|_=>None end.
Definition clean_fee:N:=Eval vm_compute in match region_quote tag_pair loop(YaI QdmC.capped_prices) (Yh guestFn__decode_step)with Some n=>n|None=>0 end.
Print clean_fee.
Theorem clean_step F:@YlAl F(Yh guestFn__decode_step)clean_fee.
Proof.
apply(YlAp tag_pair _(QdmC.capped_prices_sound F)).
- assert(E:marked_regions tag_pair(Yh guestFn__decode_step)=[(pair_piece,light_fee)])by(vm_compute;reflexivity).
rewrite E;intros q n[Eq|[]];injection Eq as<- <-;apply pair_light.
- vm_compute;reflexivity.
Qed.
End QdzK.
Module QdzL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qf0 Qbn Qao Qay Qa8 Qbx Qcg QdXy QdzH.
Import Q7t QdmC QbM.
Import extra.
Import QdzK QdXz.
Lemma completed_binding {F} name sh f args q(s t:state 64 F)k:evaluate(DecCall name sh f args q,s)=(None,t) ->source_work YA(DecCall name sh f args q)s=Some k ->exists vs body ls rt val mid final i j,lookup_code(code s)f vs=Some(body,(ls,rt)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\ source_work YA body(set_locals ls(dec_clock s))=Some i/\ evaluate(q,set_var name val(set_locals(locals s)mid))=(None,final) /\ source_work YA q(set_var name val(set_locals(locals s)mid))=Some j/\ k=YA(DecCall name sh f args q)+i+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
destruct(evaluate(q,_))as[r final]eqn:Q;injection E as ->_.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as(i&I).
lazymatch type of Q with evaluate(_,?st)=_=>destruct(Yaz YA q st)as(j&J)end.
rewrite I,J in W;injection W as<-.
eexists vs,body,ls,rt,_,mid,final,i,j;repeat split;try eassumption;lia.
Qed.
Lemma completed_price {F}(s t:state 64 F)j:Ya s YeL(n2w 1) ->mapped s ->evaluate(snd YhK,s)=(None,t) ->source_work YA(snd YhK)s=Some j ->j<=27150000000000.
Proof.
intros M Map E W.
rewrite(YaHY _ M)in E.
destruct(Yaz YA YRu s)as[k K].
assert(J:j=4+k).
{ change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite(branch_guard _ _ _ _ M)in W.
rewrite YaO in K;change(Yix 4(work_layer YA(source_work YA)YRu s)=Some j)in W.
rewrite K in W;injection W;auto. }
destruct(completed_binding _ _ _ _ _ _ _ _ E K)as(vs&b&ls&sh&v&u&z&i&h&L&R&I&T&H&B).
rewrite(proj1 Map)in L.
destruct(table_body _ _ _ _ _[(strlit "db",One);(strlit "p",One);(strlit "n",One)] (Yh guestFn__decode_step) (Comb[One;One])L ltac:(vm_compute;reflexivity))as[->_].
pose proof(clean_step F(set_locals ls(dec_clock s))_ _ _ Map R ltac:(exact Logic.I)I)as Cost.
assert(End:@Yb1 F YA decode_tail 1000).
{ assert(Q:exists n,Yda(YaI capped_prices)decode_tail=Some n/\ n<=1000)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(n&Q&A);intros a r c k' P Run G X;exact(N.le_trans _ _ _(YdY _(capped_prices_sound F)_ _ Q a r c k' P Run G X)A). }
pose proof(YI _ _ _ _ R(Map:mapped(set_locals ls(dec_clock s))))as U.
pose proof(End(set_var(strlit "d")v(set_locals(locals s)u))_ _ _ U T ltac:(discriminate)H)as Tail.
change(k=YA YRu+i+h)in B.
assert(S:YA YRu<=100)by(vm_compute;discriminate).
assert(C:clean_fee<=27140000000000)by(vm_compute;discriminate).
lia.
Qed.
End QdzL.
Module QdzM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay Qa8 QdKg QdKf QdKh Qcg Qcz QdXv QdXy QdzH.
Import QdXs QdXu QdXw Q7t QdmC QdYA QbM QdzL.
Definition exit_due(mode:N):N:=if mode=? 1 then 436 else 130.
Lemma other_exit {F} res(s t:state 64 F)j w:Ya s YeL w ->w<>n2w 1 ->mapped s ->evaluate(snd YhK,s)=(res,t) ->res<>Some TimeOut ->source_work YA(snd YhK)s=Some j ->j<=11500000000000.
Proof.
intros M Diff Map E Good W.
assert(G:eval s(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd YhK,s)=evaluate(other,s))by(apply Ynk;exact G).
rewrite A in E.
destruct(Yaz YA other s)as[k K].
assert(B:@Yb1 F YA other other_price)by exact(YdY _(capped_prices_sound F)_ _ other_quote).
pose proof(B s res t k Map E Good K)as L.
change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaO in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
Import QdXs QdXu QdXw.
Lemma scan_floor:floor_ok(snd YhK)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb1 F YA(snd YhK)price.
Hypothesis Fits:price<=38680000000000/\ 1420000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+16)/16.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Ytr s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YA witness_scan s=Some k ->k+owed C r t<=YA witness_scan+0+n.
Proof.
intros Start E Nt W.
refine(Ykd8 C _ _ funded_inv 0 bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YdS _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YA witness_scan<=88750000000*exit_due mode).
{ assert(S:YA witness_scan<=100)by(vm_compute;discriminate).
unfold exit_due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Ytr z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:exit_due mode<=pending mode+130)by(unfold exit_due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(exit_due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHq _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YA witness_scan)by(vm_compute;reflexivity).
assert(Step:j+YA witness_scan<=88750000000*QdXu.charge mode u).
{ unfold QdXu.charge;unfold exit_due in Bill;destruct(mode=?1)eqn:One.
{ apply N.eqb_eq in One;subst mode.
destruct Config as(Map&_&_&_&Md&_).
pose proof(completed_price(dec_clock z)u j Md Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
destruct(mode=?0)eqn:Z;[|exact Bill].
destruct(bool_decide(Ya u YeL(n2w 2)))eqn:U;[|exact Bill].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlAh(dec_clock z)u j Md U Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
assert(Spend:bank d+(j+YA witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+16))16 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(QdXu.charge mode u)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End QdzM.
Module QdzN.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qk7 Qbx QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdmA QdzI QdzJ QkT QJ Q7t QdmC.
Definition at_pair(p:prog 64):option N:=match p with|DecCall x _ _ _ _=>if bool_decide(x=strlit "pi")then Some pair_fee else None|_=>None end.
Definition no_loop(_:exp 64)(_:prog 64):option N:=None.
Definition step_fee:N:=Eval vm_compute in match region_quote at_pair no_loop(YaI QdmC.capped_prices) (Yh guestFn__decode_step)with Some n=>n|None=>0 end.
Print step_fee.
Lemma step_checked:region_quote at_pair no_loop(YaI QdmC.capped_prices) (Yh guestFn__decode_step)=Some step_fee/\ marked_regions at_pair(Yh guestFn__decode_step)=[(pair_piece,pair_fee)].
Proof. vm_compute;split;reflexivity. Qed.
Theorem step_work F:@Yb1 F YA(Yh guestFn__decode_step)step_fee.
Proof.
destruct step_checked as(Q&Mark).
intros s r t k M.
refine(Y2d at_pair no_loop(YaI QdmC.capped_prices) (fun _(_:state 64 F)=>True) (fun _=>true)_ _ _ _ _ _ Q s r t k I M).
- intros;exact I.
- intros f ps b sh n D P u v w j _;exact(QdmC.capped_prices_sound F _ _ _ _ _ D P u v w j).
- apply YS4;intros q n In;rewrite Mark in In;destruct In as[Eq|[]];injection Eq as<- <-.
intros u v w j _;exact(pair_budget F u v w j).
- vm_compute;repeat split.
Qed.
End QdzN.
Module QdzO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay Qa8 Qbx QdKg QdKf Qcg Qcz.
Import panProps.
Import QdXs QdXu QdXw QdzM QbM.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->YdR C(set_var key v s)q n) ->YdR C s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YA(Dec key sh e q)+j+owed C o z<=YA(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:YdR C s p a ->YdR C s(Seq p(panLang.Return e)) (1+(a+YA(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YA(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YA(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YA(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QsE Q7t QdmC QdzN Qpk.
Definition pair_table:=QdmC.capped_prices|+ (strlit "_decode_step",step_fee).
Lemma pair_env F:@Ydq F(YaI pair_table).
Proof.
unfold pair_table;refine(YlX _ _ _ _ _ _(QdmC.capped_prices_sound F)_(step_work F));vm_compute;reflexivity.
Qed.
Definition decoder_row:N:=Eval vm_compute in match Yda(YaI pair_table)(snd YhK)with Some k=>k|None=>0 end.
Print decoder_row.
Lemma decoder_row_checked:Yda(YaI pair_table)(snd YhK)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition witness_rate:N:=1420000000000.
Definition body_allowance C:=YA witness_scan+28*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbD hp fp sp ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(pair_env F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=38680000000000/\ 1420000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,YdR C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- YdR _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(Ytr s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[stack_due]in L;change(pending 1)with 306 in L;nia.
- exact(fun R=>proj2(YdS witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YA ?p] =>let x:=eval vm_compute in(YA p)in change(YA p)with x end;lia.
Qed.
End QdzO.
Module QdzP.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qcc Qar Qcg QdzO Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdzP.
Module QdzQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qbx Qcg.
Import panProps.
Import QbM Qff Q7t QdzO.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaI capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdzP Qcl Qcn QJ QG.
Definition from_base:N:=45930446031453.
Definition decode_base:N:=45930446031347.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",39760000000158);(strlit "_decode_witness_node_mpt",39760000000125); (core_name,39760000000104)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>YcM witness_rate QG.entry_call(set_clock k s0) (Ybh funded_prices)).
Proof.
refine(Ya8 _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(Y53 witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Ydr;exact(capped_prices_sound _ f ps p sh m L Q).
- apply Ywp.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QdzQ.
Module QdzR.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qcc Qar Qcg QdzO Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qcz QdzP.
Definition premium(C:N):=(witness_rate-C)*251658241.
Definition fallback(C:N):=body_allowance witness_rate+100+premium C.
Theorem YloG C:C<=witness_rate ->covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)funded_body(fallback C)).
Proof.
intro Le;refine(Ya8 _ _ _(Yab _ _(body_paid witness_rate(N.le_refl _)) (Yab _ _ Ye5 Ycn))).
intros input ctxt s0 k(Prev&D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
assert(Cap:room u<=251658241).
{ destruct Ptr as(Ph&_);destruct O as(Low&High&_).
rewrite(Ytr u h Ph High).
change(2701131776<=w2n h)in Low;change(1+(2952790016-w2n h)<=251658241);lia. }
intros r t j E G W;destruct(Prev u Site Mu H r t j E G W)as(Bound&Keep).
split;[|exact Keep].
unfold owed in*;unfold fallback,premium.
pose proof(N.mul_le_mono_r _ _(room t)Le).
assert(X:witness_rate*room u<=C*room u+(witness_rate-C)*251658241).
{ replace(witness_rate*room u)with(C*room u+(witness_rate-C)*room u)by nia.
apply N.add_le_mono_l,N.mul_le_mono_l;exact Cap. }
destruct(resumes r);lia.
Qed.
End QdzR.
Module QdzS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qbx Qcg.
Import panProps.
Import QbM Qff Q7t QdzQ QdzR Qcl Qcn QJ QG.
Definition rate:N:=485000000000.
Definition decoder_table:=paid_table(YaI capped_prices) [(core_name,fallback rate)]chain_names.
Definition rows:=Eval vm_compute in match decoder_table with Some l=>l|None=>[]end.
Lemma reflected:decoder_table=Some rows.
Proof. vm_compute;reflexivity. Qed.
Theorem environment:covered_starts(fun _ _ s0 k=>YcM rate QG.entry_call(set_clock k s0) (Ybh rows)).
Proof.
refine(Ya8 _ _ _(YloG rate ltac:(vm_compute;discriminate))).
intros input ctxt s0 k B.
refine(Y53 rate _ _ _ chain_names _ _ _ _ reflected).
- intros f ps p sh m L Q;apply Ydr;exact(capped_prices_sound _ f ps p sh m L Q).
- apply Ywp.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QdzS.
Module Q9E.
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
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qwh Qzw Qff Qwc.
Definition ws_prices:=paid_table(over YkdY)QdzS.rows Ykda.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>YcM QdzS.rate QG.entry_call(set_clock k s0) (Ybh ws_layers)).
Proof.
refine(Ya8 _ _ _(Yab _ _ YkdZ QdzS.environment)).
intros input ctxt s0 k(E&R).
exact(Y53 QdzS.rate _ _ _ Ykda E _ _ R ws_checked).
Qed.
Import Qcg QeC FrameIterationWork.
Definition hot_calls:=List.map strlit["trap_with";"check_gas";"is_warm_storage_key";"warm_storage_key";"jset";"get_pre_state_account_optional";"get_account_optional";"set_storage";"get_storage";"get_storage_original";"op_sload";"op_sstore"].
Import QdJu QdIy.
Definition hot_seed:=(strlit "alloc",84)::ws_layers.
Definition hot_prices:=paid_table(over YkdY)hot_seed hot_calls.
Definition hot_layers:=Eval vm_compute in match hot_prices with Some l=>l|None=>[]end.
Lemma hot_checked:hot_prices=Some hot_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem hot_environment:covered_starts(fun _ _ s0 k=>YcM QdzS.rate QG.entry_call(set_clock k s0) (Ybh hot_layers)).
Proof.
refine(Ya8 _ _ _(Yab _ _ YkdZ ws_environment)).
intros input ctxt s0 k(E&R).
refine(Y53 QdzS.rate _ _ _ hot_calls E _ _ _ hot_checked).
apply Ywp;[exact R|].
intros ps p sh L;rewrite QdIy.alloc_lookup in L;injection L as _<- _;apply QdJu.alloc_paid.
Qed.
Definition sstore:=Eval vm_compute in match Ybh hot_layers(strlit "op_sstore")with Some p=>p|None=>0 end.
Definition sload:=Eval vm_compute in match Ybh hot_layers(strlit "op_sload")with Some p=>p|None=>0 end.
Lemma hot_prices_checked:Ybh hot_layers(strlit "op_sstore")=Some sstore/\ Ybh hot_layers(strlit "op_sload")=Some sload.
Proof. vm_compute;split;reflexivity. Qed.
Import Qhf.
Definition hot_rows:list YbJ:= [(strlit "op_sstore",([],sstore));(strlit "op_sload",([],sload))].
  Definition rate:=QdzS.rate.
Definition rows:=hot_layers.
Definition environment:=QdzB.YloF rate _ hot_environment.
End Q9E.
Module QFL.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QjS Qjq QlB QeC FrameIterationWork.
Import QAt.
Import Qhf Qkw Qds QBB Qfo Qcg.
Import words.
Import QBL QpU QdMJ QdJd Qhc Q7h Qa6f Qa6o QdaF QdMN.
  Import QdzE QdaI QdzC QdaO.
Definition lean_rate:N:=485000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YtU root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YAs root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(YbL Yfd)sharp_rows.
Definition curves:rows_fun:=known YyL Yzt.
Definition digits:rows_fun:=least base_rows(known(fst YRy) (snd YRy)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->YdR lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YU2 lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->YdR lean_rate s p n) ->Yb2 lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Yb2 lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition YloH:N:=Eval vm_compute in match grown base_rows(Yh guestFn_pre_ecrecover)with Some n=>n|None=>0 end.
Lemma check_ecrecover:YdF(grown base_rows(Yh guestFn_pre_ecrecover))YloH=true. Proof. vm_compute;reflexivity. Qed.
Definition YloI:N:=Eval vm_compute in match grown base_rows(Yh guestFn_pre_sha256)with Some n=>n|None=>0 end.
Lemma check_sha:YdF(grown base_rows(Yh guestFn_pre_sha256))YloI=true. Proof. vm_compute;reflexivity. Qed.
Definition YloJ:N:=Eval vm_compute in match grown base_rows(Yh guestFn_pre_ripemd160)with Some n=>n|None=>0 end.
Lemma check_ripemd:YdF(grown base_rows(Yh guestFn_pre_ripemd160))YloJ=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst YlF3)(snd YlF3)).
Definition YloK:N:=Eval vm_compute in match grown point_rows(Yh guestFn_pre_p256verify)with Some n=>n|None=>0 end.
Lemma check_p256:YdF(grown point_rows(Yh guestFn_pre_p256verify))YloK=true. Proof. vm_compute;reflexivity. Qed.
Definition modexp_paid:N:=31753670290608.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",YloH);(strlit "pre_sha256",YloI);(strlit "pre_ripemd160",YloJ);(strlit "pre_p256verify",YloK); (strlit "pre_bls_g1_msm",4775);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbJ:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbJ:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_modexp:YdF(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_cast_no_check(eq_refl true). Qed.
  Definition pre_new:N:=Eval vm_compute in match walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body with Some n=>n|None=>0 end.
Lemma new_computed:YdF(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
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
Hypothesis Given:List.Forall(YaW root start)Yfd.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yhp root start Yfd Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YyL Yzt YGu YG6)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YRy).
{ exact(YlEb F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=QddI.YlKn root start/\ forall s,reached root start blue_pair s->mapped s->QdaH.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(Yb2 lean_rate root start)grown_rows.
Proof.
intros[Msm Blue];unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YdT _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YdT _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YdT _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(YdT _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YlF4 F))(proj2(YlF4 F))).
- refine(row_from root start _ _ _ decl_g1 _);intros s Re M H.
exact(QCZ.YGH QdzF.fee_rate lean_rate s(QddD.msm true)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(QdzG.msm_paid true s M H(Msm true s Re M))).
- refine(row_from root start _ _ _ decl_g2 _);intros s Re M H.
exact(QCZ.YGH QdzF.fee_rate lean_rate s(QddD.msm false)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(QdzG.msm_paid false s M H(Msm false s Re M))).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YdT _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Yb2 lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ybt lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded/\ forall s,reached root start Ylw s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ybt lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (YdT _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yyv lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QFL.
Module QdzT.
Import QrG Qoo Qlp Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp QT QnK Qoi QoJ Qq6 QiV QhO.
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
Import Qap.
Import SiteTracker.
Import Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab Qng Qpd QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import FrameIterationWork.
Import Qu0 QvX.
Open Scope N_scope.
Import QvT QhE.
Import Qee Qa2 SiteTracker QAM QRW IRBackCapBuilderShift.
Import QdaG QdbV QdbW Qdbc Qdbf Qdbk.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->QFL.pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ QddI.YlKo Qdby.done_pairs_hold)QdNq.done_pairs_hold)).
intros input ctxt s0 k[[A B]P]s t At Run;split;[exact(conj(A s t At Run)(B s t At Run))|exact(P s t At Run)].
Qed.
End QdzT.
Module QUc.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import QJ.
Import QjS QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 Qsa QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Lemma pre_entry {F} root(start:state 64 F)n:Ybt lean_rate root start run_body n ->Yb2 lean_rate root start(Ydy n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)Qv8.run_decl)). subst body.
exact(P s R M H).
Qed.
End QUc.
Module QVh.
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
Import QG Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qfl QaP QbM.
Import Qwb QJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt Qhf Qkw Qcg.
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
Import Qbe QT Qap QN QQ Qa7 Qum QbM Qab.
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
Import QG Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qfl QaP QbM.
Import Qwb QJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt Qhf Qkw Qcg QBB Qfo QBL QtH QDg QrU QIN QFL.
Open Scope N_scope.
Local Opaque walk known YbL Yea.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybt Q9E.rate root start p n ->Ybt lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:Q9E.rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YdS p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):QdzB.YoS Q9E.rate root start(Qff.Ybh Q9E.rows) ->List.Forall(Yb2 lean_rate root start)Q9E.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(proj1(Env _ _ _ _ _ D(proj1 Q9E.hot_prices_checked)))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(proj1(Env _ _ _ _ _ D(proj2 Q9E.hot_prices_checked)))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QEz.
Definition split_rows price m:=Yel lean_rate(known m sharp_rows)Yea 200 Yyi(Q9E.hot_rows++Y6B lean_rate m[Ydy price]).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->YtU root start f args out) ->List.Forall(Yb2 lean_rate root start)R ->YuJ lean_rate m R split_all=Some n ->Ybt lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Y5E s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YD4(YED lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YED in Q.
destruct(walk_ok lean_rate _ Yea R root start A(YiE root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=YbL Yj0 in YuJ lean_rate m(split_rows price m)split_all.
  Theorem marked_dispatch {F} root(start:state 64 F)gs price q:Yb2 lean_rate root start(Ydy price) -> (let m:=YbL gs in YuJ lean_rate m(split_rows price m)split_all=Some q) ->List.Forall(YaW root start)gs ->QdzB.YoS Q9E.rate root start(Qff.Ybh Q9E.rows) ->Ybt lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Pre Check G E.
refine(split_cost root start _ _ _(Yhp _ _ _ G)_ Check).
unfold split_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold Y6B;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=Yel lean_rate(known m sharp_rows)Yea 200 YE2[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yea(exit_rows m)200[]Ybo.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiL)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(YbL lower_given)with Some n=>n|None=>0 end.
Lemma revert_exit_checked:YdF(exit_cost(YbL lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbL YaI Ybo walk known Yea.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YaW root start)lower_given ->Ybt lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yea _ root start(Yhp _ _ _ G) (YiE root start)_ 200%nat _[]_ s(YdT _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|constructor].
- intros x a v A;discriminate A.
Qed.
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YdR lean_rate s YR price).
End QVh.
Module QdzU.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import Qcz QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h QFL.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdda Qdde Qddf.
Import list.
Import extra.
Import alist finite_map.
Import QU.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation top:=(0,2^64-1).
Definition wide_args:list rng:=[top;top;top;(0,1024);top].
Definition min_state:state2:=List.fold_left(take trial_text) [Row 10 "min" [(32,32);top]] (Qa5T.YKI,[]).
Definition modexp_rows(T:rows_fun):rows_fun:=fun f args=>if andb(Ydc f(strlit "buffer_read")) (fits args wide_args)then Some(wide_read,top)else if Ydc f(strlit "min")then known(fst min_state) (snd min_state)f args else T f args.
Definition modexp_quote:=trace lean_rate(modexp_rows digits)no_loops 100[] (Yh guestFn_pre_modexp).
Definition modexp_short:N:=Eval vm_compute in match modexp_quote with Some n=>n|None=>0 end.
Lemma modexp_checked:modexp_quote=Some modexp_short.
Proof. vm_cast_no_check(eq_refl(Some modexp_short)). Qed.
Lemma wide_size {F} (s:state 64 F)vs ps body sh:FLOOKUP Yi(strlit "buffer_read")=Some(ps,(body,sh)) ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged wide_args vs ->body=Yh guestFn_buffer_read/\exists sz,Ya s(strlit "size")sz/\w2n sz<=1024.
Proof.
intros D Loc Sh Rg;rewrite YlLI in D.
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
- injection Q as<-;apply andb_true_iff in Hit as(Nm&Ft);pose proof(Ykdo _ _ Nm)as ->.
intros ps body sh D s vs At M Loc Sh Rg r t k E Nt W.
destruct(wide_size s vs ps body sh D Loc Sh(fits_sound _ _ _ Ft Rg))as(-> &sz&Sz&Le).
split;[exact(YlKp s sz M Sz Le r t k E Nt W)|intros v _;apply top_all].
- clear Hit;destruct(Ydc f(strlit "min"));[|exact(Th f args out Q)].
refine(fine_rows root start(known(fst min_state) (snd min_state))_ f args out Q).
assert(G:good F min_state).
{ unfold min_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5T.Yarx F)|constructor]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)Yfd.
Theorem modexp_short_holds:Yb2 lean_rate root start(strlit "pre_modexp",([],modexp_short)).
Proof.
refine(row_from root start _ _ _ decl_modexp _);intros s Re M H.
exact(trace_ok lean_rate(modexp_rows digits)no_loops root start(modexp_rows_hold root start digits(digits_hold root start Given)) (no_loops_hold root start)100%nat _[]_ s modexp_checked Re M H(knows_none F s)).
Qed.
End Prices.
End QdzU.
Module QdzV.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h QFL.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qddf.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi guestAst source_work.
  Definition blake_quote:=trace lean_rate base_rows no_loops 100[] (Yh guestFn_pre_blake2f).
Definition blake_short:N:=Eval vm_compute in match blake_quote with Some n=>n|None=>0 end.
Lemma blake_checked:blake_quote=Some blake_short.
Proof. vm_cast_no_check(eq_refl(Some blake_short)). Qed.
Lemma decl_blake:FLOOKUP Yi(strlit "pre_blake2f")=Some([],(Yh guestFn_pre_blake2f,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque trace base_rows.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)Yfd.
Theorem blake_short_holds:Yb2 lean_rate root start(strlit "pre_blake2f",([],blake_short)).
Proof.
refine(row_from root start _ _ _ decl_blake _);intros s Re M H.
exact(trace_ok lean_rate base_rows no_loops root start(base_hold root start Given) (no_loops_hold root start)100%nat _[]_ s blake_checked Re M H(knows_none F s)).
Qed.
End Prices.
End QdzV.
Module QdzW.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbT QbM.
Import Qcz QJ.
Import QeC FrameIterationWork Qa8.
Import Qhf Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h Qa6f Qa6o QFL QdaH QdbL.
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
Import Qay QbM Qao QT QN QQ Qbn.
Open Scope N_scope.
Import QbT Qa8 QJ QsH Qa6f QSS Qa2t QaM Qbx Qa6n Qa6o QU QFy Qds QeC QrN QdYe Qddf.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi source_work.
  Local Abbreviation few_check_price:=Qddj.YlLf.
Local Abbreviation few_check_work:=Qddj.YlLj.
Definition zero_row:row:=(strlit "memzero",([(0,2^64-1);(0,32)],(36+65*(32/8+7),(0,2^64-1)))).
Lemma zero_row_fine F:row_fine F zero_row.
Proof.
intros ps body sh D s vs M Loc Sh Rg;unfold zero_row in D,Rg|-*;cbn[fst snd]in D,Rg|-*;rewrite YlBm in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_memzero=body)as E2.
rewrite<-E1 in Loc,Sh;rewrite<-E2;clear D E1 E2.
pose proof(List.Forall2_length Rg)as Ln;destruct vs as[|v0[|v1[|v2 vs]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? R2 _].
assert(W:exists sz,v1=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 1 l panLang.One)Sh)as Q;cbn in Q;destruct v1 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);destruct R2 as(_&Le);cbn[snd]in Le.
intros r t k E Nt W;split;[|intros v _;apply top_all].
refine(N.le_trans _ _ _(YhwX s sz M _ _ r t k E Nt W) (short_scan 36 65 _ _ Le)).
- unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change wrap with 18446744073709551616;lia.
Qed.
Definition post_quote:=option_map rc(body_price Yyq[zero_row]100 YFg[]).
Definition tight_post:N:=Eval vm_compute in match post_quote with Some n=>n|None=>0 end.
Lemma post_checked:match body_price Yyq[zero_row]100 YFg[]with Some o=>rc o=?tight_post|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Import QdbK.
Local Opaque YRA YlJ4 body_price price Yyq YaI.
Lemma tight_post_work {F}:@Yb1 F YA YFg tight_post.
Proof. intros s r t k M;exact(body_from_known Yyq[zero_row]100 YFg[]tight_post s(@YXR F) (List.Forall_cons _(zero_row_fine F) (List.Forall_nil _))post_checked M(knows_none F s)r t k). Qed.
Definition tight_wrapper_price:N:=YJn+YA YvH+few_check_price+tight_post.
Eval vm_compute in tight_wrapper_price.
Theorem tight_wrapper_work {F} root(start s:state 64 F):reached root start Ylw s ->mapped s ->YlEg s ->Ybq s Ylw tight_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YA YvH+(few_check_price+tight_post)).
assert(Suffix:forall u,caller_path Y7c YvH u Ylw s ->mapped u ->Ybq u YvH suffix).
{ intros u Path Mu.
pose proof(YJm _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(Ybq u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb4U YFg) (YA YvH+(few_check_price+tight_post))).
apply(Yb5f _ _ _ _ _ few_check_price tight_post _ Mu).
- intros body ls rt Entry.
destruct(YlEe _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact tight_post_work. }
pose proof(Yb4A _ _ _ _ YJn suffix s r t k checker_cut(@YdY F _ YXR _ _ prefix_price)ltac:(unfold suffix,YJn,few_check_price;lia)Suffix M E NT W).
unfold tight_wrapper_price,suffix in*;lia.
Qed.
Theorem tight_pairs_work {F} root(start s:state 64 F):reached root start Ylw s ->mapped s ->QdaH.frame_values s ->Ybq s Ylw tight_wrapper_price.
Proof. intros R M V;exact(tight_wrapper_work root start s R M(QdaH.YlEm s M V)). Qed.
  Theorem tight_pair_holds {F} (root:prog 64) (start:state 64 F):(forall s,reached root start Ylw s ->mapped s ->QdaH.frame_values s) ->Yb2 lean_rate root start(strlit "pre_alt_bn128_pairing_check",([],tight_wrapper_price)).
Proof.
intro V;refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yyv lean_rate s _ _ pair_floor M H(tight_pairs_work root start s Re M(V s Re M))).
Qed.
End QdzW.
Module QdzX.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbn Qao QN QT Qds QeC QFy QyR.
Open Scope N_scope.
Import QdbK Qddj QdzW QdJi.
Local Opaque evaluate Yi.
Definition dawn_step:=(1%nat,(strlit "bn254_pairing_check",[top;top])).
Definition dawn_rows:=Eval vm_compute in more_rows YRA(zero_row::YlLd)dawn_step.
Definition dawn_body:=Yh guestFn_pre_alt_bn128_pairing_check.
Definition dawn_value t:=match record_body YRA t 400 dawn_body[]with Some o=>rc o|None=>0 end.
Definition dawn_price:=Eval vm_compute in dawn_value dawn_rows.
Eval vm_compute in dawn_value YlJ4.
Eval vm_compute in dawn_value(zero_row::YlJ4).
Lemma dawn_checked:list_eqb YkVd(more_rows YRA(zero_row::YlLd)dawn_step)dawn_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma dawn_sound {F}:List.Forall(row_fine F)dawn_rows.
Proof.
rewrite<- (YkVf _ row_same _ _ dawn_checked).
exact(YkVi YRA _ dawn_step YlJ3(List.Forall_cons _(zero_row_fine F) (List.Forall_cons _(YlLi F)YlJ6))).
Qed.
Theorem dawn_fine {F}:@Yb1 F YA dawn_body dawn_price.
Proof. refine(YkWo YRA dawn_rows dawn_body dawn_price YlJ3 dawn_sound _). vm_cast_no_check(eq_refl true). Qed.
End QdzX.
Module QdzY.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbX QJ QaM Qab QZH QU QN QT Qa0x QtU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=Yh guestFn__decode_witness_node.
Import QaWi Qoj Qav Qbs QdYM QbN.
Import Qbf Qaj Qdfe QbFc.
Definition after_lookup:=Eval vm_compute in YjQ(Call None(strlit "htab_set") []).
Lemma YloL:forallb(YaD scan_mark(in_list after_lookup))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YloM {F} key sh f args rest(s t:state 64 F):code s=Yi ->excludes_site scan_mark(in_list after_lookup)rest=true ->reached(DecCall key sh f args rest)s funded_body t ->exists vs b ls rt,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached b(set_locals ls(dec_clock s))funded_body t.
Proof.
intros C Q R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
pose proof(YfE _ _ _ _ C E)as Cu.
inversion E;subst;[|exfalso;pose proof(YaR _ _ YloL _ _ _ _ Cu Q Next)as Bad;discriminate Bad].
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
do 4 eexists;split;[exact Args|split;[exact Look|exact Next]].
Qed.
Lemma YloN {F} g val(s u:state 64 F):evaluate(If g(panLang.Return val)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[test]| |]|];try discriminate.
destruct(negb _).
- rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s val);try discriminate;destruct(_<=?_);discriminate.
- rewrite evaluate_eqn;cbn[evaluate_body];intros[= ->];reflexivity.
Qed.
Lemma YloO {F}(s t:state 64 F)ws db hash:code s=Yi ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->memory s ws=panSem.Word db ->Ya s(strlit "root")hash ->reached(Yh guestFn_ws_storage_trie)s funded_body t ->exists e,reached witness_root_body e funded_body t/\ Ya e(strlit "db")db/\ Ya e(strlit "root_hash")hash/\ Yx e=Yx s/\memaddrs e=memaddrs s/\be e=be s/\code e=Yi.
Proof.
intros C W D H R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
inversion E;subst.
destruct((fun H=>before_decoder _ _ _ _ _ _ _(YfE _ _ _ _ C E)H Next)ltac:(vm_compute;reflexivity))as(vs&b&ls&rt&v&z&Args&Look&Run&Rest).
cbn[set_var set_locals code]in Look;rewrite C in Look.
lazymatch type of Run with evaluate(_,?st)=_=>set(ent:=st)in*end.
pose proof(Yb3 8(strlit "htab_get")(proj2(proj2 trie_tables))vs b ls rt Look ent z _ C Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
lazymatch type of Rest with reached _ ?st _ _=>set(mid:=st)in*end.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct((fun H=>after_guard _ _ _ _ Cm H Rest)ltac:(vm_compute;reflexivity))as(y&Guard&Tail).
pose proof(YloN _ _ _ _ Guard)as ->.
destruct((fun H=>YloM _ _ _ _ _ _ _ Cm H Tail)ltac:(vm_compute;reflexivity))as(av&body&args&sh&A&L&At).
assert(G:globals mid=globals s)by exact(f_equal snd Data).
assert(M:memory mid=memory s)by exact(f_equal fst Data).
assert(Root:Ya mid(strlit "root")hash).
{ unfold mid,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact H. }
cbn[extra.OPT_MMAP eval]in A;rewrite Root in A.
assert(Wm:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws))by(now rewrite G).
cbn -[mid]in A;rewrite Wm in A;cbn -[mid]in A.
rewrite !(proj1 WORD_ADD_0)in A.
destruct(classical_dec _)in A;[rewrite M,D in A|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite Cm,(proj1 trie_tables)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
eexists;split;[exact At|].
unfold Ya;cbn[set_locals locals].
do 2(split;[try rewrite !FLOOKUP_UPDATE;reflexivity|]).
exact(conj Data(conj Dom(conj Byte Cm))).
Qed.
End QdzY.
Module QdzZ.
Import HostMemory.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qab QT.
Open Scope N_scope.
Import Parameters.
Import QU QQ Qar Qdfd QdfG Qdvb QdzY Qdfh.
Theorem YloP(start s:state 64 HostMemory.HostMemory)hp fp sp hash:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->registry start s -> (forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws<=w2n hp) ->Ya s(strlit "root")hash ->Y9Q(Yh guestFn_ws_storage_trie)s.
Proof.
intros M A O Reg Top H t Site.
pose proof Reg as(ws&lo&hi&Ws&Ready&_).
destruct(YlNI start s ws lo hi hp Ready(proj1 A)(Top ws Ws)(proj1(proj2 O)))as(db&arr&n&Cell&_).
destruct(YloO s t ws db hash(proj1 M)Ws Cell H Site)as(e&Path&DB&Hash&Data&Dom&Byte&C).
assert(G:globals e=globals s)by exact(f_equal snd Data).
assert(E:memory e=memory s)by exact(f_equal fst Data).
assert(Ae:YaH e hp fp sp)by(unfold YaH;now rewrite G).
destruct(Ylji start s e Reg Dom Byte ltac:(now rewrite G)ltac:(intros;now rewrite E))as(w&l&h&W&Db&_).
rewrite G,Ws in W;injection W as<-.
destruct(YlNI start e ws l h hp Db(proj1 Ae)(Top ws Ws)(proj1(proj2 O)))as(d&ar&cnt&CellE&Own&Fit&Base&Cap).
rewrite E,Cell in CellE;injection CellE as<-.
exact(YlOn e hp fp sp db hash ar cnt l h(conj C(eq_trans Dom(proj2 M)))Ae O Own Fit Cap Base DB Hash t Path).
Qed.
End QdzZ.
Module Qdza.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qcg.
Import panProps.
Import QbM Q7t.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qaw.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qcc Qar Qcg.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qae QJ.
Import Qac Qdfd Qai Qab Qah Qdvb QdzZ Qdds Qag Qddq Qcv2 QcLy Qb48 QbIZ Qaf.
Local Abbreviation sr:=(Yh guestFn_ws_storage_root_of).
Local Abbreviation tr:=(Yh guestFn_ws_storage_trie).
Theorem YloQ input ctxt s0 k(s t:state 64 HostMemory.HostMemory)hp rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start sr s ->registry start s ->Yn s hp ->w2n hp<=w2n Yy -> (forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+8<=w2n hp) ->evaluate(sr,s)=(Some(panSem.Return rv),t) ->registry start t.
Proof.
intros D start U P R Reg Hp Lim Top Run.
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ R)as C.
destruct(Yi5L input ctxt s0 k s D R)as(bs&nib&B&Nib&Bound).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Ylji start s t Reg Dom Byte _ _).
- exact(Yao _ _(proj1(proj2 code_pins)) (sr,s)C ltac:(vm_compute;reflexivity)_ _ Run).
- intros ws Ws a(Spot&NibW&_)L A.
pose proof(Top ws Ws)as Room.
pose proof(NibW nib(eq_trans(eq_sym(YjMW input ctxt s0 k s D R))Nib))as Gap.
apply(YFt s t a rv C);[|exact Run].
exact(YFE input ctxt s0 k s t hp nib a 0 rv D R Hp Lim ltac:(lia)Nib Gap Spot U P Run(N.le_0_l _)).
Qed.
Theorem YloR input ctxt s0 k(s:state 64 HostMemory.HostMemory)hash:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start tr s ->registry start s -> (forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->forall hp,Yn s hp ->w2n ws<=w2n hp) ->Ya s(strlit "root")hash ->Y9Q tr s.
Proof.
intros D start U P Site Reg Top H.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
assert(A:YZ s).
{ refine(Yld Yffu start s tr 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(YloP start s h fp sp hash(path_mapped _ _ _ _ M Site)Ptr O Reg(fun w W=>Top w W h(proj1 Ptr))H).
Qed.
End Qdza.
Module Qdzb.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbX QJ QaM Qab QsX QZH QU QN QT Qa0x QtU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=Yh guestFn__decode_witness_node.
Import QaWi Qoj Qav Qbs QdYM QY QbN QaVX QarI QbIZ QdzY.
Definition quiet:=Eval vm_compute in YjQ(Seq(Call None(strlit "memeq") []) (Seq(Call None(strlit "ws_storage_root_of") []) (match Yffx with DecCall _ _ _ _ tail=>tail|_=>Skip end))).
Lemma quiet_closed:forallb(YaD scan_mark(in_list quiet))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma no_decoder {F} p(s t:state 64 F):code s=Yi ->excludes_site scan_mark(in_list quiet)p=true ->reached p s funded_body t ->False.
Proof. intros C X R;pose proof(YaR _ _ quiet_closed _ _ _ _ C X R)as Bad;discriminate Bad. Qed.
Lemma before_decoder {F} key sh f args rest(s t:state 64 F):code s=Yi ->in_list quiet f=true ->reached(DecCall key sh f args rest)s funded_body t ->exists vs b ls rt v z,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ reached(DecCall key sh f args rest)s b(set_locals ls(dec_clock s)) /\ reached(DecCall key sh f args rest)s rest(set_var key v(set_locals(locals s)z)) /\ reached rest(set_var key v(set_locals(locals s)z))funded_body t.
Proof.
intros C Q R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
pose proof(YfE _ _ _ _ C E)as Cu.
inversion E;subst.
- exfalso;refine(no_decoder _ _ _ Cu _ Next).
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>exact(YeI _ _ quiet_closed _ _ _ _ _ _ C H Q)end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as Ent;destruct H as(vs&Args&Look&Tick)end.
do 6 eexists;split;[exact Args|split;[exact Look|split;[eassumption|]]];split;[eapply reached_child;[constructor|eapply bound_run;exact Ent]|split;[eapply reached_child;[constructor|exact E]|exact Next]].
Qed.
Lemma after_guard {F} g body(s t:state 64 F):code s=Yi ->excludes_site scan_mark(in_list quiet)g=true ->reached(Seq g body)s funded_body t ->exists u,evaluate(g,s)=(None,u) /\reached body u funded_body t.
Proof.
intros C Q R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
inversion E;subst;[exfalso;exact(no_decoder _ _ _ C Q Next)|eexists;split;[eassumption|exact Next]].
Qed.
Lemma enter_decoder {F} key sh f args rest(s t:state 64 F):code s=Yi ->excludes_site scan_mark(in_list quiet)rest=true ->reached(DecCall key sh f args rest)s funded_body t ->exists vs b ls rt,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached(DecCall key sh f args rest)s b(set_locals ls(dec_clock s)) /\ reached b(set_locals ls(dec_clock s))funded_body t.
Proof.
intros C Q R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
pose proof(YfE _ _ _ _ C E)as Cu.
inversion E;subst;[|exfalso;exact(no_decoder _ _ _ Cu Q Next)].
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
do 4 eexists;split;[exact Args|split;[exact Look|split;[eapply reached_child;[constructor|exact E]|exact Next]]].
Qed.
Local Example world_names:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Y8Y,One)) /\ FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)) /\ FLOOKUP Yi(strlit "ws_storage_trie")=Some([(strlit "root",One)],(Ywa,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YloS {F}(s t:state 64 F):code s=Yi ->reached YuV s funded_body t ->exists a b rv cache hash,reached YuV s Y8Y a/\ Yj a=Yj s/\evaluate(Y8Y,a)=(Some(panSem.Return rv),b) /\ Yj cache=Yj b/\reached YuV s Ywa cache/\ Ya cache(strlit "root")hash/\reached Ywa cache funded_body t.
Proof.
intros C Site;destruct world_names as(Root&Eq&Cache).
unfold YuV in Site.
destruct((fun H=>before_decoder _ _ _ _ _ _ _ C H Site)ltac:(vm_compute;reflexivity))as(vs&body&ls&rt&rv&b&_&L&Run&Ra&Rb&Next).
unfold lookup_code in L;rewrite C,Root in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Next with reached _ ?st _ _=>set(mid:=st)in*end.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct((fun H=>before_decoder _ _ _ _ _ _ _ Cm H Next)ltac:(vm_compute;reflexivity))as(vs1&body1&ls1&rt1&rv1&z&_&L1&Compare&_&Rz&Rest).
unfold lookup_code in L1;rewrite Cm,Eq in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
lazymatch type of Compare with evaluate(_,?st)=_=>pose proof(YVr st z _ Cm Compare)as Frame end.
lazymatch type of Rest with reached _ ?st _ _=>set(comp:=st)in*end.
assert(Cc:code comp=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Cm).
destruct((fun H=>after_guard _ _ _ _ Cc H Rest)ltac:(vm_compute;reflexivity))as(u&Gu&Query).
pose proof(YloN _ _ _ _ Gu)as ->.
destruct((fun H=>enter_decoder _ _ _ _ _ _ _ Cc H Query)ltac:(vm_compute;reflexivity))as(vs2&body2&ls2&rt2&_&L2&Rc&Path).
unfold lookup_code in L2;rewrite Cc,Cache in L2;destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of Path with reached _ ?entry _ _=>assert(Here:reached YuV s Ywa entry)end.
{ eapply reached_trans;[exact Rb|];eapply reached_trans;[exact Rz|].
eapply reached_trans;[eapply reached_child;[constructor|apply seq_right_run;exact Gu]|exact Rc]. }
destruct(Yfg6 _ _ C Here)as(_&_&hash&_&_&Hash).
lazymatch type of Path with reached _ ?entry _ _=>eexists;exists b,rv,entry,hash end;split;[exact Ra|split;[reflexivity|split;[exact Run|split;[exact Frame|split;[exact Here|split;[exact Hash|exact Path]]]]]].
Qed.
End Qdzb.
Module Qdzc.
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
Import list.
Import pan_commonProps.
Import QbZ QFa QaE Qec QG Qas Qba Qbe Qaz QbVj QbUy QbUz QcKr Qbz.
Import QbVi QMm QbUv QbVH QbVJ QbVI Qh0 QT Qcu Qap Qcf Qbo Qzp QQ QbF Qac Qaq QJ Qab Qfz QN SiteTracker.
Import QcL3 Qao1 QQV QaM QnG Qbf Qkm QjJ QbUw QrM QCJ QSN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition gas_names f:=Ydz(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f.
Theorem part_flow {F}(h t:state 64 F)ev(P:state 64 F->Prop)r lower(A:mlstring->bool)mark q p0 s0 mid:mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall x y,mapped x ->YlR x y ->P x ->P y) -> (forall site f args x body ls rt v z,A f=true ->gas_names f=false ->lreach opcode h site x ->YJ site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->caller_path mark q mid p0 s0 ->contextual_prefix_check YFq mark A p0=true ->lreach opcode h p0 s0 ->P s0 ->P mid.
Proof.
intros M Ev Fr Frame Move Write Run Time Path Ck At Init.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q1 x L;exact(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu L))Ev). }
apply(Frame(Yj mid)mid eq_refl).
refine(Y70 opcode h P YFq mark A q mid p0 s0(proj1 M)_ _ Path Ck At(Frame s0(Yj s0)eq_refl Init)).
- intros q1 Check x z o L Body Normal Px.
assert(Flow:YaX o).
{ destruct o as[res|];[destruct res|];try exact Logic.I;try contradiction;destruct q1;cbn[YFq Qfz.Yqe]in Check;try discriminate Check;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;repeat match type of Body with context[match ?x with _=>_ end]=>destruct x end;discriminate. }
exact(Frame z(Yj z)eq_refl(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ L)) (YgJB h x z ev q1 o(proj1 M)(Active q1 x L)Fr Check L Body Flow)(Frame(Yj x)x eq_refl Px))).
- intros site x f args body ls rt L Call Check En z v Body Pre.
apply(Frame z(Yj z)eq_refl).
pose proof(Frame(Yj x)x eq_refl Pre)as Px.
pose proof(Y8 _ _ _ _ L)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Visit Call En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(gas_names f)eqn:Gas.
+exact(Move x z Mx(YU0 x z ev f args body ls rt _ Mx Fr(Active site x L)Gas En Body Logic.I)Px).
+exact(Write site f args x body ls rt v z Check Gas L Call Px En Body ltac:(lia)).
Qed.
Definition current_mark:=YvV(strlit "current").
Definition after_current:prog 64:=match YCa with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition tail_calls f:=arithmetic_reader 8 f||gas_names f.
Example current_checks:contextual_prefix_check YFq current_mark write_calls opcode=true/\ contextual_prefix_check YFq YgJl tail_calls after_current=true.
Proof. vm_compute;split;reflexivity. Qed.
Example current_shape:exists args,YCa=DecCall(strlit "current")(Comb[One;One;One;One])(strlit "get_storage")args after_current.
Proof. eexists;reflexivity. Qed.
Theorem tracked_current {F}(h t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first kb origin lower r site0 x0 args0:let I:=fun x=>YyG x bs pl rows n bo arr tx log builder msg fence first kb origin in mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=scratchStart ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->lreach opcode h site x ->YJ site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->lreach opcode h site0 x0 ->YJ site0(strlit "get_storage")args0 ->I x0.
Proof.
intros I M Ev Fr Kb Low Fit Room Order Gap After All Writers Init Run Time At Here.
destruct(YsW current_mark(strlit "get_storage")opcode YCa h x0 site0 args0 ltac:(vm_compute;reflexivity)At Here)as(mid&Path&Rest).
assert(E:x0=mid).
{ destruct current_shape as(cargs&Sh);rewrite Sh in Rest.
apply Yfy in Rest;destruct Rest as[[_ E]|(p&l&rr&w&z&_&_&_&_&Next)];[exact E|exfalso].
refine(Yjh _ _ _ _ _ _ _ Next Here);vm_compute;reflexivity. }
subst x0.
refine(part_flow h t ev I r lower write_calls current_mark YCa opcode h mid M Ev Fr _ _ _ Run Time Path(proj1 current_checks) (lr0 _ _)Init).
- intros x y E((Ix&prior&address&lo&items&OK&Rows) &Q).
split.
+split;[exact(Yek x y bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(Yc2 x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ltac:(destruct Order;lia)After E Rows).
+exact(Yi1y x y bs tx msg fence first origin(Ya0 x y bs tx msg fence first E)Q).
- intros x y _(G&D&B&W) (Rows&Q).
exact(Yi1z bs pl rows n bo arr tx log builder msg fence first kb origin x y Low Fit Order Gap After G D B(or_introl W)Rows Q).
- intros site f args x body ls rt v z Ok Gas Lex Call Pre En Body End.
assert(Cases:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage").
{ unfold write_calls,YXv in Ok;repeat rewrite orb_true_iff in Ok.
destruct Ok as[[X|B]|C];[now left|apply bool_decide_spec in B;right;now left|].
apply List.existsb_exists in C;destruct C as(nm&In&E);apply bool_decide_spec in E;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];[auto|auto|discriminate Gas|discriminate Gas]. }
destruct Cases as[Prefix|Other].
2:{ exact(Writers site f args x body ls rt v z Other Lex Call Pre En Body End). }
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu Lex))Ev)as Ex.
destruct(YHi h x z ev kb bs site f args body ls rt v M Kb Room ltac:(pose proof(w2n_lt log);lia)Lex Call Prefix En Body Ex(All site x Lex))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yi1z bs pl rows n bo arr tx log builder msg fence first kb origin x z Low Fit Order Gap After Gl D B _(proj1 Pre)(proj2 Pre)).
destruct Eff as[E|W];[left|now right].
intros a EndA;apply E;intro Bad;pose proof(Yul ev a Fr Bad);lia.
Qed.
Theorem write_from_current {F}(h y:state 64 F)ev site args:mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->lreach opcode h site y ->YJ site(strlit "set_storage")args ->exists cargs mid b ls rt v z,lreach opcode h YCa mid/\YJ YCa(strlit "get_storage")cargs/\ QJ.entry_call mid(strlit "get_storage")cargs b ls rt/\evaluate(b,set_locals ls(dec_clock mid))=(Some(panSem.Return v),z) /\ forall a,w2n a+8<=scratchStart ->memory y a=memory z a.
Proof.
intros M Ev Fr At Here.
destruct(YsW current_mark(strlit "set_storage")opcode YCa h y site args ltac:(vm_compute;reflexivity)At Here)as(mid&Path&Rest).
pose proof(YAH _ _ _ _ _ Path)as Lm.
destruct current_shape as(cargs&Sh).
pose proof Lm as Lm2;rewrite Sh in Lm2,Rest.
destruct(Qdk6.bind_inv opcode h _ _ _ _ _ mid site y Lm2 Rest)as[(-> &_)|(b&ls&rt&v&z&En&Run&_&_&L2&Later)].
{ destruct Here as[Bad _];discriminate Bad. }
exists cargs,mid,b,ls,rt,v,z;split;[exact Lm|split;[rewrite Sh;split;reflexivity|split;[exact En|split;[exact Run|]]]].
match type of Later with lreach _ ?w _ _=>set(u:=w)in*end.
destruct(YsW YgJl(strlit "set_storage")after_current YgJm u y site args ltac:(vm_compute;reflexivity)Later Here)as(last&Path2&Rest2).
assert(E:y=last).
{ unfold YgJm in Rest2.
apply YdW in Rest2;destruct Rest2 as[[->_]|[Branch|(w&_&Next)]].
- contradiction.
- destruct(QCJ.call_leaf _ _ _ _ _ Branch)as(_&Q);exact Q.
- exfalso;refine(Yjh _ _ _ _ _ _ _ Next Here);vm_compute;reflexivity. }
subst y.
destruct(evaluate(opcode,h))as[r t]eqn:Run0.
refine(part_flow h t ev(fun s=>forall a,w2n a+8<=scratchStart ->memory s a=memory z a)r 0 tail_calls YgJl YgJm after_current u last M Ev Fr _ _ _ Run0(N.le_0_l _)Path2(proj2 current_checks)L2(fun a _=>eq_refl)).
- intros x w E Q a Ha;rewrite(f_equal(@memory 64 _)E:memory w=memory x);exact(Q a Ha).
- intros x w _(_&_&_&W)Q a Ha;rewrite(W a Ha);exact(Q a Ha).
- intros site1 f args1 x body ls1 rt1 v1 z1 Ok Gas Lex _ Q En1 Body _ a Ha.
unfold tail_calls in Ok;rewrite Gas,orb_false_r in Ok.
destruct En1 as(vs&_&Lk&_);rewrite(Ydb _ _ _ _(proj1 M)Lex)in Lk.
pose proof(Yb3 8 f Ok vs body ls1 rt1 Lk(set_locals ls1(dec_clock x))z1 _(Ydb _ _ _ _(proj1 M)Lex)Body)as Eq.
rewrite(f_equal fst Eq:memory z1=memory x);exact(Q a Ha).
Qed.
End Qdzc.
Module Qdzd.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h Qa6f Qa6o QdMN QdjX QdaH QdbL.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition few_row:YbJ:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Import QdcF.
Definition rates:=few_row::grown_rows.
Definition leaf_price(p:prog 64):=walk lean_rate base_rows no_loops rates 200[]p.
Definition atom p:option outs:=match leaf_price p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Fixpoint choose(p:prog 64):option outs:=match p with|Seq a b=>lift2 YlJC(choose a) (choose b) |If _ a b=>option_map(Y2J(YA p)) (lift2 YlJB(choose a) (choose b)) |_=>atom p end.
Definition quote:=option_map worst(choose run_body).
Definition few_pre:=Eval vm_compute in match quote with Some n=>n|None=>0 end.
Print few_pre.
Lemma checked:quote=Some few_pre.
Proof. vm_cast_no_check(eq_refl(Some few_pre)). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)Yfd.
Definition pairs_funded:Prop:=blue_funded root start/\ forall s,reached root start Ylw s ->mapped s ->frame_values s.
Lemma atom_ok:List.Forall(Yb2 lean_rate root start)rates ->forall p o,atom p=Some o ->YFO lean_rate root start p o.
Proof.
intros Rows p o;unfold atom;destruct(leaf_price p)as[n|]eqn:Q;[|discriminate];intro E;injection E as<-.
assert(P:Ybt lean_rate root start p n).
{ intros s Re M H;refine(walk_ok lean_rate base_rows no_loops rates root start(base_hold root start Given) (no_loops_hold root start)Rows 200 p[]n s Q Re M H _).
intros x a u Bad;discriminate Bad. }
destruct(ends p)eqn:L;[exact(YlJI lean_rate root start p n L P)|exact(YlJH lean_rate root start p n P)].
Qed.
Lemma choose_ok:List.Forall(Yb2 lean_rate root start)rates ->forall p o,choose p=Some o ->YFO lean_rate root start p o.
Proof.
intro Rows;fix rec 1;intros p o Q;destruct p;try exact(atom_ok Rows _ _ Q);cbn[choose]in Q.
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJJ lean_rate _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJN lean_rate _ _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
Qed.
Theorem few_precompile_paid:pairs_funded ->Ybt lean_rate root start run_body few_pre.
Proof.
intros[B V];pose proof checked as Q;unfold quote in Q;destruct(choose run_body)as[o|]eqn:E;[|discriminate Q].
injection Q as Q;rewrite<-Q;refine(YlJG lean_rate root start _ _(choose_ok(List.Forall_cons _ _(grown_hold root start Given B))_ _ E)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yyv lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End Qdzd.
Module Qdze.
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
Import Qgr Qay Qao QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qao Qay Qa7 Qum QbM Qab.
Import QIH QIN.
Import QAX Qdjb Qds Qfo Qcg QF2 QdjX QpU Qdjc.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QN Qbn QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qbn Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg.
Import QGP QeW QKA QdjX Qdjh Qdjb.
Import Qdjc QKB Qt1 Qhc QmY.
Import Base.
Import Qbn Qao QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds Qbn QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP Qdjm.
Import QiA Qdjm QdjX.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition count_new:N:=Eval vm_compute in QdXz.count_steps QrN.YgD.
Definition item_new:N:=Eval vm_compute in QdYZ.item_cost.
Definition fully_new:N:=Eval vm_compute in QdYZ.decode_cost.
Definition lookup_new:N:=Eval vm_compute in Q23.trie_lookup_price.
  Definition leaf_new:N:=QdYY.leaf_steps.
Lemma leaf_new_price F:@Yb1 F YA(Yh guestFn_ws_account_leaf)leaf_new.
Proof. exact(QdYY.YRQ F). Qed.
Definition decoder_rows:=[(strlit "ws_account_leaf",leaf_new);(strlit "trie_lookup",lookup_new);(strlit "rlp_list_count",count_new);(strlit "rlp_item",item_new);(strlit "rlp_decode_fully",fully_new)].
Definition more_extras:=List.app extras decoder_rows.
Definition exit_given:=List.app more_extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
  Definition fast_fee_of:=match grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:YdF(grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:YbJ:=(strlit "ws_get_account_optional",([top],fast_fee)).
Eval vm_compute in(leaf_new,fast_fee).
Section Rows.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma decoder_given:List.Forall(YaW root start)decoder_rows.
Proof.
unfold decoder_rows;repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- refine(YdK root start "ws_account_leaf" _ leaf_new _(Ydr _ _ _ _(leaf_new_price F)));vm_compute;reflexivity.
- refine(YdK root start "trie_lookup" _ lookup_new _(Ydr _ _ _ _(Q23.trie_lookup_work F)));vm_compute;reflexivity.
- refine(YdK root start "rlp_list_count" _ count_new _(Ydr _ _ _ _(QdYZ.count_price F)));vm_compute;reflexivity.
- refine(YdK root start "rlp_item" _ item_new _(Ydr _ _ _ _(QdYZ.item_price F)));vm_compute;reflexivity.
- refine(YdK root start "rlp_decode_fully" _ fully_new _(Ydr _ _ _ _(QdYZ.decode_price F)));vm_compute;reflexivity.
Qed.
Lemma more_given:List.Forall(YaW root start)extras ->List.Forall(YaW root start)more_extras.
Proof. intro G;unfold more_extras;apply List.Forall_app;split;[exact G|exact decoder_given]. Qed.
Hypothesis Given:List.Forall(YaW root start)more_extras.
Lemma ws_holds:Yb2 lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start)100%nat _[]_ s(YdT _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
End Rows.
End Qdze.
Module Qdzf.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum Qbc QbM Qab.
Import QIm QtH Qsp.
Import Qds Qfo Qcg QBL QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qay.
Import QJ Qbc FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import Qsp QFv QGP QeW Qff QtH QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP Qdjm.
Import QiA QlQ QyD Qdjm.
Import QdjX Qdzd Qdze.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition later_names:=List.filter(fun a=>negb(Ydc(fst a) (strlit "decode_witness_to_mpt")))late_names.
Definition to_row:YbJ:=(Qdjn.to_name,([top;top],Qdjn.to_fee)).
Definition few_paid T X:=Yel lean_rate T X 200 late_names(ws_row::Yel lean_rate T X 200 tab_names[Ydy few_pre;decode_row]).
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Lemma few_paid_hold:List.Forall(Yb2 lean_rate root start) (few_paid(op_rows more_extras)op_loops).
Proof.
unfold few_paid;apply Yla;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact(ws_holds root start Given)|]].
apply Yla;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact(decode_holds root start Hot)|constructor]]].
Qed.
End Paid.
Definition low_base T X P:=fold_live lean_rate T X P 200 later_names(to_row::ws_row::YfW lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition low_mid T X P:=fold_live lean_rate T X P 200 YEG(low_base T X P).
Definition low_high T X P:=fold_live lean_rate T X P 200 Yyi(low_mid T X P).
Definition low_exit T X P:=fold_live lean_rate T X P 200 YE2(low_base T X P).
Definition low_arm T X P R a:=lwalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Lemma low_base_hold P:List.Forall(YaW root start)P ->List.Forall(Ybs lean_rate root start) (low_base(op_rows P)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof(few_paid_hold root start Given Pre Hot)as Q.
unfold low_base;apply fold_live_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(Qdjn.decode_alive root start Hot)|constructor;[exact(YyR _ _ _ _(ws_holds root start Given))|]]].
apply YG9;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(YyR _ _ _)Q).
Qed.
Lemma low_mid_hold:List.Forall(Ybs lean_rate root start) (low_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_base_hold more_extras Given)]. Qed.
Lemma low_high_hold:List.Forall(Ybs lean_rate root start) (low_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_high;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact low_mid_hold]. Qed.
End Alive.
End Qdzf.
Module Qdzg.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qcz Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qcz Qds Qfo Qcg QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcz Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcz Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdzd Qdze.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdzf QlM QnC QM3.
  Local Abbreviation setb:=(Yh guestFn_htab_set).
Definition set_only_row:YbJ:=(strlit "htab_set",([top;top;top],YmN)).
Definition set_plan:list(mlstring*list rng):=[(strlit "get_code",[top;top]);(strlit "warm_address",[top])].
Definition set_table T X P:=fold_live lean_rate T X P 200 set_plan(set_only_row::low_high T X P).
Definition fee_or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition set_fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in(fee_or_zero(Qhf.Ybh R(strlit "get_code") [top;top]),fee_or_zero(Qhf.Ybh R(strlit "warm_address") [top]), (fee_or_zero(Qhf.Ybh(low_high T X P) (strlit "get_code") [top;top]),fee_or_zero(Qhf.Ybh(low_high T X P) (strlit "warm_address") [top])))).
Print set_fees.
Definition set_rows:list YbJ:=Eval vm_compute in[(strlit "get_code",([top;top],fst(fst set_fees)));(strlit "warm_address",([top],snd(fst set_fees)))].
Definition same_rngs(a b:list rng):bool:=Nat.eqb(List.length a) (List.length b) &&List.forallb(fun p:rng*rng=>(fst(fst p)=?fst(snd p)) &&(snd(fst p)=?snd(snd p))) (List.combine a b).
Definition row_in(R:list YbJ) (r:YbJ):bool:=List.existsb(fun a:YbJ=>Ydc(fst a) (fst r) &&(same_rngs(fst(snd a)) (fst(snd r)) &&(snd(snd a)=?snd(snd r))))R.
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
destruct(Yc8 g f)as[->|];[|discriminate E1];apply same_rngs_eq in E2;apply N.eqb_eq in E3;subst;exact I.
Qed.
Lemma set_checked:(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in List.forallb(row_in R)set_rows)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma set_row_holds:(forall u,reached root start setb u ->QTD.set_ok u) ->Ybs lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp&r&Rd).
refine(YkbU lean_rate s hp r _ ltac:(vm_compute;discriminate)Rd H _).
rewrite Lo;reflexivity.
Qed.
Lemma set_table_hold:(forall u,reached root start setb u ->QTD.set_ok u) ->List.Forall(Ybs lean_rate root start) (set_table T op_loops P).
Proof.
intro Ok;unfold set_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(set_row_holds Ok)|exact(low_high_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem set_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers) ->Q7c.YkI root start ->List.Forall(Ybs lean_rate root start)set_rows.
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
- intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
Qed.
End Qdzg.
Module Qdzh.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QBL QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdzd Qdze.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdzf QM3 QlM QgD.
Import Qdzg.
  Definition gao:=strlit "get_account_optional".
Definition call_names:list mlstring:=List.map strlit["get_account";"is_account_alive";"ext_code_of";"calculate_delegation_cost";"increment_nonce";"move_ether";"frame_prologue";"frame_start";"start_child";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfbalance";"op_selfdestruct"].
Definition op_names:list mlstring:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfbalance";"op_selfdestruct"].
Definition call_plan:=Eval vm_compute in List.filter(fun a:mlstring*list rng=>List.existsb(Ydc(fst a))call_names) (List.app later_names(List.app YEG Yyi)).
Definition read_rows T X P:=fold_live lean_rate T X P 200[(strlit "htab_get",[top;top])] (low_high T X P).
Definition or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition read_fees T X P R:=(or_zero(Qhf.Ybh R(strlit "htab_get") [top;top]),or_zero(lwalk lean_rate T X P R 200[]YU8),or_zero(lwalk lean_rate T X P R 200[]YtQ),or_zero(lwalk lean_rate T X P R 200[]YeZ),or_zero(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))).
Definition fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in read_fees T X P(read_rows T X P)).
Definition get_fee:=Eval vm_compute in fst(fst(fst(fst fees))).
Definition zero_fee:=Eval vm_compute in snd(fst(fst(fst fees))).
Definition test_fee:=Eval vm_compute in snd(fst(fst fees)).
Definition witness_fee:=Eval vm_compute in snd(fst fees).
Definition back_fee:=Eval vm_compute in snd fees.
Lemma fees_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_rows T X P in YdF(Qhf.Ybh R(strlit "htab_get") [top;top])get_fee&&(YdF(lwalk lean_rate T X P R 200[]YU8)zero_fee&&(YdF(lwalk lean_rate T X P R 200[]YtQ)test_fee&& (YdF(lwalk lean_rate T X P R 200[]YeZ)witness_fee&&YdF(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))back_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma five a b c d e:a&&(b&&(c&&(d&&e)))=true ->a=true/\b=true/\c=true/\d=true/\e=true.
Proof. destruct a,b,c,d,e;cbn;intro H;try discriminate H;auto 6. Qed.
Definition ready_fee:N:=Eval vm_compute in Yl6 zero_fee test_fee witness_fee back_fee.
Lemma ready_fee_is:Yl6 zero_fee test_fee witness_fee back_fee=ready_fee.
Proof. vm_compute;reflexivity. Qed.
Print ready_fee.
Definition call_table T X P:=fold_live lean_rate T X P 200 call_plan((gao,([top],ready_fee))::read_rows T X P).
Definition set_ops:list mlstring:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall"].
Definition set_call_table T X P:=fold_live lean_rate T X P 200 call_plan(List.app set_rows((gao,([top],ready_fee))::read_rows T X P)).
Definition plain_fee(R:list YbJ)f:N:=or_zero(Qhf.Ybh R f[]).
Definition call_rows:list YbJ:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=call_table T X P in let Q:=set_call_table T X P in List.map(fun f=>(f,([],plain_fee(if List.existsb(Ydc f)set_ops then Q else R)f)))op_names).
Print call_rows.
Definition has_row(R:list YbJ)f n:bool:=List.existsb(fun a:YbJ=>Ydc(fst a)f&&(match fst(snd a)with[]=>true|_=>false end&&(snd(snd a)=?n)))R.
Lemma has_row_in R f n:has_row R f n=true ->List.In(f,([],n))R.
Proof.
intro H;apply List.existsb_exists in H as([g[l m]] &I&E);cbn[fst snd]in E.
apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3].
destruct(Yc8 g f)as[->|];[|discriminate E1];destruct l;[|discriminate E2];apply N.eqb_eq in E3;subst m;exact I.
Qed.
Lemma call_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=call_table T X P in let Q:=set_call_table T X P in List.forallb(fun a:YbJ=>List.existsb(Ydc(fst a))op_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row(if List.existsb(Ydc(fst a))set_ops then Q else R) (fst a) (snd(snd a))))call_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid set_rows Yl6 ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma read_rows_hold:List.Forall(Ybs lean_rate root start) (read_rows T op_loops P).
Proof. unfold read_rows;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_high_hold root start Given Pre Hot)]. Qed.
Lemma account_row:Yod root start ->Ybs lean_rate root start(gao,([top],ready_fee)).
Proof.
intros Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&K).
destruct(five _ _ _ _ _ fees_checked)as(Q1&Q2&Q3&Q4&Q5).
rewrite<-ready_fee_is.
exact(account_alive lean_rate ltac:(vm_compute;discriminate)root start bs pl rows n bo arr tx log builder msg fence first key T op_loops P(read_rows T op_loops P) (op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot)read_rows_hold zero_fee(YdT _ _ Q2)test_fee witness_fee back_fee(YdT _ _ Q3) (YdT _ _ Q4) (YdT _ _ Q5)s K At M H).
Qed.
Lemma call_table_hold:Yod root start ->List.Forall(Ybs lean_rate root start) (call_table T op_loops P).
Proof.
intro Rd;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(account_row Rd)|exact read_rows_hold].
Qed.
End Under.
End Qdzh.
Module Qdzi.
Import List Bool.
Import Base Classical.
Import words.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QJ QN QT QrN Qhf QiA QlQ.
Import Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition decode_row:YbJ:=(strlit "decode_account_from_leaf", ([(0,2^64-1);(0,2^64-1);(0,2^64-1)],Qdhi.leaf_cost)).
Lemma decode_alive {F} C root(start:state 64 F):Ybs C root start decode_row.
Proof.
intros ps body sh D s vs At M H Loc Sh Rg;unfold decode_row in D|-*;cbn[fst snd]in D|-*.
assert(Dg:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)], (Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
refine(YoA C s(Yh guestFn_decode_account_from_leaf)Qdhi.leaf_cost ltac:(vm_compute;reflexivity)M H _).
intros r t k;exact(Qdhi.account_price s r t k M).
Qed.
End Qdzi.
Module Qdzj.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem Qak.
Import Qfl Qj2 Qyl QaP QbM QY.
Import Qcz QJ QY QvJ Qff.
Import QjS Qjq QeC FrameIterationWork.
Import QAt Qhf Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum QbM Qab.
Import QhT QU QIm Qsp.
Import Qcz Qds Qfo Qcg QEz QF2 Qnv Qxq QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QaS QJ QY QeQ Qao Qg2 QaP Qm0 Qag Qcz Qme Qav.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ QY Qav Qag QaS.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker Qae.
Import Basic.
Import Qak Qem QeN Qso Qwq QsZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QAa QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QY QN QEG QE7 QGh QaH Qao Qay.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl QDN Qa2 QFR QGU QHQ QjS Qjq QDA Qdx Qcz Qcg Qff QHI QIO QrP QsJ.
Import QrP QsJ Qnv QhT Qsp QGP QKa QeW Qak Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP Qdjm.
Import QiA QlQ QyD Qdjm.
Import QdjX Qdzd Qdze Qdzf QM3 QlM QgD.
Import Qdzg.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab QKp Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qae Qak Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QdbE Qan Qae QQ.
Import Parameters.
Import HostMemory.
Import Qc7 Qas QT QU QQ Qkt QJ QgY Qab Qnu QN QaT QaJ Qat QiA QlQ QpZ Qae QM3 QRV QVC QyD QnC Qhf QeC QdH Qak Qvg.
Import QcK Qav QSs Qoj QAM Qut QaD Qau Qag QlM Qdzh QJe QdbE QdbF QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work lwalk fold_live.
  Local Abbreviation code:=panSem.code.
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Definition leaf_name:=strlit "ws_account_leaf".
Definition witness_new T X P:=fold_live lean_rate T X P 200[(strlit "ws_get_account_optional",[top])] (Qdzi.decode_row::(leaf_name,([top],leaf_price))::read_rows T X P).
Definition slab_fee:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in or_zero(lwalk lean_rate T X P(witness_new T X P)200[]YeZ)).
Lemma slab_fee_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in YdF(lwalk lean_rate T X P(witness_new T X P)200[]YeZ)slab_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Definition start_step(l:list funname):list funname:=List.map fst(List.filter(fun it=>negb(List.forallb(fun k=>keeps_key k(fun f=>negb(in_list l f))(fst(snd(snd it))))YiO))(functions guestAst)).
Definition start_writers:list funname:=Eval vm_compute in Nat.iter 12 start_step[].
Print start_writers.
Definition past_start(f:funname):bool:=negb(in_list start_writers f).
Lemma pins_closed:List.forallb(fun k=>List.forallb(entry_ok k past_start)(functions guestAst))YiO=true.
Proof. vm_compute;reflexivity. Qed.
Lemma keys_run {F} (p:prog 64) (x y:state 64 F)r:code x=Yi ->List.forallb(fun k=>keeps_key k past_start p)YiO=true ->evaluate(p,x)=(r,y) ->forall k,List.In k YiO ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Proof.
intros Cx Ok E k I;pose proof(proj1(List.forallb_forall _ _)Ok k I)as Kp.
exact(Yao k past_start(proj1(List.forallb_forall _ _)pins_closed k I)(p,x)Cx Kp _ _ E).
Qed.
  Definition leaf_mark(p:prog 64):bool:=Yj2 p leafb.
Definition leaf_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[leaf_name].
Definition leaf_safe f:=negb(in_list leaf_users f).
Lemma leaf_closed:forallb(YaD leaf_mark leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition ask_body:prog 64:=Yh guestFn_ws_get_account_optional.
Definition ask_rest:prog 64:=match ask_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma ask_shape:ask_body=DecCall(strlit "leaf")(Comb[One;One;One])leaf_name[Var Local(strlit "addr")]ask_rest/\ excludes_site leaf_mark leaf_safe ask_rest=true/\leaf_mark ask_body=false/\leaf_mark YeZ=false/\ excludes_site leaf_mark leaf_safe(panLang.Return(Var Local(strlit "a")))=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma leaf_root:forallb(YaD leaf_mark(in_list(YjQ leafb)))(functions guestAst)=true/\ forallb(excludes_site leaf_mark(in_list(YjQ leafb)))(YBP leafb)=true/\forallb(in_list(YjQ leafb))(ep_callees leafb)=true/\leaf_mark leafb=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma marks_keep:List.forallb(fun k=>keeps_key k past_start(mark_at "ts" 8))YiO=true/\ List.forallb(fun k=>keeps_key k past_start(Yh guestFn_record_pre_state_read))YiO=true.
Proof. split;vm_compute;reflexivity. Qed.
Section Read.
Context {F:Type}.
Local Abbreviation C:=lean_rate.
Lemma Rate:12<=C.
Proof. vm_compute;discriminate. Qed.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first key:word 64.
Local Abbreviation marks:=(@QlM.marks F bs pl rows n bo arr tx log builder msg fence first key).
Local Abbreviation get_fee:=QdUs.get_60.
Variables ws child nib:word 64.
Variable kinds:word 64 ->trie_block_kind.
Variable live:word 64 ->Prop.
Local Abbreviation slab:=(fun x:state 64 F=>slab_forest x ws bs child nib kinds live).
Variables(root:prog 64)(start:state 64 F).
Lemma get_frame_passes i sh d q b(s:state 64 F):marks i s ->reached root start(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)s ->mapped s ->has_heap s -> (forall en,marks i en ->Yj en=Yj s ->reached root start q en ->mapped en ->has_heap en ->Ycl C en q b) ->Ycl C s(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)(YA(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)+(get_fee+b)).
Proof.
intros K At M H Q;apply YuU;[exact M| |].
- intros body ls rt(vs&Args&L&_).
destruct(YlI4 bs pl rows n bo arr tx log builder msg fence first d s(proj1 K))as(hp&row&Ptr&Lim&Slot&Ready).
assert(G:FLOOKUP(globals s)(strlit(YTB d))=Some(ValWord(YSm bs tx d)))by(destruct(YUe bs pl rows n bo arr tx log builder msg fence first key i s K);destruct d;assumption).
pose proof(YZf s(strlit(YTB d)) (YSm bs tx d)16 _ G Slot)as Loaded.
pose proof(proj2(proj2 K))as A;unfold Yoa in Args;cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yj en=Yj s)by reflexivity.
refine(QdUs.YP1 C en hp row _ H).
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(Yv5 s en hp row E Ready).
- intros en Cr Me He Keep;assert(Fr:Yj en=Yj s).
2:{ refine(Q en(marks_frame bs pl rows n bo arr tx log builder msg fence first key i s en K Fr _)Fr(reached_child _ _ _ _ _ _ At Cr)Me He).
unfold Ya;rewrite Keep by discriminate;exact(proj2(proj2 K)). }
inversion Cr;subst;[reflexivity|].
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
match goal with E:evaluate(Yh guestFn_htab_get,?st)=(Some(panSem.Return ?v),?u) |-_=>exact(Ysl st u v(proj1 M)E)end.
Qed.
  Lemma region_low(x:state 64 F)a:Yak x bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n ws ->w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88) /\YD(n2w 88)(w2n bs+80-88)a.
Proof.
intros _ Low L U;split;[left;left;right;right;right;right;right;split;reflexivity|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Low;lia.
Qed.
Lemma slab_frame(x y:state 64 F):slab x ->Yj y=Yj x ->slab y.
Proof.
intros S E;refine(slab_move x y _ _ _ _ _ _ S(fun k _=>f_equal(fun st:state 64 F=>FLOOKUP(globals st)k)E)(fun a _ _=>f_equal(fun st:state 64 F=>memory st a)E)).
Qed.
Lemma kept_slab(x y:state 64 F):globals y=globals x \/(forall k,List.In k YiO ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->Yak x bs pl rows n bo arr tx log builder msg fence first -> (forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory y a=memory x a) ->slab x ->slab y.
Proof.
intros G Tb Keep Sl;pose proof Sl as(_&_&_&_&_&_&_&_&_&_&Fr&_).
refine(slab_move x y _ _ _ _ _ _ Sl _ _).
- destruct G as[G|G];[intros k _;now rewrite G|exact G].
- intros a L U;destruct(region_low x a Tb Fr L U)as(R&Cell);exact(Keep _ _ a R Cell).
Qed.
Lemma transaction_slab(x y:state 64 F):Yak x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->Ya x(strlit "addr")key ->evaluate(mark_at "ts" 8,x)=(None,y) ->slab x ->slab y.
Proof.
intros Tb M A E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj1 marks_keep)E))Tb _ Sl).
exact(Y51 x y bs tx msg fence first _(Build_record_table 8 20 24 32)"addr" key Tb(or_introl eq_refl)M A E).
Qed.
Lemma block_slab(x y:state 64 F)rv:Yak x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return rv),y) ->slab x ->slab y.
Proof.
intros Tb M E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj2 marks_keep)E))Tb _ Sl).
exact(YfYm x y bs tx msg fence first _ rv Tb M E).
Qed.
Local Abbreviation deep:=(fun x:state 64 F=>YaJ(w2n bs)(globals x)).
Lemma one_shot f body0(s:state 64 F)body ls rt:FLOOKUP Yi f=Some([(strlit "addr",One)],body0) ->mapped s ->Ya s(strlit "addr")key ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=fst body0/\Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof. exact(one_argument key f body0 s body ls rt). Qed.
Lemma leaf_entry(u s:state 64 F):mapped u ->Ya u(strlit "addr")key ->reached YeZ u leafb s ->Yj s=Yj u/\Ya s(strlit "addr")key.
Proof.
intros M A At;destruct ask_shape as(Sh&Ex1&N1&N2&Ex2);destruct leaf_root as(L1&L2&L3&L4).
destruct(QhE.step_call _ _ _ _ _ _ leaf_mark leafb s N2 L4 At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Cm.
pose proof(Qav.YaR _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals u)m))=Yi)Ex2 In)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot(strlit "ws_get_account_optional") (ask_body,One)u b ls rt ltac:(vm_compute;reflexivity)M A En)as(-> &Ax);cbn[fst]in In.
set(x:=set_locals ls(dec_clock u))in*.
assert(Mx:mapped x)by exact M.
rewrite Sh in In,N1.
destruct(QhE.step_call _ _ _ _ _ _ leaf_mark leafb s N1 L4 In)as[(b&l1&r1&En1&In1)|(b&l1&r1&val&m&En1&Run&_&_&In1)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mx))as Cm.
pose proof(Qav.YaR _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals x)m))=Yi)Ex1 In1)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot leaf_name(leafb,Comb[One;One;One])x b l1 r1 ltac:(vm_compute;reflexivity)Mx Ax En1)as(-> &Ay);cbn[fst]in In1.
destruct(YmM(YjQ leafb)leafb _ leafb s L1 L2 L3(proj1 Mx:code(set_locals l1(dec_clock x))=Yi)In1 L4)as(_& ->).
split;[reflexivity|exact Ay].
Qed.
Lemma leaf_row(u:state 64 F):mapped u ->Ya u(strlit "addr")key ->slab u ->deep u ->Ybs C YeZ u(leaf_name,([top],leaf_price)).
Proof.
intros M A Sl(hp&Hp&Lo&Hi)ps body sh D s vs At Ms Hs _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi leaf_name=Some([(strlit "addr",One)],(leafb,Comb[One;One;One])))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(leaf_entry u s M A At)as(Fr&As).
refine(YoA C s leafb leaf_price ltac:(vm_compute;reflexivity)Ms Hs _).
refine(leaf_forest_work s ws bs child nib kinds live hp key Ms(slab_frame u s Sl Fr)As _ Lo Hi).
unfold Yn;rewrite(f_equal(fun st:state 64 F=>FLOOKUP(globals st)(strlit "heap_ptr"))Fr:FLOOKUP(globals s)(strlit "heap_ptr")=_);exact Hp.
Qed.
Lemma record_step(en u:state 64 F)i:marks i en ->mapped en ->slab en ->evaluate(record_call,en)=(None,u) ->slab u/\deep u/\Ya u(strlit "addr")key.
Proof.
intros(Tb&Ph&A)M Sl E.
pose proof Tb as(hp&_&_&_&H&_&Lim&B1&B2&B3&B4&B5&_).
destruct(Qjy.call_none _ _ _ _ E)as(b&ls&rt&v&z&En&Run& ->).
destruct(one_shot(strlit "record_pre_state_read") (record_body,One)en b ls rt ltac:(vm_compute;reflexivity)M A En)as(Eb&_);cbn[fst]in Eb;subst b.
split;[|split;[|exact A]].
- refine(slab_frame z(set_locals(locals en)z)_ eq_refl).
refine(block_slab(set_locals ls(dec_clock en))z v _ M Run(slab_frame en _ Sl eq_refl)).
exact(Ycu en(set_locals ls(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tb).
- refine(YGM record_call en _(w2n bs)None(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)_ E I).
exists hp;split;[exact H|lia].
Qed.
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation X:=op_loops.
Local Abbreviation P:=(few_paid T X).
Local Abbreviation R:=(read_rows T X P).
Lemma witness_alive(u:state 64 F):reached root start YeZ u ->mapped u ->has_heap u ->slab u ->deep u ->Ya u(strlit "addr")key ->Ycl C u YeZ slab_fee.
Proof.
intros At M H Sl De A.
assert(G2:List.Forall(YaW YeZ u)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Yb2 lean_rate YeZ u(Ydy few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:YcM QdYL.witness_rate YeZ u(Qff.Ybh Qdhu.hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
pose proof(op_rows_hold YeZ u more_extras G2)as Ts.
pose proof(few_paid_hold YeZ u G2 P2 H2)as Ps.
refine(walk_alive C YeZ u T X P(witness_new T X P)Ts(op_loops_hold YeZ u)Ps _ YeZ slab_fee u(YdT _ _ slab_fee_checked) (reached_root _ _)M H).
unfold witness_new;apply fold_live_ok;[exact Ts|apply op_loops_hold|exact Ps|constructor;[apply Qdzi.decode_alive|];constructor;[exact(leaf_row u M A Sl De)|exact(read_rows_hold YeZ u G2 P2 H2)]].
Qed.
Lemma slab_lookup i d q b(s:state 64 F):marks(Some i)s ->slab s ->reached root start(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d) (Seq YtQ q)))s ->mapped s ->has_heap s -> (forall en,marks(after i)en ->slab en ->reached root start q en ->mapped en ->has_heap en ->Ycl C en q b) ->Ycl C s(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d) (Seq YtQ q))) (1+(mark_fee+(YA(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d)panLang.Skip)+(get_fee+(1+(test_fee+b)))))).
Proof.
intros K Sl At M H Q;destruct(five _ _ _ _ _ fees_checked)as(_&_&Q3&_&_).
apply YiA;[exact(YlI7 C Rate bs pl rows n bo arr tx log builder msg fence first key _ s K M H)|].
intros u E Hu;pose proof(YlI6 C Rate bs pl rows n bo arr tx log builder msg fence first key i s u K M E)as Ku;pose proof(YI _ _ _ _ E M)as Mu.
pose proof(transaction_slab s u(proj1 K)M(proj2(proj2 K))E Sl)as Su.
refine(get_frame_passes(after i)pair_shape d(Seq YtQ q)_ u Ku(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Mu Hu _).
intros en Ke Fr Ae Me He;apply YiA.
{ exact(walk_alive C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ en(YdT _ _ Q3) (reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros v Ev Hv;destruct read_shapes as(_&_&_&_&e&r&Sh);rewrite Sh in Ev;pose proof(skip_none e r en v Ev)as ->.
rewrite<-Sh in Ev;exact(Q en Ke(slab_frame u en Su Fr) (reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ Ev))Me He).
Qed.
Lemma pre_state_slab(s:state 64 F):marks(Some false)s ->slab s ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->mapped s ->has_heap s ->Ycl C s(Yh guestFn_get_pre_state_account_optional)(pre_fee zero_fee test_fee slab_fee).
Proof.
destruct read_shapes as(<- &_&Rg&_);intros K Sl At M H;unfold pre_program,pre_fee in*;rewrite Rg in*.
refine(slab_lookup false false(Seq record_call YeZ)_ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_&Q2&_&_&_);apply YiA.
{ exact(YlI8 C Rate root start bs pl rows n bo arr tx log builder msg fence first key T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_(YdT _ _ Q2)None en Ke(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros u E Hu;destruct(record_step en u None Ke Me Se E)as(Su&Du&Au).
exact(witness_alive u(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ E))(YI _ _ _ _ E Me)Hu Su Du Au).
Qed.
Theorem account_slab(s:state 64 F):marks(Some true)s ->slab s ->reached root start(Yh guestFn_get_account_optional)s ->mapped s ->has_heap s ->Ycl C s(Yh guestFn_get_account_optional)(Yl6 zero_fee test_fee slab_fee back_fee).
Proof.
destruct read_shapes as(_& <- &_&Rg&_);intros K Sl At M H;unfold YlIB,Yl6 in*;rewrite Rg in*.
refine(slab_lookup true true YlIA _ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_&_&_&_&Q5);apply YuU;[exact Me| |].
- intros body ls rt Enter.
destruct(one_shot(strlit "get_pre_state_account_optional") (Yh guestFn_get_pre_state_account_optional,One)en body ls rt ltac:(vm_compute;reflexivity)Me(proj2(proj2 Ke))Enter)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ Ae(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;cbn[fst]in Eb;subst body.
exact(pre_state_slab _(marks_frame bs pl rows n bo arr tx log builder msg fence first key(Some false)en(set_locals ls(dec_clock en))Ke eq_refl A) (slab_frame en _ Se eq_refl)Rb Me He).
- intros z Cr Mz Hz _;exact(walk_alive C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ z(YdT _ _ Q5) (reached_child _ _ _ _ _ _ Ae Cr)Mz Hz).
Qed.
End Read.
  Definition slab_read {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live,marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e/\slab_forest e ws bs child nib kinds live.
Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Definition slab_reads {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->slab_read e.
Lemma slab_reads_ready {F} root(s:state 64 F):slab_reads root s ->Yod root s.
Proof. intros R e At;destruct(R e At)as(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&key&ws&c&nib&ki&li&K&_);exact(ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ b(ex_intro _ msg(ex_intro _ fe(ex_intro _ fi(ex_intro _ key K))))))))))))). Qed.
Definition slab_account_fee:N:=Eval vm_compute in Yl6 zero_fee test_fee slab_fee back_fee.
Lemma slab_account_fee_is:Yl6 zero_fee test_fee slab_fee back_fee=slab_account_fee.
Proof. vm_compute;reflexivity. Qed.
Print slab_fee. Print ready_fee. Print slab_account_fee.
Theorem slab_account_row {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers) ->slab_reads root start ->Ybs lean_rate root start(gao,([top],slab_account_fee)).
Proof.
intros Given Pre Hot Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&ws&child&nib&kinds&live&K&Sl).
rewrite<-slab_account_fee_is.
exact(account_slab bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live root start Given Pre Hot s K Sl At M H).
Qed.
End Qdzj.
Module Qdzk.
Import byte.
Import Qll QDe QpG QpI Qdx Qav QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QT QJj Qan Qap QmG QJ Qab QN QG Qad QFj QH8 QcK Qxd Qaq QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QuF QJC QJu Qf1 QAM Qav QlM Q76 Qoj QhE Qsz QgD.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import Ast.
Import Qbe QT Qap QN Qa7 Qum QbM Qab.
Import Qcz Qds Qfo Qcg QF2 QdjX QpU Qdjc.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qad Qm0 Qcz Qav.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import words alignment.
Import QaP QeQ QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcz Qcg Qvu QJ Qav.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker Qad.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qaq Qdx Qcz Qcg.
Import QGP QeW QKA QdjX.
Import Qdjc QKB Qt1 QlU Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QlU QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import Qdjl.
Import QT3 QUT QWv QWP.
Import QiA.
Import QdjX QM3 QlM QgD.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj QlU QcB Qc1 Qbe.
Import Qad QbIt Qbe QAT Q23 QdYX QJe QdbE Qan QcB.
Import Parameters.
Import HostMemory.
Import Qas QT QJ Qab Qnu QN QaT Qat QiA QM3 QVC QnC Qhf QeC Qad QdH.
Import QcK Qav Qoj QAM QlM Qut Qdzj QJe QdbE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation code:=panSem.code.
Local Abbreviation optional:=(Yh guestFn_get_account_optional).
  Definition slab_seen {F}(e:state 64 F):Prop:=exists bs ws child nib kinds live,FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\slab_forest e ws bs child nib kinds live.
Definition sees_slab {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->slab_seen e.
Theorem both_reads {F} root(s:state 64 F):Yod root s ->sees_slab root s ->slab_reads root s.
Proof.
intros R Sl e At;destruct(R e At)as(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&key&K).
destruct(Sl e At)as(bs' &ws&c&nib&ki&li&G&Fo).
destruct(YUe bs pl rows n bo arr tx log b msg fe fi key(Some true)e K)as(G0&_);rewrite G0 in G;injection G as<-.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi,key,ws,c,nib,ki,li;exact(conj K Fo).
Qed.
Lemma seen_move {F}(x y:state 64 F)bs ws child nib kinds live:FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) ->slab_forest x ws bs child nib kinds live -> (forall k,List.In k(strlit "bs"::YiO) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->slab_seen y.
Proof.
intros G Fo K Me;exists bs,ws,child,nib,kinds,live;split;[rewrite K by(left;reflexivity);exact G|].
exact(slab_move x y ws bs child nib kinds live Fo(fun k I=>K k(or_intror I))Me).
Qed.
Lemma seen_frame {F}(x y:state 64 F):slab_seen x ->Yj y=Yj x ->slab_seen y.
Proof.
intros(bs&ws&c&nib&ki&li&G&Fo)E;refine(seen_move x y bs ws c nib ki li G Fo _ _).
- intros k _;exact(f_equal(fun st:state 64 F=>FLOOKUP(globals st)k)E).
- intros a _ _;exact(f_equal(fun st:state 64 F=>memory st a)E).
Qed.
  Import Qde8.
Theorem placed_slab start(e:state 64 HostMemory.HostMemory)ws bs nib:YoD start e ->FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals e)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals e)YaF=Some(ValWord nib) ->Yb5 e YcZ YcY YG ->w2n YG<=w2n ws ->w2n nib+64<=w2n ws ->w2n bs<=w2n Yy ->slab_seen e.
Proof.
intros(w1&b1&tab&child&kinds&live&W1&B1&_&Room&End&_&_& (_&Ch&_&Graph&Lc&Fit&Sep&Edge))G W N0 K Fr Nw Lim.
rewrite W in W1;injection W1 as<-;rewrite G in B1;injection B1 as<-.
exists bs,ws,child,nib,kinds,live;split;[exact G|].
refine(conj W(conj N0(conj K(conj Ch(conj Graph(conj(conj Lc Edge)(conj _(conj Sep(conj _(conj Lim(conj Fr Nw))))))))))).
- intros x Lx;destruct(Fit x Lx);split;lia.
- lia.
Qed.
Lemma seen_enter {F}(s:state 64 F)f body0 sh0 body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->slab_seen s ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=body0/\slab_seen(set_locals ls(dec_clock s)).
Proof.
intros C D R(vs&_&L&_);rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;[reflexivity|].
exact(seen_frame s _ R eq_refl).
Qed.
Lemma head_seen {F} k sh f body0 sh0 rest(e:state 64 F):code e=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->excludes_site read_mark read_safe rest=true ->read_mark(DecCall k sh f[Var Local(strlit "addr")]rest)=false -> (forall z:state 64 F,code z=Yi ->slab_seen z ->sees_slab body0 z) ->slab_seen e ->sees_slab(DecCall k sh f[Var Local(strlit "addr")]rest)e.
Proof.
intros C D Ex Mk Go R u At.
destruct(step_call _ _ _ _ _ _ read_mark optional u Mk ltac:(vm_compute;reflexivity)At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
- destruct(seen_enter e f body0 sh0 b ls rt C D R En)as(-> &Rz).
exact(Go(set_locals ls(dec_clock e))C Rz u In).
- exfalso.
assert(Cm:code(set_var k val(set_locals(locals e)m))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(Qav.YaR _ _ read_safe_closed rest _ _ u Cm Ex In)as X;vm_compute in X;discriminate X.
Qed.
Theorem optional_slab {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab optional e.
Proof.
intros C R u At;rewrite(proj2(YmM(YjQ optional)optional e optional u ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C At ltac:(vm_compute;reflexivity)));exact R.
Qed.
Local Example shapes:exists r1 r2 r3 r4,Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r1/\ Yh guestFn_is_account_alive=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r2/\ Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]r3/\ Yh guestFn_calculate_delegation_cost=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]r4/\ excludes_site read_mark read_safe r1=true/\excludes_site read_mark read_safe r2=true/\excludes_site read_mark read_safe r3=true/\excludes_site read_mark read_safe r4=true.
Proof. do 4 eexists;repeat split;vm_compute;reflexivity. Qed.
Local Example declarations:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional,One)) /\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)) /\ FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem get_account_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_get_account)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r1 e C(proj1 declarations)X _(fun z Cz Rz=>optional_slab z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem alive_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_is_account_alive)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r2 e C(proj1 declarations)X _(fun z Cz Rz=>optional_slab z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem code_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_ext_code_of)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r3 e C(proj1(proj2 declarations))X _(fun z Cz Rz=>get_account_seen z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem cost_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_calculate_delegation_cost)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&_&E&_&_&_&X);rewrite E.
refine(head_seen _ _ _ _ _ r4 e C(proj2(proj2 declarations))X _(fun z Cz Rz=>code_seen z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Local Abbreviation named:=Qf1.named.
Theorem seen_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->sees_slab b(set_locals ls(dec_clock x))) ->sees_slab root s.
Proof.
intros C O All e At.
destruct(Yh9 read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
End Qdzk.
Module Qdzl.
Import QrG Qoo Qlp Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp QT QnK Qoi QoJ Qq6 QiV QhO.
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
Import Qap.
Import SiteTracker.
Import Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab Qng Qpd QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import FrameIterationWork.
Import Qu0 QvX.
Open Scope N_scope.
Import QvT QhE.
Import Qee Qa2 SiteTracker QAM QRW IRBackCapBuilderShift.
Import QdaG QdbV QdbW Qdbc Qdbf Qdbk.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->Qdjr.pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ QddI.YlKo Qdby.done_pairs_hold)Qxq.done_pairs_hold)).
intros input ctxt s0 k[[A B]P]s t At Run;split;[exact(conj(A s t At Run)(B s t At Run))|exact(P s t At Run)].
Qed.
End Qdzl.
Module Qdzm.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qcz QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qa7 Qum QbM Qab.
Import Qcz Qds Qfo Qcg QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QaS QJ QeQ Qg2 QaP Qad Qm0 Qag Qcz Qme Qav.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import words alignment.
Import QaP QeQ QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ Qav Qag QaS.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW.
Import Qjc SiteTracker Qae Qad.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QeG Qa3 QaQ QQ QdH QFO QAv QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN Qaz QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qaq QDA Qdx Qcz Qcg.
Import QGP QeW QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import Qdjl.
Import QT3 QUT QWv QWP.
Import QiA.
Import QdjX QM3 QlM.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qae Qbe.
Import Qad QbIt Qbe QAT Q23 QdYX QJe QdbE Qae QQ.
Import Parameters.
Import HostMemory.
Import QeO Qas QT QQ QJ Qab QN QaT QaJ Qat QiA Qae QM3 QVC QnC Qhf QeC Qad QdH.
Import QcK Qav QAM QaD Qag QlM QJe QdbE.
Import byte.
Import Qll QDe QpG QpI Qdx Qav Qaz QkF Qat QAL Qwz QiK Qby Qra.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import Ast HostMemory.
Import QFf QJj QFj QH8 QcK Qxd QjJ Qkm.
Import QJu QAM QlM Q76 QhE Qdzj QJe QdbE QbdR QSf QbdT QCO QbdS QbSV.
Import QbSU ReachKey Q1c.
Import QYI Qll QZP Q0V.
Import QZO QYe QXG Q0b QO0 Qhl QaT Q0Q QR6 QEF Qra QSr QL7 Qa7 QkF Qat QHf QT QbF Qbu Qab QX7 QlZ Q09 QaJ Qaz Qas Qag Qap QQ Qaq QJ QyE QoQ QN Qae Qad Q1i QXf QTK Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker Qsz Qdl.
Import Qav.
Import SourceSemantics.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Relations.
Import SourceSemantics.
Import ZArith.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import FunctionalExtensionality PropExtensionality.
Import QpG Qno Qdl Qap Qbu Qll QrK QrJ QrB QrO QvC.
Import QfL QhE.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import QaD Qas FrameIterationWork Qa3 QaP QQ QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN Qa2 Qaz.
Import QpX QcJ QfI Qn8 Qad QgZ Qbp QT QaJ Qq6 QhO.
Import Qad Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qae QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qag Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QgJ Qu0.
Import IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QQ Qbu QJ Qab Qvk QfI QN.
Import Qux QtI QyF QAO QxZ Qav QlM Quo QEm QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK QFj QH8 Qxd Qaq QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qll QrK QrJ QrB QrO QvC QfL Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 QaJ Qq6 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qae QfY Qa2 QoP Qbp QaP Qjv QgZ Qag Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK Qu0 QhE Qvc.
Import FrameIterationWork.
Import Qvk QfI QkF Qux QtI Qkm.
Import QxZ QlM Quo.
Import IRBackCapBuilderShift QiA Qcg Qhf.
Import Qsz.
Import FirstDirectRows.
Import QaD Qbhh QwW.
Import Qdfi.
Import QT Qaq QcKV Qap Qad Qaz Qat QgJ Qdl Qas Qgp QQ Qbu QJ Qab QkM QN.
Import SiteTracker.
Import QdGM QWE Qdfl Qdfm Q1K Q6S Qav QTD Qdfn QuF QAM Qdfo.
Import Parameters SourceSemantics.
Import QaD QbaJ QbIl Qas QT Qeu FirstDirectRows QCJ QwW QD2 Qap QgJ QQ Qhl Qbe Qaq QJ Qab QaJ QN Qat SiteTracker Qaz QaT Qa9 Qad.
Import Qae QC5.
Import SourceSemantics Parameters SourceAllocation.
Import Q1K.
Import QbV0 Qlc.
Import QeG QaH FrameIterationWork.
Import Qby Qag ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 CoreSites3.
Import QvR QkO QsI QxC Qdc QLM QhA QH5 QgV Qow QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC Qat QMa QaX QhI QbY Qa9 QMb Qr5 QLL QgJ QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb QOo Qkz Qa2 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QOG LinRel LinDom.
Import QFt QBR QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qk2 Qke Qae Qef.
Import SiteTracker QiN QbX QjJ Qkm Qe0 QC5 Qqb.
Import QaQ QD2 Qwr Qqf Qbe Qmz QaD QpM Qav QME QCJ Qhl Qas Qfo QeC Qhf QM3 Qaz QQ Qap QaJ Qad QbF QbYl QnC QaT Qaq QcK QAM QuF QhE QT QaM QJ Qab Qalc QN QTD.
Import QeO FirstDirectRows Q6S QwW Qeu.
Import QWE QdhJ QbIl Qbhh QcLB Qio Qdzj Qdzk Qdfp Qdj9 Qdfi Qdfl QaS Qme.
Import panSem.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation code:=panSem.code.
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Definition leaf_here {F}(w:state 64 F):Prop:=exists bs ws child nib kinds live hp,slab_forest w ws bs child nib kinds live/\Yn w hp/\w2n bs<=w2n hp/\w2n hp<=w2n Yy.
Lemma leaf_here_frame {F}(x y:state 64 F):leaf_here x ->Yj y=Yj x ->leaf_here y.
Proof.
intros(bs&ws&c&nib&ki&li&hp&Fo&H&L)E;exists bs,ws,c,nib,ki,li,hp;split;[exact(slab_frame bs ws c nib ki li x y Fo E)|split;[|exact L]].
unfold Yn;rewrite(f_equal(fun st:state 64 F=>FLOOKUP(globals st)(strlit "heap_ptr"))E:FLOOKUP(globals y)(strlit "heap_ptr")=_);exact H.
Qed.
Lemma marks_before {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak x bs pl rows n bo arr tx log builder msg fence first ->YaJ(w2n bs)(globals x).
Proof. intros(hp&_&_&_&H&_&Lim&B1&B2&B3&B4&B5&_);exists hp;split;[exact H|lia]. Qed.
  Lemma record_leaves {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws child nib kinds live:mapped x ->Yak x bs pl rows n bo arr tx log builder msg fence first ->slab_forest x ws bs child nib kinds live ->evaluate(panLang.Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")],x)=(None,y) ->leaf_here y.
Proof.
intros M Tb Sl E.
pose proof(YGM(panLang.Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")])x y(w2n bs)None(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (marks_before _ _ _ _ _ _ _ _ _ _ _ _ _ Tb)E I)as(hp&Hp&Lo).
destruct(call_none _ _ _ _ E)as(b&ls&rt&v&z&En&Run& ->).
assert(D:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(recb,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _(proj1 M)En D)as ->.
exists bs,ws,child,nib,kinds,live,hp;split;[|split;[exact Hp|exact Lo]].
refine(slab_frame bs ws child nib kinds live z(set_locals(locals x)z)_ eq_refl).
refine(block_slab bs pl rows n bo arr tx log builder msg fence first ws child nib kinds live(set_locals ls(dec_clock x))z v _ M Run(slab_frame bs ws child nib kinds live x _ Sl eq_refl)).
exact(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Tb eq_refl eq_refl eq_refl eq_refl).
Qed.
Local Abbreviation mapped_code:=(fun m:state 64 _=>code m=Yi).
Theorem original_world_site {F}(e x:state 64 F)c args:code e=Yi ->lreach origb e c x ->YJ c(strlit "ws_get_storage")args ->exists m,mapped_code m/\Yj m=Yj e/\evaluate(panLang.Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")],m)=(None,x).
Proof.
intros C L Here.
cbn[Yh guestFn_get_storage_original body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)].
{ rewrite E0 in Here;cbn[YJ]in Here;destruct Here as[Q _];vm_compute in Q;discriminate Q. }
destruct En1 as(vs1&_&Lk1&_);rewrite C in Lk1.
pose proof(ProofBatch0064.Qalc.YdhD(strlit "htab_has")eq_refl vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock e))z1(Some(panSem.Return v1))C Run1)as First.
match type of L with lreach _ ?w _ _=>set(x1:=w)in*end.
assert(F1:Yj x1=Yj e)by exact First.
assert(C1:code x1=Yi)by(change(code z1=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run1);exact C).
apply YdW in L;destruct L as[[E0 _]|[L|(m1&S1&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
pose proof(YWh _ _ _ _ S1)as ->.
apply Yfy in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)].
{ rewrite E0 in Here;cbn[YJ]in Here;destruct Here as[Q _];vm_compute in Q;discriminate Q. }
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body x1 _ _ _ _ _ _ _ _ C1 En2 D)as ->.
match type of L with lreach _ ?w _ _=>set(x2:=w)in*end.
assert(F2:Yj x2=Yj e)by exact(eq_trans(Ydzr(set_locals ls2(dec_clock x1))z2 v2 C1 Run2)F1).
apply YdW in L;destruct L as[[E0 _]|[L|(m2&S2&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
pose proof(YWh _ _ _ _ S2)as ->.
apply YdW in L;destruct L as[[E0 _]|[L|(after&Mk&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
apply Yfy in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&L)].
2:{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
exists x2;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)C1)|split;[exact(F2)|exact Mk]].
Qed.
Lemma tail_world_site {F}(m x:state 64 F)c args:code m=Yi ->lreach get_tail m c x ->YJ c(strlit "ws_get_storage")args ->exists m',mapped_code m' /\Yj m'=Yj m/\evaluate(panLang.Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")],m')=(None,x).
Proof.
intros C L Here.
unfold get_tail in L;cbn[Yh guestFn_get_storage body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)].
{ rewrite E0 in Here;cbn[YJ]in Here;destruct Here as[Q _];vm_compute in Q;discriminate Q. }
pose proof(YlP8 _ _ _ _ _ _ _ C En1 Run1)as F1.
match type of L with lreach _ ?w _ _=>set(x1:=w)in*end.
assert(E1:Yj x1=Yj m)by exact F1.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
apply YdW in L;destruct L as[[E0 _]|[L|(m1&S1&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
pose proof(YWh _ _ _ _ S1)as ->.
apply YdW in L;destruct L as[[E0 _]|[L|(m2&S2&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
assert(E2:Yj m2=Yj x1/\code m2=Yi).
{ split;[|exact(eq_trans(evaluate_code_invariant _ _ _ _ S2)C1)].
exact(YlP9 x1 m2 _ _ C1 S2). }
destruct E2 as(E2&C2).
apply YdW in L;destruct L as[[E0 _]|[L|(m3&S3&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
pose proof(YWh _ _ _ _ S3)as ->.
apply YdW in L;destruct L as[[E0 _]|[L|(after&Mk&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
apply Yfy in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&L)].
2:{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
exists m2;split;[exact C2|split;[exact(eq_trans E2 E1)|exact Mk]].
Qed.
Theorem original_world_slab {F}(e y:state 64 F)site args bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->slab_seen e ->lreach origb e site y ->YJ site(strlit "ws_get_storage")args ->leaf_here y.
Proof.
intros M Tb(bs' &ws&c&nib&ki&li&G&Fo)L Here.
assert(bs'=bs)as ->by(destruct Tb as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_);rewrite Bs in G;now injection G).
destruct(original_world_site e y site args(proj1 M)L Here)as(m&Cm&Eq&Run).
refine(record_leaves m y bs pl rows n bo arr tx log builder msg fence first ws c nib ki li _ _(slab_frame bs ws c nib ki li e m Fo Eq)Run).
- split;[exact Cm|exact(eq_trans(f_equal(@memaddrs 64 _)Eq)(proj2 M))].
- exact(YgW e m _ _ _ _ _ _ _ _ _ _ _ _ Tb(f_equal(@memory 64 _)Eq)(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)).
Qed.
Lemma key_mark_pins:List.forallb(fun k=>keeps_key k past_start(Yep 24 "k"))YiO=true.
Proof. vm_compute;reflexivity. Qed.
Theorem get_world_slab {F}(e y:state 64 F)site args bs pl rows n bo arr tx log builder msg fence first:YlSL e bs pl rows n bo arr tx log builder msg fence first ->slab_seen e ->lreach getb e site y ->YJ site(strlit "ws_get_storage")args ->leaf_here y.
Proof.
intros Seed(bs' &ws&c&nib&ki&li&G&Fo)L Here.
pose proof Seed as(M&Sk&Order&Links&Tb);pose proof(proj1 M)as C.
assert(bs'=bs)as ->by(destruct Tb as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_);rewrite Bs in G;now injection G).
destruct Yl4m as(k&sargs&Sh).
assert(Kn:k=strlit "k")by(vm_compute in Sh;congruence);subst k.
rewrite Sh in L.
apply Yfy in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)].
{ rewrite E0 in Here;cbn[YJ]in Here;destruct Here as[Q _];vm_compute in Q;discriminate Q. }
destruct(YlSM e z1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed En1 Run1)as(Seed1&K1).
match type of L with lreach _ ?w _ _=>set(x1:=w)in*end.
assert(Fo1:slab_forest x1 ws bs c nib ki li).
{ pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En1 YCn)as ->.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
destruct(YjU(set_locals ls1(dec_clock e))z1 _ _ C Sk Fit Run1)as(G1&U1).
refine(slab_move e x1 ws bs c nib ki li Fo(fun key _=>f_equal(fun g=>FLOOKUP g key)G1)_).
intros a _ Ha;apply U1;left;destruct Order as(Ord&_);lia. }
apply YdW in L;destruct L as[[E0 _]|[L|(m1&S1&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
destruct(YlSO x1 m1 _ _ _ _ _ _ _ _ _ _ _ _ Seed1 K1 S1)as(M1&R1).
pose proof Seed1 as(Mx1&_&_&Links1&Tb1).
assert(Fo2:slab_forest m1 ws bs c nib ki li).
{ refine(kept_slab bs pl rows n bo arr tx log builder msg fence first ws c nib ki li x1 m1(or_intror(keys_run _ x1 m1 _(proj1 Mx1)key_mark_pins S1))Tb1 _ Fo1).
refine(proj1(proj2(Yi35 x1 m1 bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)_ _ _ Mx1 Tb1 _(proj1 Links1)Order K1 S1))).
- left;left;left;split;reflexivity.
- left;right;split;reflexivity.
- right;split;reflexivity.
- exact(or_introl(Qio.active_key_region bs pl rows n bo arr tx log builder)). }
destruct(tail_world_site m1 y site args(proj1 M1)L Here)as(m&Cm&Eq&Run).
refine(record_leaves m y bs pl rows n bo arr tx log builder msg fence first ws c nib ki li _ _(slab_frame bs ws c nib ki li m1 m Fo2 Eq)Run).
- split;[exact Cm|exact(eq_trans(f_equal(@memaddrs 64 _)Eq)(proj2 M1))].
- exact(YgW m1 m _ _ _ _ _ _ _ _ _ _ _ _ R1(f_equal(@memory 64 _)Eq)(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)).
Qed.
  Definition ready_worlds {F} B(e:state 64 F):Prop:=forall w,reached B e worldb w ->leaf_here w.
Theorem worlds_below {F} B(e:state 64 F):code e=Yi ->B=getb \/B=origb -> (forall site y args,lreach B e site y ->YJ site(strlit "ws_get_storage")args ->leaf_here y) ->ready_worlds B e.
Proof.
intros C Bs All w At;destruct world_scopes as(W1&W2&W3&W4).
assert(Sc:excludes_site world_mark(fun f=>world_only f||YlPH f)B=true)by(destruct Bs as[->| ->];assumption).
destruct(Yh9 world_mark world_only YlPH world_closed B e _ w C Sc At W1)as(f&c&x&args&p&ls&rt&N&L&Here&En&In).
unfold world_only in N;apply bool_decide_spec in N;subst f.
assert(Cx:code x=Yi)by exact(Ygh _ _ _ x C(Y8 _ _ _ _ L)).
assert(D:exists ps sh,FLOOKUP Yi(strlit "ws_get_storage")=Some(ps,(worldb,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps&sh&D);pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _ Cx En D)as ->.
pose proof(Yor worldb(set_locals ls(dec_clock x))w W2 W1 Cx In)as ->.
exact(leaf_here_frame x _(All c x args L Here)eq_refl).
Qed.
End Qdzm.
Module Qdzn.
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
Import QT QN Qa7 Qa3C Qa3D.
Open Scope N_scope.
Import QJ QaM Qak QbY QG.
Local Opaque evaluate Yi.
Import Parameters.
Import Qcl QcR Qej Qaw Qcy Qb6.
Import GasLimit.
Import QbL Qdvs QPM.
Local Abbreviation machine:= (state 64 HostMemory.HostMemory).
Import Qdvu QaI Qdvw Qdvy.
Import Qde8.
Theorem transaction_code_covered:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start Yae en ->2<=clock en ->YoD start en).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(Ycn input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(Yei input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa _ M Base(Yfb _(proj1 M)Pairs))as[U P].
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
intros start en Site Time.
pose proof(Yas _ _ _ _ Site)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
exact(transaction_code_db input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdej.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Site Time).
Qed.
End Qdzn.
Module Qdzo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QlY QJ Qaw QaI Qai Qab QQ QG QN QT Qac Qag QeP QlO QvG QvP Qb8 QgC Qau Qcb Qh5 QxA Qa9 Qat QaT Q3p QCB Q38.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah Qe0 QJ SiteTracker QG QQ QN QT QY Qaw Qai Qcy Qb6.
Import QbW Qag QbY Qak Qac Qdc QgI QaM Qab QY6 QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qbk Qcb.
Import HostMemory.
Import Qag Q2Y Q4k Qau Qat QCB QDX Q37.
Import Qas QJs QbF Qby Q26 QTg Qnu Q5J Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3 Q6r Q6G Q5R QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QkP Qd5 Q1L QDo Qcsk Qa5 Qtp Qr1 QlG QLC.
Import alist.
Import QdK Qe8 QnE.
Import words alignment.
Import QdO Qah Qai QQ QG QN QJ QY QaT Qat Qau Qas Qab Qac QaQ Qaw Qbk QT QaI.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 QeP QbY QlY Qcb Qag QbL.
Import extra.
Import SiteTracker QbX.
Import Qag Qb34 Qr5 Qaw Qah QaI QdK Qp1 QlG QtR QAV QeV Qab Qh5 QaM Qa5 Qas QG QN QT QJ QQ Qac QY.
Import QET Qak Qcb Qai QbY QlY QbL Qcsn Qcsl Qcss Qq2 Qcsr QyK QpQ.
Import QctO Qct7 QFH Q8W QTC Qxs Qct9 QDo QBc QX8 QBb QmO QlT Qct5 QaX QctP QpQ Qau QyK.
Import QbL Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v QTC Q1r QFH QcvM QyK Q0s.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qag Qaw Qah QaI QQ Qai QJ QnE QY QN QG Qak Qac Qcsl QvG QDo Qcsn QyK QFH QX8 Qct7 QTC Qxs Q0s.
Import FunctionalExtensionality PropExtensionality.
Import Q8W Qct5 Qct8 Qct6 Qct9 QFH Qct7 QDo QctP QctO QmO QlT QcvN Qq2.
Import Qcsy Qcss QHx QzJ QbL QaI QY Q9Q.
Import Lia.
Import Ast HostMemory.
Import QcJ QDo Qct6 QFH QX8 Qxs Q8W QcvP QcvQ QCD Qtp QlG Qqh Qr1.
Import QvP Qh5 QyK.
Import QbF QUY.
Import Qsj QH1 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QGg QFF QnE.
Import QqH.
Import QVg QA2 QcsJ Q7S QcsE QcsH Qcrt QW3 Qcrr QDX QcqS QGs QQk Qcs4 Qcs3 QPI QSB Qcsy Qcss QcvN QcvO QpQ Qhv QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QaiF QkP Qby QaH Qai.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Import QG QbW Qak QQ QY QgW QaX Qa5 Qac Qah QaT Qaw QeV QhI QaI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qat QfS Qa9 Qau QbX QtT QfF Qgk Qbk Qap.
Import Qee QbM QaQ Qcb Qas Qt5.
Import SiteTracker.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL Qcb Qau.
Import Qag.
Import QaT.
Import QtT.
Import QbX QaX.
Import QaI QNI Qb1F Qaw Qas Qbk QaM Qgk QfF Qat Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QkP QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qcb Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QbL QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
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
Import QsO Qj5 Qgr Qb6.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import Qcy QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qa5 Qbk Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qah Qaw Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QbW QG2 QHj QG Qd5 Qb8 QaH QT Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qb6 QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo Quw.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qcy Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab Qak.
Import Qap FrameIterationWork.
Import QY QeG Qag Qcs Qjc QcG Qby Q2V QRp QcK Qac Qbk.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QgV QbW QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QgW Qa5 QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat Qau.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Qcy Qb6 Qaw.
Import Q7l Qbk QbRy Qac Qah Qag.
Import QPP QQh Qow Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak Qpd Qgs QaI QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qiq Qkh Qab Qac QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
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
Import QsO Qgr Qsm Qb6 Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qo1 Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q4Z Q7Y.
Import QcII QkP Qh5 QbL Qcpk.
Import QeN Qef Qy0 QaM Qdc ProtectedGlobal QbW QgW QaX Qa5 QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qag Qah Qaw.
Import QXL QX6.
Import QYm.
Import QYB QYO Qcb QT4 QtR Qak Qac QQ QN QT QJ QaI QeV QeP QdO Qab QdK QaQ QED Qat Qau QiN Qas QG QY Qai QaT Qtp Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QxA QXq QPz QcqK Qsj Qq2 Q7r Qhv QSB QLC Qe8 Qd5 QnE QbY Qp1 QlG QSa.
Import QQb QcqP QxA Qh5 QcqL QcqM.
Import QlY QAV QtR QY9 QcqI QcvS QcvU Qctd QcJ QdDs QdDt QdDu.
Import Qcpy Qq5 QcvM QPz QcqK.
Import Qcb Qa9 QaT Qat QdE8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN Qau ProtectedGlobal Qag.
Import Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import Qyj Qsj QSa QkP QdDo Qab Qcsy Qcss QcvN QcvO QpQ Qhv QBO QAk QEQ QQu QEL QRP QdE7 QdEB QdEG QdEC QdEI QdEJ QdEP QbW QG2 QHj QbL QdeG Qded QdGi QdGk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbY QlY QaX QnE QPM QP4 QY QaP QbW Qab QaI QLC QEQ Qdds Qdvv Quw QdeG Qdvy Qdzn Qa5 QPI Q9Q QzJ QcqS QpQ Qddq Qag Qcl QcR Qej Qaw Qcy Qb6 QkP.
Import Qdvy.LowPrice Qdvy.LowSite.
Example invoke_pins:keeps_key(strlit "ws")past_start Yae=true/\keeps_key(strlit "bs")past_start Yae=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QdeF Qde8.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbI start high.
Hypothesis Txs:Yfe start lower.
Hypothesis TxLow:QdeG.transaction_low_words start lower.
Theorem transaction_code_context en:reached root start Yae en ->lower<=clock en ->exists b bo arr pl rows n bs cell,reached root start YaM b/\ YbR b bo arr pl rows n bs cell/\YkN start bo pl bs cell/\ count_state start en bo arr pl rows n bs cell/\ FLOOKUP(globals en)(strlit "ws")=Some(ValWord cell) /\ w2n cell+128<=w2n bs.
Proof.
intros Root Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycd _ _ _ U0 P0)as(U&P).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcpN start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u)by(inversion Called;subst;reflexivity).
pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yefh start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(Y1U _ _ _ Hist)as Loop0.
pose proof(Yas _ _ _ _ Loop0)as Tinit.
destruct(loop_code_seed input ctxt s0 k high D U0 P0 Seeds init R ltac:(lia))as(b&bo&arr&pl&rows&n&bs&cell&Rb&Ws&Bs& (sys&First&TimeSys) &Places&CellBs&SeedCount).
pose proof(proj1 Places)as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
set(I:=fun u:S=>mapped u/\ QdeG.low_count start b u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yj v=Yj u ->I u ->I v).
{ intros a v Eq(Mu&CountA);split;[change(mapped(Yj v));now rewrite Eq|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo a v Mu Eq CountA)]. }
assert(Decode:forall a v ret,reached root start Yln a ->evaluate(Yln,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros a v ret Rd Eval Tv(Mu&CountA);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M Base U P a v ret Tv Rd Eval CountA)]. }
assert(Body:forall a v ret,reached root start Yae a ->evaluate(Yae,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros e t v Re Eval Tv(Me&Ce&L);split;[exact(YI _ _ _ _ Eval Me)|split;[exact(Txs bo arr pl rows n bs cell e t v Places Re Eval Tv Ce)|exact(QdeG.low_kept_trans start b e t cell L(TxLow bo arr pl rows n bs cell e t v Places Re Eval Tv Ce b Rb L))]]. }
pose proof(Yefi start lower I Frame Decode Body init head j M R Hist T(conj(path_mapped _ _ _ _ M R)SeedCount))as Ih.
assert(Rd:reached QG.entry_call start Yln(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
destruct(Frame last en(eq_trans Fen Fu)Iz)as(Men&State&Keep).
destruct(YvL input ctxt s0 k lower en bo arr pl rows n bs cell D U P(proj1 Places)Root Cut State)as((_&WsEn) &_).
exists b,bo,arr,pl,rows,n,bs,cell.
destruct(proj2 Places)as(b0&At0&Cat0).
pose proof(YeT start b b0(proj1 M)Rb At0)as<-.
exact(conj Rb(conj Cat0(conj(proj1 Places)(conj State(conj WsEn(proj1(QdeG.witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws Bs(ex_intro _ sys(conj First TimeSys))))))))).
Qed.
End Loop.
Theorem invoke_code_covered:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en site,reached QG.entry_call start Yae en ->reached Yae en YcT site ->3<=clock site ->YoD start site).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(Ycn input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(Yei input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa _ M Base(Yfb _(proj1 M)Pairs))as[U P].
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
intros start en site Root Seen Ts0.
pose proof(Yas _ _ _ _ Seen)as TSite.
assert(Time:2<=clock en)by lia.
pose proof(Yas _ _ _ _ Root)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
pose proof(transaction_code_covered input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good en Root Time)as DB.
destruct(transaction_code_context input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdej.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Root Time)as(first&bo&arr&pl&rows&n&bs&cell&Rb&Cat&Places&State&WsEn&Room).
set(lower:=2:N).
pose proof U2 as Uc;pose proof P2 as Pc.
destruct(YL2 input ctxt s0 k first bo arr pl rows n bs cell lower en D Uc Pc Rb Cat Root ltac:(try unfold lower in*;lia))as(Seed&Vectors&Ntx).
pose proof Seed as(pub&count&txs&rcs&_&_& (_&_&_&Fields) &_).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_&_&Cell).
destruct(payment_history input ctxt s0 k 1 site first en bo arr pl rows n bs cell D Uc Pc Prior(reached_trans _ _ _ _ _ _ Root Seen)ltac:(try unfold lower in*;lia)Rb Cat Root ltac:(try unfold lower in*;lia)State)as(_&Guard).
destruct(YvL input ctxt s0 k lower en bo arr pl rows n bs cell D Uc Pc Places Root ltac:(try unfold lower in*;lia)State)as((PlSpot&_) &KeyBound&Sk).
pose proof(YTg input ctxt s0 k 1 first en bo arr pl rows n bs cell D Uc Pc Seeds2 Prior Returns Places Rb Cat Root State)as Sites.
destruct Places as(b0&R0&Pl0&_&_&_&CellEnd&_&KeyLo&Order).
pose proof State as(((((_&_&PlBs&_) &_) &CacheEn&Link&Reads&_) &_) &_).
pose proof Cat as(_&_&_&cw1&cw2&cw3&cw4&cw5&cw6&cw7&_&_&_&_&_&KeyEnd&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
pose proof(proj1 PlSpot)as Sp.
assert(KeptAll:forall sc,reached Yae en YcT sc ->lower+1<=clock sc ->forall a,Yc1 start a ->w2n a+24<=w2n bs ->memory sc a=memory en a).
{ intros sc At Ts.
pose proof(price_low_words input ctxt s0 k first en sc lower bs pl rows n bo arr cell D Uc Pc Root(path_mapped _ _ _ _ M Rb)Seed CellEnd ltac:(try unfold lower in*;lia)Order ltac:(try unfold lower in*;lia)KeyLo KeyEnd Sk Guard)as Price.
destruct(Sites sc At ltac:(try unfold lower in*;lia))as(_&ToSite&_).
exact(site_low_words input ctxt s0 k lower first en sc bo arr pl rows n bs cell rcs D Uc Pc CellEnd Order(path_mapped _ _ _ _ M Rb)Seed Cell Root Guard At(proj2(ToSite CacheEn))Price). }
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Seen)as Ms.
destruct code_pins as(_&W&_&B).
refine(YYN start en site DB(eq_trans(proj2 Ms)(eq_sym(proj2 Me))) (Quw.reached_byte_order _ _ _ _ Seen) (proj2(Yaf(strlit "ws")past_start W _ _ _ _(proj1 Me)(proj1 invoke_pins)Seen)) (proj2(Yaf(strlit "bs")past_start B _ _ _ _(proj1 Me)(proj2 invoke_pins)Seen))_).
intros ws tab W0 T0 b len a[-> ->]InA.
destruct(YlM8 start en ws tab DB W0 T0)as(bs1&B1&Room1&End1&Spot&_&Up).
pose proof State as(((Cs&_) &_) &_).
pose proof(proj1(proj1 Cs))as BsEn;rewrite BsEn in B1;injection B1 as<-.
unfold YD in InA.
exact(KeptAll site Seen Ts0 a(QcqS.low_spot_up start(ws+n2w 16)%w a Spot(proj1 InA))ltac:(lia)).
Qed.
End Qdzo.
