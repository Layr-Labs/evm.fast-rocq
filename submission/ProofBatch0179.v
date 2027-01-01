From Candidate Require Import ProofBatch0120 ProofBatch0121 ProofBatch0081 ProofBatch0080 ProofBatch0082 ProofBatch0076 ProofBatch0123 ProofBatch0092 ProofBatch0024 ProofBatch0090 ProofBatch0057 ProofBatch0002 ProofBatch0003 ProofBatch0046 ProofBatch0122 ProofBatch0091 ProofBatch0006 ProofBatch0034 ProofBatch0067 ProofBatch0014 ProofBatch0018 ProofBatch0023 ProofBatch0054 ProofBatch0001 ProofBatch0058 ProofBatch0000 ProofBatch0021 ProofBatch0066 ProofBatch0084 ProofBatch0039 ProofBatch0004 ProofBatch0012 ProofBatch0025 ProofBatch0007 ProofBatch0124 ProofBatch0013 ProofBatch0077 ProofBatch0100 ProofBatch0047 ProofBatch0083 ProofBatch0022 ProofBatch0035 ProofBatch0045 ProofBatch0078 ProofBatch0009 ProofBatch0010 ProofBatch0093 ProofBatch0026 ProofBatch0011 ProofBatch0005 ProofBatch0060 ProofBatch0029 ProofBatch0038 ProofBatch0146 ProofBatch0140 ProofBatch0145 ProofBatch0040 ProofBatch0043 ProofBatch0041 ProofBatch0128 ProofBatch0125 ProofBatch0055 ProofBatch0063 ProofBatch0051 ProofBatch0044 ProofBatch0085 ProofBatch0095 ProofBatch0073 ProofBatch0071 ProofBatch0104 ProofBatch0098 ProofBatch0126 ProofBatch0089 ProofBatch0065 ProofBatch0032 ProofBatch0059 ProofBatch0036 ProofBatch0072 ProofBatch0099 ProofBatch0062 ProofBatch0064 ProofBatch0049 ProofBatch0103 ProofBatch0102 ProofBatch0096 ProofBatch0086 ProofBatch0111 ProofBatch0150 ProofBatch0094 ProofBatch0019 ProofBatch0069 ProofBatch0127 ProofBatch0131 ProofBatch0130 ProofBatch0108 ProofBatch0109 ProofBatch0110 ProofBatch0178 ProofBatch0133 ProofBatch0138 ProofBatch0075 ProofBatch0139 ProofBatch0156 ProofBatch0074 ProofBatch0097 ProofBatch0106 ProofBatch0114 ProofBatch0129 ProofBatch0020 ProofBatch0116 ProofBatch0087 ProofBatch0117 ProofBatch0119 ProofBatch0118 ProofBatch0053 ProofBatch0132 ProofBatch0037 ProofBatch0056 ProofBatch0052 ProofBatch0028 ProofBatch0061 ProofBatch0134 ProofBatch0068 ProofBatch0154 ProofBatch0142 ProofBatch0015 ProofBatch0155 ProofBatch0157 ProofBatch0161 ProofBatch0175 ProofBatch0101 ProofBatch0088 ProofBatch0042 ProofBatch0050 ProofBatch0008 ProofBatch0030 ProofBatch0070 ProofBatch0031 ProofBatch0033 ProofBatch0176 ProofBatch0163 ProofBatch0165 ProofBatch0017 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0177 ProofBatch0158 ProofBatch0160 ProofBatch0144 ProofBatch0159 ProofBatch0162 ProofBatch0164 ProofBatch0136 ProofBatch0107 ProofBatch0169 ProofBatch0143 ProofBatch0166 ProofBatch0141 ProofBatch0167 ProofBatch0168 ProofBatch0170.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation SubmissionModel NatE Challenge Observations.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend Require wordLang.
Module Qedt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import list.
Import words alignment.
Import panSem.
Import lemmas.
Import asm.
Import extra.
Import pan_commonProps.
Import alist.
Import Ast.
Import HostMemory.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import SourceSemantics Parameters.
Import Parameters.
Import Qk4 Qmi Q5b QgQ QcLd QcPS QcPU QcPa.
Import QcPd QcPc QcPZ QcPY QQz QaR Qaj.
Import BBCopy Qb1 FrameIterationWork Qa3 QbJ QaG Qj7 Qbp QaP QaH Qbu Qhb Qay QJ Qab QiV QcKd QcQ4 QcQ0 QcQ2 Qi4 QcQ1 QcQ6 Qao.
Import Qgs QcPg Qdl QcKW QcQC QoX QcNy QcNp QhV QcQ3 QcQ8 Qpd Qa2 Qih Qhh Qgp Qww QAw QfY.
Import QN QT QU QZ Qa7 QmZ QQ Qbe Qr7 Qaa QaQ Qcr7 Qd18 QcKu Qau Qd2C Qd2D Qap QcrG.
Import Qa9 Qd2F.
Import QcS6.
Import Qd29 Qd2L Qd2M QbDz Qe0.
Import Qjy.
Import QbX5 QbfE Qby.
Import QbfJ QbnW.
Import QVF QbCE.
Import SiteTracker.
Import Qc2Z Qd2K Qra QbfL Qat QCi Qxd QbfG QDs QbfI QcK Qil QiK QjF Qsv Qwr QoQ QkF.
Import QbWz Qgp Qhh QBh Qa2 Qih Qd2N Qd2J Qd18 QdAT QdAU QcVf QcS4 QcRC Qpd Qvc.
Import BBCopy FrameIterationWork Qa3 Qbp QaP QaH QhK QgQ QcUk QcUo QpB.
Import QcVe QhV Qhb Qpf Qpn QcVg Qo7 QcRD Qfb QcSM Qj7 QcVz QcWB QcWI Qgs QiM Qdl Qas QdM QbJ Qbu QiV Qk4 QIa Qi4 QaR QoX Qcd5 QcSG Qux Qn6 Qlp Qd27 Qd28 QuQ Qd2A Qd2B QcKu QcU5 QfI Q5b Qfp.
Import Qd2R QcQ3 QfW Qh4 BBPc.
Import Qbxl Q8e Qay QJ Qao QaT QaG QZ QT QU QE1 Qaa Qap QQ Qab Qmi QN QdA7 Qaj Q3y Qau QdA8 QdAD Qd2O Qd2P Qd2S QdAC QdAE QdAF QdAO QdAG.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdAG QdAc QdAa.
Local Opaque evaluate Yi guestAst.
  Definition YJd(s:S)(p:word 64):N:=match Yl s p 136 with panSem.Word tab=>match Yl s tab 24 with panSem.Word w=>w2n w end end.
Definition Y5D(s:S)(frames:list(word 64*word 64)):N:=List.fold_right(fun f n=>YJd s(fst f)+n)0 frames.
Definition tally(s:S)(N:N):Prop:=forall ev rec tail,YaC s ev rec tail ->Y5D s((ev,rec)::tail)<=N.
Lemma Ylum(s t:S)p:memory t(p+n2w 136)%w=memory s(p+n2w 136)%w -> (forall tab,Yl s p 136=panSem.Word tab ->memory t(tab+n2w 24)%w=memory s(tab+n2w 24)%w) ->YJd t p=YJd s p.
Proof.
intros A B;unfold YJd;replace(Yl t p 136)with(Yl s p 136)by(symmetry;exact A).
destruct(Yl s p 136)as[tab]eqn:E.
replace(Yl t tab 24)with(Yl s tab 24)by(symmetry;exact(B tab eq_refl));reflexivity.
Qed.
Lemma Ylun(s t:S)p:(forall a,YTa s p a ->memory t a=memory s a) ->YJd t p=YJd s p.
Proof.
intro K;apply Ylum;[exact(K _(or_introl eq_refl))|].
intros tab T;apply K;right;exists tab;split;[exact T|left;exists 24;split;[cbn;tauto|reflexivity]].
Qed.
Lemma Yluo(s t:S)frames:(forall p r,List.In(p,r)frames ->YJd t p=YJd s p) ->Y5D t frames=Y5D s frames.
Proof.
induction frames as[|[p r]rest IH];intro K;[reflexivity|].
change(YJd t p+Y5D t rest=YJd s p+Y5D s rest).
rewrite(K p r(or_introl eq_refl)),IH;[reflexivity|intros p0 r0 I;exact(K p0 r0(or_intror I))].
Qed.
Lemma Ylup(s:S)N M:N<=M ->tally s N ->tally s M.
Proof. intros L O ev rec tail C;exact(N.le_trans _ _ _(O ev rec tail C)L). Qed.
Lemma Yluq(s t:S)N:Yx t=Yx s ->tally s N ->tally t N.
Proof.
intros E O ev rec tail(A&C&Ch).
rewrite(f_equal snd E:globals t=globals s)in C;unfold YF in A;rewrite(f_equal snd E:globals t=globals s)in A.
rewrite(Yluo s t);[exact(O ev rec tail(conj A(conj C(Yhj t s ev rec _(eq_sym(f_equal fst E))Ch))))|].
intros p r _;apply Ylun;intros a _;exact(f_equal(fun m=>fst m a)E).
Qed.
Lemma tally_kept(a u:S)root stack ev rec tail N:nested_frames root stack((ev,rec)::tail) ->YaC a ev rec tail ->YaE u ev rec ->Yeu a u ev rec -> (forall p r c,List.In(p,r)((ev,rec)::tail) ->YTa a p c ->memory u c=memory a c) ->tally a N ->tally u N.
Proof.
intros Nest Ca Ex Obs Keep O e r t C.
pose proof(YiNi a u ev rec tail root stack Ca Nest(proj1 Ex)Obs)as Cu.
rewrite(YGw u _ _ _ _ _ _ C Cu),(Yluo a u);[exact(O ev rec tail Ca)|].
intros p r0 I;apply Ylun;intros c;exact(Keep p r0 c I).
Qed.
Lemma Ylur(s t:S)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall a,Yjr6 s ev rec a ->memory t a=memory s a) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r b len a,List.In(p,r)((ev,rec)::tail) ->YeY s p b len ->YD b len a ->memory t a=memory s a) ->Y5D t((ev,rec)::tail)=Y5D s((ev,rec)::tail).
Proof.
intros N X Band High Heap;apply Yluo;intros p r I;apply Ylun;intros a O.
destruct I as[E|I].
- injection E as<- <-;destruct(Yjr7 s root stack ev rec tail l a N X O)as[B|(b&len&R&W)]; [exact(Band a B)|exact(Heap ev rec b len a(or_introl eq_refl)R W)].
- destruct(Yjr9 s root stack ev rec tail l p r a N X I O)as[B|(b&len&R&W)]; [exact(High a B)|exact(Heap p r b len a(or_intror I)R W)].
Qed.
  Lemma Ylus(s t:S)tab ks ns os b c size stride value ret:c<4194304 ->YnX s tab ks ns os c size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists p q,Yl s tab 24=panSem.Word p/\Yl t tab 24=panSem.Word q/\w2n q<=w2n p+1.
Proof.
intros Origin Rd M T K V E.
destruct(Qedn.YluT _ _ _ _ _ _ _ _ Rd ltac:(first[exact Origin|lia]))as(n&Sn&Bn).
destruct(Qeds.Yluj _ _ _ _ _ _ _ _ _ Rd Sn)as(p&Cp&Hp).
destruct(Yaz YA(Yh guestFn_htab_set)s)as(k&W).
destruct(Yf6Q s t tab ks ns os b c size stride value ret Rd M T K V E)as(Rt&_).
destruct(Qedn.YluU s t tab ks ns os b c size stride value ret k 96 n ltac:(first[exact Origin|lia])Rd Sn M T K V(N.le_refl _)E W)as(m&f&Sm&Cost&_).
destruct(Qeds.Yluj _ _ _ _ _ _ _ _ _ Rt Sm)as(q&Cq&Hq).
exists p,q;split;[exact Cp|split;[exact Cq|]];rewrite Hp,Hq.
pose proof(Qeds.Ylui _ _ _ Cost)as L.
rewrite<-(N.div_add n 1 2)by discriminate;apply N.div_le_mono;[discriminate|lia].
Qed.
  Theorem Ylut start(x a u y:S)root stack ev rec tail l lower bs tx msg fence first:let frames:=cons(ev,rec)tail in Yj a=Yj x ->Yj y=Yj u ->nested_frames root stack frames ->YaC x ev rec tail ->xinv ev rec tail l a -> (qbb a ev rec u \/YYz start a a u ev rec tail lower) -> (YF u ev \/exists child,YF u child/\Yjs1 u child) -> (forall p,frame_cell a ev rec p ->memory u p=memory a p) ->Ytn a bs tx msg fence first ->YtB x msg -> (forall owns b len q,Y7 a bs tx msg fence first owns ->owns b len ->YD b len q ->w2n msg+176<=w2n b ->memory u q=memory a q) ->forall N,tally x N ->tally y N.
Proof.
intros frames Begin End Nest Cx Xa Route Start Band(owns&R&All)Floor Words N O.
assert(Ca:YaC a ev rec tail)by exact(Y9z a x ev rec tail Begin Cx).
assert(Obs:Yeu a u ev rec)by(destruct Route as[((_&O1) &_)|(O1&_)];exact O1).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(High:forall c,w2n ev+280<=w2n c ->memory u c=memory a c).
{ intros c C;apply Obs;split;[now right|].
intros ->;rewrite Yq in C by(pose proof(w2n_lt ev);lia);lia. }
assert(Heap:forall p r b len c,List.In(p,r)frames ->YeY a p b len ->YD b len c ->memory u c=memory a c).
{ intros p r b len c I Rs C.
exact(Words owns b len c R(All ev rec tail Ca p r I b len(or_introl Rs))C(YzZ x a msg Begin Floor ev rec tail Ca p r I b len(or_introl Rs))). }
assert(Oa:Y5D a frames<=N)by exact(Yluq x a N(f_equal(@Yx _)Begin)O ev rec tail Ca).
pose proof(YqU a u ev rec _ _(proj2(proj2 Ca))(proj1(Yra _ _ _ _ _ Nest))Obs)as Sp.
apply(Yluq u y);[exact(f_equal(@Yx _)End)|].
intros e r t C.
destruct Route as[((((Ev&Cur&_) &_) &_) &_)|(_&_&_&child&fresh&kind&m&Ev&Cur&Fc&Gc&Below&NZ&Link&_)].
- rewrite(YGw u _ _ _ _ _ _ C(conj Ev(conj Cur Sp))).
pose proof(Ylur a u root stack ev rec tail l Nest Xa Band High Heap)as Q;change(Y5D u frames=Y5D a frames)in Q;change(Y5D u frames<=N);rewrite Q;exact Oa.
- rewrite(YGw u _ _ _ _ _ _ C(conj Ev(conj Cur(spill_child u child fresh ev rec kind m _ NZ Link Sp)))).
destruct Start as[Same|(c2&Act&Em)].
{ exfalso;unfold YF in Same,Ev;rewrite Ev in Same;injection Same as ->;lia. }
unfold YF in Act,Ev;rewrite Ev in Act;injection Act as<-.
destruct Em as(tab&keys&ord&_&T&S8&S24&K&Od&P&Ak&Ao).
assert(Zero:YJd u child=0)by(unfold YJd;rewrite T,S24;reflexivity).
pose proof(Ylur a u root stack ev rec tail l Nest Xa Band High Heap)as Q;change(Y5D u frames=Y5D a frames)in Q;change(YJd u child+Y5D u frames<=N);rewrite Zero,Q;exact Oa.
Qed.
End Qedt.
Module Qedu.
Import Qvc Qra QkJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import QdN BBCopy BBPc Qlu Qas Qdv QdM Qan QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ Qbp QaP QaH Qbu Qai Qay Qb4 QJ Qab Qaj QhK QgQ QdL QcUk Qn6 QfI QcUo QpB Qim QcSG QaR QN QG Qao Qaz Qcp.
Import QcVe Q5b QhV Qpf Qdl QiV Qpn QcVg Qo7 QcRD Qfb QcSM Qi4 QcVz QcWB QcWI Qgs.
Import QiM.
Import Parameters.
Import SourceSemantics.
Import Qlu Qdl Qas QdM Qan QaF QbJ Qbu Qai QJ Qab QiV Qim Qi4 QN QG QoX Qcd5 QcSG Qux Qn6 Qlp Qd27 Qd28 QuQ Qd2B Q5b QgQ Qcp QcLd QcPS QcPU QcPa QcPd QcPc QcPZ QcPY QQz QcPg QaR Qaa Qaj.
Import HostMemory.
Import QdN Qgd BBCopy QaF Qcm FrameIterationWork Qa3 QbS QbJ Qbp QaP QaH Qbu Qai Qay QJ Qab Qmg QiV QcKd QdL QcQ4 QcQ0 QcQ2 Qim Qi4 QcQ1 QcQ6 QG Qao.
Import Qgs QcPg Qdv Qdl QcKW QcQC QoX QcNy QcNp QhV QcQ3 QcQ8 Qan Qaz QkJ Qpd Qa2 Qgp Qww QAw Qb4 QfY.
Import QN QT Qam Qa7 QmZ Qbe Qr7 Qaa QaQ.
Import alignment.
Import list.
Import QaQ Qcr7 Qd18 QcKu Qd2C Qd2D Qap QcrG.
Import words alignment.
Import panSem.
Import QaR Qat Qa9 QaT Qd2F Qd2J Qd18 QBh QdM Qbu QcKu.
Import pan_commonProps.
Import Qat QaR.
Import QdN BBCopy QdM QaF QbJ Qbu QJ Qab Qaj QN QG.
Import Qas Qan QcS6 QaH Qd2J Qd2K Qd29 Qd2L Qgp Qd2M Qd2N QuQ QcUo Qlp QcUk Qlu Qux.
Import Qd2O Qd2P QcKu QcU5 QfI Q5b Qfp BBPc Qcm QbS QkJ.
Import Parameters SourceSemantics.
Import Qd2R QcQ3 Qgd Qmg QdL QfW Qh4 BBPc.
Import Qbxl Q8e Qam Qay QJ Qao QaT QT QE1 Qaa Qap Qab QN QdA7 Qaj Q3y QdA8 QdAD Qd2O Qd2P Qd2S QdAC QdAE QdAF.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdAG Qedt.
Local Opaque evaluate Yi guestAst.
    Theorem Yluu input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,Live x ->Y7 x bs tx msg fence first owns) ->Ynp start lower ->Yqx start lower ->YkT head lower Live ->forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->lower+1<=clock x ->source_work YA YR(dec_clock x)=Some j ->live_history Live head x ->Live x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yim bs pl rows n bo arr tx log buf msg fence first x ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc -> (List.In(w2n op)Ypd ->Ye6 a op) ->(w2n op=255 ->Ye6 a op) ->Yfz a u bs tx msg fence first ->Yav a ->forall N,tally x N ->tally y N.
Proof.
intros D start At U P Bound Geo Front Query Tables Warm Sites Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op a NC Pc Here Fetch Call End Launch Des Move Links N O.
pose proof Head as((Bank&_) & (Full&_&Owned&_) &_).
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Cx:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l&X) &_).
assert(Entry:Yj a=Yj x)by reflexivity.
pose proof(YfR x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
assert(Ca:YaC a ev rec tail)by exact(Y9z a x ev rec tail Entry Cx).
pose proof(YDa x a bs tx msg fence first Entry Owned)as Oa.
destruct(YjgC input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D At U P Bound Geo Front Query Tables Warm Sites Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op ev rec tail NC Pc Here Fetch Call End Cx Launch)as(Obs&Cells).
destruct(YjrH input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D At U P Bound Geo Front Query Tables Warm Sites Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op ev rec tail NC Pc Here Fetch Call End Cx Launch Move Links)as(Ex&Heap0);pose proof(Heap0 Des)as Heap;clear Heap0.
apply(Yluq u y);[rewrite End;reflexivity|].
refine(tally_kept a u root stack ev rec tail N Nest Ca Ex Obs _(Yluq x a N eq_refl O)).
intros p r c[I|I]Oc.
- injection I as<- <-.
destruct(Yjr7 a root stack ev rec tail l c Nest Xa Oc)as[B|(b&len&R&C)];[|exact(Heap ev rec b len c(or_introl eq_refl)R C Oc)].
refine(Cells Des c B _);intros _ l0 d n0 L0 D0 D16 Small Up Low.
exact(YjrK a root stack ev rec tail l bs tx msg fence first c l0 d n0 Nest Xa Ca Oa L0 D0 D16 Small Up Low Oc).
- destruct(Yjr9 a root stack ev rec tail l p r c Nest Xa I Oc)as[B|(b&len&R&C)];[|exact(Heap p r b len c(or_intror I)R C Oc)].
apply Obs;split;[now right|].
destruct(YaK _ _ _ Nest)as((_&Gap&_) &_).
intros ->;rewrite Yq in B by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qedu.
Module Qedv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbxl QZ QT Q8e Qap QfB QJ Q3y Qmi QN QaT Qae Qad.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QN QT QZ Qa7 QmZ Qae Qad Qbe Qr7 Qaa QaQ.
Import list.
Import QaQ Qcr7 QZ QT QE1 Qaa Qap Qab Qmi QN QDa Qae Qad QbAm QfB QaS QdA7 Q3y Qau QD6 QdAC QdA8 QdAD.
Import panSem.
Import Qvc Qra.
Import SourceSemantics Parameters.
Import asm.
Import extra.
Import BBCopy BBPc Qas QdM FrameIterationWork Qa3 QbJ Qbp QaP QaH Qbu QJ Qab QhK QgQ QcUk Qn6 QfI QcUo QpB QcSG QN.
Import QcVe Q5b QhV Qpf Qdl QiV Qpn QcVg Qo7 QcRD Qfb QcSM Qi4 QcVz QcWB QcWI Qgs.
Import QiM.
Import SourceSemantics.
Import Qdl Qas QdM QbJ Qbu QJ Qab QiV Qi4 QN QoX Qcd5 QcSG Qau Qux Qn6 Qlp Qd27 Qd28 QuQ Qd2B Qmi Q5b QgQ QcLd QcPS QcPU QcPa QcPd QcPc QcPZ QcPY QQz QcPg Qaa Qad.
Import HostMemory.
Import BBCopy QZ Qb1 FrameIterationWork Qa3 QbJ Qbp QaP QaH Qbu QJ Qab QiV QcKd QcQ4 QcQ0 QcQ2 Qi4 QcQ1 QcQ6 QN.
Import Qgs QcPg Qdl QcKW QcQC QoX QcNy QcNp QhV QcQ3 QcQ8 Qpd Qa2 Qgp Qww QAw QT Qd18 QcKu Qau Qd2C Qd2D Qap QcrG.
Import words alignment.
Import Qat Qau Qa9 Qae Qad QaT Qd2F Qd2J Qd18 Qmi QfB QBh QdM QDa Qbu QcKu.
Import pan_commonProps.
Import Qat.
Import BBCopy QZ QdM QbJ Qbu QJ Qab Qmi QN Qae.
Import Qas QcS6 QmW QaH Qau Qd2J Qd2K Qd29 Qd2L Qgp Qd2M Qd2N QuQ QcUo Qlp QcUk Qux.
Import Qd2O Qd2P QcKu QcU5 QfI Q5b Qfp BBPc.
Import Parameters SourceSemantics.
Import Qad.
Import Qd2R QcQ3 QfW Qh4 BBPc.
Import Qd2O Qd2P Qd2S QdAC QdAE QdAF QdAG QbAm QE1 QKh.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdAG QdAc Qedt.
Local Opaque evaluate Yi guestAst.
  Theorem Yluv(s t:S)root stack ev rec tail l tab Cell:nested_frames root stack((ev,rec)::tail) ->YaC s ev rec tail ->xinv ev rec tail l s ->YaE t ev rec ->Yeu s t ev rec ->Yl s ev 136=panSem.Word tab -> (forall c,YTa s ev c ->Cell c) -> (forall p r b len c,List.In(p,r)tail ->YeY s p b len ->YD b len c ->YTa s p c ->Cell c) -> (forall c,YTO s tab c ->Cell c) ->YjtH s t ev tab Cell ->forall N,tally s N ->tally t(N+1).
Proof.
intros Nest Cs Xs Ex Obs T Rows Older Live[Keep|(y&z&key&value&ret&My&Range&Dom&Mono0&Ty&Ky&Vy&Run&Sy&Zt)]N O.
{ refine(Ylup t N _ _(tally_kept s t root stack ev rec tail N Nest Cs Ex Obs _ O));[lia|].
intros p r c[I|I]A;[injection I as<- <-;exact(Keep c(Rows c A))|].
destruct(Yjr9 s root stack ev rec tail l p r c Nest Xs I A)as[B|(b&len&Seg&In)];[|exact(Keep c(Older p r b len c I Seg In A))].
apply Obs;split;[now right|];destruct(YaK _ _ _ Nest)as((_&Gap&_) &_).
intros ->;rewrite Yq in B by(pose proof(w2n_lt ev);lia);lia. }
pose proof(O ev rec tail Cs)as Os.
intros e r0 t0 C;pose proof(YiNi s t ev rec tail root stack Cs Nest(proj1 Ex)Obs)as Ct.
rewrite(YGw t _ _ _ _ _ _ C Ct);clear C e r0 t0.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Xs as(_& (Pk&Tail&Sep) &_).
pose proof Pk as(tab0&okeys&onodes&oord&ocap&size&stride&T0&Ready&Order&_).
rewrite T in T0;injection T0 as<-.
pose proof Order as Order0;unfold YsR in Order0;destruct Order0 as(O1&O2&O3&O4&O5).
change scratchStart with 2952790016 in*.
assert(P136:w2n(ev+n2w 136)%w=w2n ev+136)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(P104:w2n(ev+n2w 104)%w=w2n ev+104)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Range as(hy&Hy&Hy1&Hy2&Hy3).
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals y)).
{ intros low(h&Hh&L1&L2);destruct(Mono0 h Hh)as(stop&Hs&L3).
exists stop;split;[exact Hs|]. unfold Yn in Hs;rewrite Hy in Hs;injection Hs as<-;split;[lia|exact Hy2]. }
assert(Ry:YnX y tab okeys onodes oord ocap size stride)by exact(YWM s y tab okeys onodes oord ocap size stride Ready Dom Mono(fun c B=>Sy c(Live c B))).
assert(Hdr:forall i,i<88 ->Yl y tab i=Yl s tab i).
{ intros i I;apply Sy,Live;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Old:YJd y ev=YJd s ev)by(apply Ylun;intros c A;exact(Sy c(Rows c A))).
assert(Ey:Yl y ev 136=panSem.Word tab).
{ rewrite<-T;exact(Sy _(Rows _(or_introl eq_refl))). }
assert(Ez:Yl z ev 136=panSem.Word tab).
{ rewrite<-Ey;refine(Yf6R y z tab okeys onodes oord key(ev+n2w 136)%w ocap size stride value ret Ry My Ty Ky Vy Run _ _).
- change(w2n Yy)with 2952790016;lia.
- unfold YGl,Yuk;rewrite P136;lia. }
pose proof(Ylus y z tab okeys onodes oord key ocap size stride value ret ltac:(lia)Ry My Ty Ky Vy Run)as(p1&q1&P1&Q1&Add).
assert(New:YJd t ev<=YJd s ev+1).
{ rewrite<-Old,(Ylum z t ev).
- unfold YJd;rewrite Ey,Ez,P1,Q1;exact Add.
- apply Zt;intro E;apply(f_equal(@w2n 64))in E;rewrite P104,P136 in E;lia.
- intros t1 T1;rewrite Ez in T1;injection T1 as<-.
apply Zt;intro E;apply(f_equal(@w2n 64))in E;rewrite P104,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(YJd s ev+Y5D s tail<=N)in Os;change(YJd t ev+Y5D t tail<=N+1).
rewrite(Yluo s t tail);[lia|].
intros p r I;apply Ylun;intros c A.
{
destruct(Yjr9 s root stack ev rec tail l p r c Nest Xs I A)as[B|(b&len&Seg&In)].
+apply Obs;split;[now right|].
intros ->;rewrite Yq in B by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Ready as(? & ? & ? & ? & ? & ? & ? & ? & (_&Head&_) &_&_&_&_&_&_&_&Sb&_&_&_&_& (h&Hh&_&Max) &_).
pose proof(YjrE s p r b len h(Tail p r I)Hh Seg)as Low.
assert(Cc:w2n c+8<=w2n h)by(unfold YD in In;lia).
rewrite Zt.
2:{ intros ->;rewrite P104 in Cc;change(w2n Yy)with 2952790016 in Max;lia. }
rewrite(Yf83 y z tab okeys onodes oord key c ocap size stride value ret Ry My Ty Ky Vy Run).
*exact(Sy c(Older p r b len c I Seg In A)).
*apply Mono;exists h;exact(conj Hh(conj Cc Max)).
*apply(Yf91 s y tab stride c Hdr).
exact(Sep tab stride T(proj2(Head 8 _(or_intror(or_intror(or_intror eq_refl)))))Sb p r b len I Seg c In). }
Qed.
End Qedv.
Module Qedw.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import lemmas.
Import extra.
Import alignment.
Import list.
Import words alignment.
Import panSem.
Import pan_commonProps.
Import alist.
Import Ast.
Import SourceSemantics Parameters.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qvc Qra.
Import BBPc QhK QcUk QfI QcUo QpB.
Import QcVe Qpf Qpn QcVg Qo7 QcRD Qfb QcSM QcVz QcWB QcWI.
Import QiM Qas Qcd5 QcSG Qux Qn6 Qlp Qd27 Qd28 Qd2B Q5b QgQ QcLd QcPS QcPU QcPa.
Import QcPd QcPc QcPZ QcPY QQz.
Import BBCopy FrameIterationWork Qa3 Qbp QaP QaH Qbu QJ Qab QiV QcKd QcQ4 QcQ0 QcQ2 Qi4 QcQ1 QcQ6.
Import Qgs QcPg Qdl QcKW QcQC QoX QcNy QcNp QhV QcQ3 QcQ8 Qpd Qa2 Qgp Qww QAw.
Import QN QT Qa7 QmZ Qbe Qr7 QaQ Qcr7 Qd18 QcKu Qd2C Qd2D Qap QcrG.
Import Qa9 QaT Qd2F.
Import BBCopy.
Import QcS6 QaH Qd29 Qd2L Qd2M QcUo Qlp QcUk.
Import Qd2P QcU5 Qfp BBPc.
Import Qd2B Qdl Qvk Qru Qat.
Import FrameIterationWork QhV QXf QlZ Qpn.
Import QbDz Qe0.
Import Qjy.
Import QbX5 QbfE Qby.
Import QbfJ QbnW.
Import QVF QbCE.
Import SiteTracker.
Import Qc2Z Qd2K QbfL QCi Qxd QbfG QDs QbfI QT QcK Qil QiK QjF QJ Qsv Qas Qwr QoQ QkF QfI Qux QbWz Qgp Qap Qbu QBh Qab QcKu Q5b QN Qa2 Qd2O Qd2N Qd2J Qd18 QdAT QdAU QcVf QcS4 QcRC QiM Qfb Qpd.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qcg0 Qd2J Qd2N QdAV QdAW QpX QcVg Qo7 QiM Qfb QcRC QcRD QdAc QdAd Qdl QdAF Qd2S.
Import Qd2R Qd2J Qd1p Qd22 QdAZ QdAG QdAa QdAE.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Import QdAe Qedt Qedv.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  End Qedw.
Module Qedx.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import lemmas.
Import extra.
Import alignment.
Import list.
Import words alignment.
Import panSem.
Import pan_commonProps.
Import alist.
Import Ast.
Import SourceSemantics Parameters.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qvc Qra.
Import BBPc QhK QcUk QfI QcUo QpB.
Import QcVe Qpf Qpn QcVg Qo7 QcRD Qfb QcSM QcVz QcOh QcWB QcWI QdU.
Import QiM Qlu Qas QbD Qtw Qcd5 QcSG Qux Qn6 Qlp Qd27 Qd28 Qd2B Q5b QgQ Qcp QcLd QcPS QcPU QcPa.
Import QcPd QcPc QcPZ QcPY QkK Qq7 QQz QbZ Qac QaR.
Import QdN BBCopy Qaw Qb1 QaF Qcm FrameIterationWork Qa3 QbS QaG Qah Qcj Qbp QaP QaH Qbu Qai Qcc Qay QJ Qab QiV QcKd QdL QjV QcQ4 QcQ0 QcQ2 Qim Qi4 QcQ1 QcQ6 QY QG Qao Qar.
Import Qgs QcPg Qdv QaJ Qdl QcKW QcQC QoX QcNy QcNp QgA QhV QcQ3 QcQ8 QeJ Qan Qaz QkJ Qpd Qa2 Qgp Qww QAw Qb4 QfY.
Import QN QT Qam QZ Qa7 QmZ QQ Qbe Qr7 QaQ Qcr7 Qd18 QcKu Qau Qd2C Qd2D Qap QcrG.
Import Qa9 QaT Qd2F.
Import QdN BBCopy.
Import QhH QcS6 QaH QaJ Qd29 Qd2L Qd2M QcUo Qlp QcUk.
Import Qd2P QcU5 Qfp QeJ BBPc Qcm QkJ.
Import Qd2B QgA Qdl Qco Qvk Qru QkB QpF Qat.
Import Qq7 QaF FrameIterationWork QbS QbD QhV QXf Qd3 QlZ Qpn Qtw QdU QkK Qar.
Import QbDz Qe0 Qam Q3y.
Import Qjy.
Import QbX5 QbfE QbZ Qai Qby.
Import QbfJ QbnW.
Import QZ QVF QbCE.
Import SiteTracker.
Import Qc2Z Qd2K QbfL Qaw Qan QCi Qxd QbfG QDs QbfI QT QcK Qil QiK Qah QQ Qac QjF QJ Qsv QY QG Qas Qwr QaR Qau QoQ QkF QfI Qux Qlu QbWz Qgp Qap QaG Qbu QBh Qab QcKu Q5b QN Qa2 Qd2O Qd2N Qd2J Qd18 QdAT QdAU QcVf QcS4 QcRC QiM Qfb Qpd.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qcg0 Qd2J Qd2N QdAV QdAW QpX QcVg Qo7 QiM Qfb QcRC QcRD.
Import Qko QkB Qd2R Qd2J QcpC Qd1p Qd22 QdAO QdAZ QdAG QdAa.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Import QdAb Qedt.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yluw input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,reached driver head Yce x ->YbC x log) -> (forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav x) ->Yqx start(lower+1) ->Y1F start(lower+1) ->Yje3 start(lower+1) ->forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower+1<=clock y ->source_work YA YR(dec_clock x)=Some j ->Live x ->Live y ->YsA start bs pl rows n bo arr tx log buf msg fence first x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc -> ~Ye6 a op ->reached driver head Yz a ->List.In(w2n op)Yf2 ->Yfz a u bs tx msg fence first -> ((w2n op=60 \/List.In(w2n op)Yoi) ->YeD a) ->List.In(w2n op)Ypd ->forall N,tally x N ->tally y N.
Proof.
intros D start At U P Bound Geo Front Query Journal Tables Light LaunchReady CellsReady x y j Past On Run Next Ly W Lx Lvy Prot Head pc u op a NC Pc Site Fetch Call EndClock No Here Writer Move Copy Byte Orders.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(End:Yj y=Yj u)by(rewrite EndClock;reflexivity).
assert(TimeU:lower+1<=clock u)by(rewrite EndClock in Ly;exact Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Entry:Yj a=Yj x)by reflexivity.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Yme start x Yce(lower+1)M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena0.
assert(Arena:YZ a)by exact Arena0.
destruct(Yjg6 start x a bs pl rows n bo arr tx log buf msg fence first Entry Prot)as(root&stack&ev&rec&tail&l& [Nest Cx Xa Ca Ra Sa]).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof Prot as(Full&Old&Owned&Order&Store).
destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first Live At(fun z L=>ex_intro _ owns(conj(proj1(Tables z L))Query)))as(Selected&Cr&WarmHead&Launches&Quiet&Paid&Create).
pose proof(proj1(proj1 Head))as Bank.
pose proof Bank as(ev0&rec0&tail0&rt0&st0&Exec0&_&_&_&_&Buf0&_).
assert(Bufx:Yad x ev).
{ pose proof(proj1(proj1 Exec0))as E0;pose proof(proj1 Cx)as E1;unfold YF in E0,E1;rewrite E1 in E0;injection E0 as<-;exact Buf0. }
assert(Buffer:Yad a ev)by exact(Yem x a ev eq_refl Bufx).
assert(Xe:YaE x ev rec)by exact(YeG a x ev rec eq_refl(proj1 Xa)).
assert(Lh:Live x/\YhM start head bs pl rows n bo arr tx log buf msg fence first Live x)by exact(conj Lx Head).
assert(Aux:Yo4 bs tx msg fence first x/\Yp2 head bs msg x)by exact(conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head))))).
assert(Handlers:YiKS(w2n op)Yz a a ev rec tail).
{ destruct(classic(w2n op=244 \/w2n op=250))as[Kind|NQ].
{ exact(Quiet x y j Past On Run Next Ly Lh Bank W pc u op Pc Site Fetch Call NC EndClock No Writer Kind Arena ev rec tail root stack l Xa Nest Bufx Ra). }
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|NP].
{ exact(Paid x y j Past On Run Next Ly Lh Aux Bank W pc u op Pc Site Fetch Call NC EndClock No Writer Kind Arena ev rec tail root stack l Cx Xa Nest Bufx Ra). }
assert(Kind:w2n op=240 \/w2n op=245)by(clear -Byte NQ NP;cbn[Ypd List.In]in Byte;intuition congruence).
exact(Create x y j Past On Run Next Ly Lh Aux Bank W pc u op Pc Site Fetch Call NC EndClock No Writer Kind Arena ev rec tail root stack l Cx Xa Nest Bufx Ra). }
destruct(Launches x y j Past On Run Next Ly Bank W pc u op Pc Site Fetch Call NC EndClock No Writer Byte Arena ev rec tail root stack Cx Xe Nest Bufx)as(_&Route).
pose proof(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&Warm&Core&Links&Names).
pose proof(proj1 Names)as Jname.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a(dec_clock x)eq_refl Warm)as Ax.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Ax(proj1 Xa))as(_&Child&W1&W2).
pose proof Runtime as(_&_&_&_&_&_&_&Fit&Rt1&Rt2&_&_&Bs&Ts&_).
pose proof(YvM input ctxt s0 k a bs tx log D M Site Bs Ts Jname Fit)as KeyGap.
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail Cx(proj2(proj1 Head))Saved).
- exact(YuM head x bs tx msg fence first ev owns Query(proj1(Tables x Lx)) (YuQ head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))Cx Missing)). }
pose proof(Yfh bs tx msg fence first x a ev eq_refl Target)as Ta.
  destruct(Yhm input ctxt s0 k a D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Sa)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
assert(Bundle:Yjw a bs pl rows n bo arr tx log buf msg fence first ws kb(YnF a((ev,rec)::tail))).
{ refine(YBw a bs pl rows n bo arr tx log buf msg fence first _ ws item kb Sa _ Ra ltac:(lia)Cache).
destruct(YDa x a bs tx msg fence first eq_refl Owned)as(sel&Rt&All).
exists sel;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item) (YzZ x a msg eq_refl Old ev rec tail Ca p r J b len Item)). }
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb _ a Bundle)as(stamp&Pinned).
pose proof(Ya0 x a bs tx msg fence first eq_refl owns(proj1(Tables x Lx)))as Rx.
assert(Word:forall sel b len q,Y7 a bs tx msg fence first sel ->sel b len ->YD b len q ->w2n msg+176<=w2n b ->memory u q=memory a q).
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
intros sel b len q Rs O C Lb.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|NQ].
{ refine(Qcg0.history_quiet_dispatch q input ctxt s0 k(lower+1)a u(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site Call TimeU Kind Fetch Fe Gap(proj1 Xa)Buffer Arena Runtime Layout Child W1 W2 _ _).
- unfold YD in C;lia.
- split;[reflexivity|exists sel;split;[exact Rs|split;[unfold YD in C;lia|exists b,len;exact(conj O C)]]]. }
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|NP].
{ refine(Yjsa sel b len q input ctxt s0 k(lower+1)a u(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site Call TimeU Kind Fetch Fe Gap(proj1 Xa)Arena Layout Child W1 W2 Buffer Runtime Ta Jname _ Rs O C After KeyGap Lb).
pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Selected head x y j At Past On Run Next Ly Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch Kind ev rec(proj1 Xa)Fe Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
intros h AtH En pre Prefix Time.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buffer Arena h pre AtH En Prefix Time))). }
assert(Kind:w2n op=240 \/w2n op=245)by(clear -Byte NQ NP;cbn[Ypd List.In]in Byte;intuition congruence).
pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(YiDx input ctxt s0 k(lower+1)D U P WarmHead Cr head x y j At Past On Run Next Ly Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch Kind Arena ev rec(proj1 Xa)Fe Gap Buffer)as Ready.
assert(Ctx:forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec)by(intros d e Kd Hit Eq;exact(proj1(proj2(Ready d e Kd Hit(reached_trans _ _ _ _ _ _ Site Hit)Eq)))).
destruct(Links bs tx Bs Ts)as(FieldsR&RowsR&_).
assert(Init:Yl a ev 168=Yl a msg 152)by(rewrite !Ybx;exact(f_equal panSem.Word(proj1 Child))).
assert(Link:YjZ a msg 152).
{ destruct Ax as(c&cr&r&t&_&_&_&_&_& (flr&Access) &L&H0).
intros h Ptr.
destruct(YyC a bs tx h msg fence first owns c flr r t Rx Ptr(Qx5.Yi5(dec_clock x)a flr c r t eq_refl Access)L H0)as(A&_&_&_&Raa&_).
change(memory(dec_clock x))with(memory a)in L;exists r;split;[rewrite A,L;apply Ybx|exact Raa]. }
exact(Yjse sel b len q root stack tail l input ctxt s0 k(lower+1)a u ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)D Rs O C Lb Fetch U P Site Kind Call TimeU Nest Xa Arena Buffer Layout Ta Ra Ctx Init Link Jname FieldsR RowsR). }
assert(Started:YF u ev \/(exists child,YF u child/\Yjs1 u child)).
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|NQ].
{ exact(YjtC input ctxt s0 k(lower+1)a u(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site Call TimeU Kind Fetch Fe Gap(proj1 Xa)Buffer Arena Runtime Layout Child W1 W2). }
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|NP].
{ refine(YjtB stamp ws kb _ root stack tail l input ctxt s0 k(lower+1)a u(w2n op)ev rec bs pl rows n bo arr tx log buf msg fence first D Work KeyGap(proj1 Work)Before After Pinned Ca Nest Xa U P Site Call TimeU Kind Fetch Fe Gap(proj1 Xa)Arena Layout Child W1 W2 Buffer Runtime Ta Jname _(ex_intro _ owns Rx)).
pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Selected head x y j At Past On Run Next Ly Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch Kind ev rec(proj1 Xa)Fe Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
intros h AtH En pre Prefix Time.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buffer Arena h pre AtH En Prefix Time))). }
assert(Kind:w2n op=240 \/w2n op=245)by(clear -Byte NQ NP;cbn[Ypd List.In]in Byte;intuition congruence).
pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(YiDx input ctxt s0 k(lower+1)D U P WarmHead Cr head x y j At Past On Run Next Ly Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch Kind Arena ev rec(proj1 Xa)Fe Gap Buffer)as Ready.
assert(Ctx:forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec)by(intros d e Kd Hit Eq;exact(proj1(proj2(Ready d e Kd Hit(reached_trans _ _ _ _ _ _ Site Hit)Eq)))).
destruct(Links bs tx Bs Ts)as(FieldsR&RowsR&_).
assert(Init:Yl a ev 168=Yl a msg 152)by(rewrite !Ybx;exact(f_equal panSem.Word(proj1 Child))).
assert(Link:YjZ a msg 152).
{ destruct Ax as(c&cr&r&t&_&_&_&_&_& (flr&Access) &L&H0).
intros h Ptr.
destruct(YyC a bs tx h msg fence first owns c flr r t Rx Ptr(Qx5.Yi5(dec_clock x)a flr c r t eq_refl Access)L H0)as(A&_&_&_&Raa&_).
change(memory(dec_clock x))with(memory a)in L;exists r;split;[rewrite A,L;apply Ybx|exact Raa]. }
exact(YjtE stamp ws kb _ root stack tail l input ctxt s0 k(lower+1)a u ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)D Work KeyGap(proj1 Work)Before After Pinned(ex_intro _ owns Rx)Fetch U P Site Kind Call TimeU Nest Xa Arena Buffer Layout Ta Ra Ctx Init Link Jname FieldsR RowsR). }
refine(Ylut start x a u y root stack ev rec tail l(lower+1)bs tx msg fence first Entry End Nest Cx Xa Route Started _(YDa x a bs tx msg fence first eq_refl Owned)Old Word Orders).
assert(Iter:Yj4Q start(lower+1)head x y j ev rec tail root stack).
{ unfold Yj4Q;split;[exact At|]. split;[exact Past|]. split;[exact On|]. split;[exact Run|]. split;[exact Ly|].
split;[exact W|]. split;[exact(Y9z(dec_clock x)x ev rec tail eq_refl Cx)|exact Nest]. }
intros q Q.
exact(Yje5 start head(lower+1)bs pl rows n bo arr tx log buf msg fence first Live CellsReady At(fun z L=>ex_intro _ owns(conj(proj1(Tables z L))Query))x y j ev rec tail root stack Iter Next Lx Head pc u op Pc Site Fetch Call NC EndClock No Writer Byte Arena q(frame_launch_cell a ev rec tail l q Fe Gap Xa Q)).
Qed.
End Qedx.
Module Qedy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QkZ QaB Qbxl QaMn QZ Que QT Qag Q8e Qcu Qmt Qap QfB Qam QaG Qd0 QQ Qac Qay Qaf QJ Qbv Q3y Qmi Qny QN Qao QaT Qjf Qae QaA Qad.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QN QT QU Qam QZ Qny Qa7 QmZ QQ Qae Qad Qbe Qr7 Qaa QaA QaQ.
Import list.
Import QaB Qd25 QCn QaQ Qcr7 Qd26 Qny QaG Qag Qcu Qd0 QZ QT QU QE1 Qaa Qap QQ Qac Qab Qmi QN QDa QbAX Qae Qad QfB Qc0H QbEA QCo QaS QdA7 Qaj QbE9 Q3y Qbr QY Qbb Qau QNj QdAC QdA8 QdAD.
Import panSem.
Import QI8 QdAE QbAq QbAX.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qedt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque evaluate Yi guestAst.
  Definition union_site:=match Yu2 with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Definition Ylux:=match union_site with Call _ _ es=>es|_=>[]end.
Lemma Yluy(x:S)p ls rt child src:code x=Yi ->Ya x(strlit "child")child ->Yl x child 136=panSem.Word src ->QJ.entry_call x(strlit "htab_union_into")Ylux p ls rt ->FLOOKUP ls(strlit "src")=Some(ValWord src).
Proof.
intros C Ch Cell(vs&A&L&_).
change Ylux with[List.nth 0 Ylux(Const(n2w 0));panLang.Load One(QU.increment(strlit "child")(n2w 136))]in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval x(List.nth 0 Ylux(Const(n2w 0))))as[v0|];[|discriminate A].
destruct(eval x(panLang.Load One(QU.increment(strlit "child")(n2w 136))))as[v1|]eqn:E1;[|discriminate A].
pose proof(Qny.YsQ _ _ _ _ _ _ Ch Cell E1)as ->.
cbn[option.OPTION_BIND]in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as _<- _|discriminate L].
cbn[ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yluz(start s t:S)parent prec hp rv child ct count:mapped start ->YH parent ->YF start parent ->Yn start hp ->reached Ydt start YYl s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YcG s parent prec -> (forall l data cap,Yl s parent 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->YEW hp data cap) ->w2n prec+104<=w2n parent ->Yjr0 s parent ->w2n child+280<=w2n prec ->Ya s(strlit "child")child ->Yl s child 136=panSem.Word ct ->scratchStart<=w2n ct ->w2n ct+88<=w2n child ->Yl s ct 24=panSem.Word count ->w2n count<=QWI.Ykgo ->evaluate(YYl,s)=(Some(panSem.Return rv),t) ->YJd t parent<=YJd s parent+w2n count.
Proof.
intros M Fr Ev H0 At H Al Lim Pk Free0 RecGap OrdS Gc Cw Ct Lct Hct Cc Few Run.
pose proof YBF as BW;pose proof YjeG as BL.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Check:keeps_key(strlit "ev")YnL Ydt=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check At))Ev)as Evs.
destruct(YjqZ _ _ _ _ _ _ _ _ _ At Run)as(x1&u1&E1&A1&B1&Me1).
destruct(YjqZ _ _ _ _ _ _ _ _ _ A1 B1)as(x2&u2&E2&A2&B2&Me2).
destruct(YjqZ _ _ _ _ _ _ _ _ _ A2 B2)as(x3&u3&E3&A3&B3&Me3).
destruct(YjqZ _ _ _ _ _ _ _ _ _ A3 B3)as(x4&u4&E4&A4&B4&Me4).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq YoK Yu2,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydt start(Seq YoK Yu2)entry)in A4.
destruct(YdO YoK Yu2 _ _ _ ltac:(intros a b v E;exact(YfU YoK eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
assert(Men:mapped entry)by exact Ms.
assert(Pke:YcG entry parent prec)by(refine(YoF s entry parent prec Pk eq_refl _ _);intros;assumption||reflexivity).
pose proof(YhLX start entry mid parent prec hp M Fr Ev H0 Lim ALoop Pke Loop)as Pkm.
pose proof Pk as Pk0.
destruct Pk as(tab&keys&nodes&ord&tc&size&stride&T136&Ready&Order&Own&RecOrd&TabL&Clear).
destruct Own as(l&data&m&cap&LSlot& (D0&D8&D16) &Hi&Roof&Pos&Fit&End&Disj).
assert(Cs:cap<dimword 64)by(pose proof(w2n_lt l);lia).
pose proof(Free0 l data cap LSlot D0 D16 Cs)as Free.
pose proof Order as Order0;unfold YsR in Order0;destruct Order0 as(O1&O2&O3&O4&O5).
pose proof(TabL l LSlot)as TL.
pose proof Fr as(Pf&Rf&_);change(w2n parent+280<=2965299200)in Rf;change(scratchStart<=w2n parent)in Pf.
change(w2n Yy)with scratchStart in*.
set(P:=YTa s parent).
assert(Band:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a A;destruct(Yjr5 s parent prec a Pk0 Fr RecGap A)as[->|[(_&Q&_)|(b&len&Seg&In)]];[right;rewrite Yq by lia;lia|now right|left].
pose proof(YjrE s parent prec b len hp Pk0 H Seg)as Low;unfold YD in In;lia. }
assert(Sep:YiR P(YPQ l data cap)).
{ intros a A V;exact(YjrF s parent prec a l data cap hp Pk0 Fr RecGap H LSlot D0 D16 Cs ltac:(change(w2n Yy)with scratchStart in*;exact Hi)ltac:(lia)ltac:(lia)Free A V). }
set(R:=fun a:word 64=>P a \/a=(parent+n2w 88)%w \/a=(parent+n2w 136)%w \/ (exists i,List.In i[32;40;48;80] /\a=(tab+n2w i)%w) \/a=(child+n2w 136)%w \/a=(ct+n2w 24)%w).
assert(C136:w2n(child+n2w 136)%w=w2n child+136)by(apply Yq;lia).
assert(C24:w2n(ct+n2w 24)%w=w2n ct+24)by(apply Yq;lia).
assert(P136:w2n(parent+n2w 136)%w=w2n parent+136)by(apply Yq;lia).
assert(P88:w2n(parent+n2w 88)%w=w2n parent+88)by(apply Yq;lia).
assert(TabI:forall i,List.In i[32;40;48;80] ->w2n(tab+n2w i)%w=w2n tab+i)by(intros i I;apply Yq;cbn in I;intuition lia).
assert(BandR:forall a,R a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[A|[->|[->|[(i&I& ->)|[->| ->]]]]].
- exact(Band a A).
- right;rewrite P88;lia.
- right;lia.
- rewrite(TabI i I);right;lia.
- rewrite C136;right;lia.
- rewrite C24;right;lia. }
assert(DataHigh:scratchStart<=w2n data ->w2n tab+88<=w2n data).
{ intro Hd;exact(proj1(Clear l data cap LSlot D0 D16 ltac:(lia))Hd). }
assert(SepR:YiR R(YPQ l data cap)).
{ intros a[A|[->|[->|[(i&I& ->)|New]]]]V.
- exact(Sep a A V).
- destruct V as[(j&J&E)|(V1&V2)];[apply(f_equal(@w2n 64))in E;rewrite P88,Yq in E by(cbn in J;intuition lia);cbn in J;intuition lia|lia].
- destruct V as[(j&J&E)|(V1&V2)];[apply(f_equal(@w2n 64))in E;rewrite P136,Yq in E by(cbn in J;intuition lia);cbn in J;intuition lia|lia].
- destruct V as[(j&J&E)|(V1&V2)].
+apply(f_equal(@w2n 64))in E;rewrite(TabI i I),Yq in E by(cbn in J;intuition lia);cbn in I,J;intuition lia.
+rewrite(TabI i I)in V1,V2;destruct Free as[Free|Free];cbn in I;[|specialize(DataHigh Free)];intuition lia.
- assert(Low:w2n a<w2n child+280/\scratchStart<=w2n a)by(destruct New as[->| ->];[rewrite C136|rewrite C24];lia).
destruct V as[(j&J&E)|(V1&V2)].
+apply(f_equal(@w2n 64))in E;rewrite Yq in E by(cbn in J;intuition lia);cbn in J;intuition lia.
+destruct Free as[Free|Free];[|specialize(DataHigh Free)];lia. }
assert(OwnE:YjJ entry parent R).
{ exists l,data,m,cap;exact(conj LSlot(conj(conj D0(conj D8 D16))(conj Hi(conj Roof(conj Pos(conj Fit(conj End SepR))))))). }
pose proof(proj2(Yf8c start entry mid parent hp R M Fr Ev H0 Lim BandR(or_intror(or_introl eq_refl))ALoop OwnE Loop))as KeepR.
destruct(Yf73 YoK entry mid hp None ltac:(vm_compute;reflexivity)Men H Al Lim Loop Logic.I)as(cur&Hm&Am&Rm).
destruct(Yc4 _ _ _ _ _ _ Tail)as(b&Store&Next).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL1 _ _ _ _ _ _(YdQ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaG union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&Fin).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply Yqg in Fin;subst u4.
destruct(Yaz YA union_site b)as(j&Wk).
destruct(YCb _ _ _ _ _ Call Wk)as(vs&fn&ls&sh&val&fin&wk&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YN _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&_).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydt start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M AUbody)as Mn.
assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(Yf8V start en parent dst(proj1 M)Ev AUbody D)as(caller&_&Mem&_&Eq).
assert(Target:Yl en parent 136=panSem.Word dst).
{ unfold Yl;rewrite Eq,Mem;apply Qbv.loaded_word. } clear Eq Mem.
assert(P96:w2n(parent+n2w 96)%w=w2n parent+96)by(apply Yq;lia).
assert(Kn:forall a,w2n a<>w2n parent+96 ->memory en a=memory mid a).
{ intros a A;apply(Cell a);intros ->;exact(A P96). }
assert(Pkn:YcG en parent prec).
{ refine(YoF mid en parent prec Pkm De _ _).
- intros low Lw;unfold YaJ in*;rewrite Ge;exact Lw.
- intros a A;apply Kn;destruct(YfR6 mid parent prec cur a(YfC _ _ _ Pkm)Fr Hm A)as[->|[->|Lo]];lia. }
assert(Hn:Yn en cur)by(unfold Yn;rewrite Ge;exact Hm).
destruct Pkn as(tab' &keys' &nodes' &ord' &tc' &size' &stride' &T' &Ready' &Order' &_&_&_&Clear').
rewrite Target in T';injection T' as<-.
assert(dst=tab).
{ assert(Q:Yl en parent 136=Yl entry parent 136).
{ unfold Yl;rewrite Kn by lia;apply KeepR;right;right;now left. }
rewrite Target in Q;change(Yl entry parent 136)with(Yl s parent 136)in Q;rewrite T136 in Q;now injection Q. }
subst dst.
assert(TabS:forall i,List.In i[32;40;48;80] ->Yl en tab i=Yl s tab i).
{ intros i I;unfold Yl;rewrite Kn by(rewrite(TabI i I);cbn in I;intuition lia).
apply(KeepR _(or_intror(or_intror(or_intror(or_introl(ex_intro _ i(conj I eq_refl))))))). }
assert(SegS:forall bb len,YeY en parent bb len ->YeY s parent bb len).
{ intros bb len Seg;exact(Yjqa s en parent tab bb len Target T136(TabS 32 ltac:(cbn;tauto))(TabS 40 ltac:(cbn;tauto))(TabS 48 ltac:(cbn;tauto))(TabS 80 ltac:(cbn;tauto))Seg). }
assert(OrdEn:Yjr0 en parent).
{ refine(Yjr3 s en parent OrdS _);intros a A.
rewrite Kn;[exact(KeepR a(or_introl A))|].
destruct(Yjr5 s parent prec a Pk0 Fr RecGap A)as[->|[(_&_&t0&_&U1&U2&_)|(b0&len&Seg&In)]];[rewrite Yq by lia;lia|lia|].
pose proof(YjrE s parent prec b0 len hp Pk0 H Seg)as Low;unfold YD in In;lia. }
destruct OrdEn as(tab1&T1&S8&OT).
rewrite Target in T1;injection T1 as<-.
assert(Cb:Ya b(strlit "child")child).
{ unfold Ya;match type of Store with evaluate(?q,_)=_=>rewrite(QaN.Ybg(strlit "child")q ltac:(vm_compute;reflexivity)_ _ _ Store Logic.I)end.
rewrite(QaN.Ybg(strlit "child")YoK ltac:(vm_compute;reflexivity)_ _ _ Loop Logic.I).
unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cw. }
assert(Kc:Yl en child 136=panSem.Word ct).
{ unfold Yl;rewrite Kn by(rewrite C136;lia);rewrite(KeepR _(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Ct. }
assert(Kt:Yl en ct 24=panSem.Word count).
{ unfold Yl;rewrite Kn by(rewrite C24;lia);rewrite(KeepR _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact Cc. }
pose proof(Yluy b _ _ _ child ct(YN _ _(proj1 M)_ _ AU)Cb Kc Enter)as Src.
assert(Small:tc'<4194304)by(unfold YsR in Order';lia).
destruct(Qeds.Ylul en fin tab keys' nodes' ord' tc' size' stride' ct count val Mn D Small Ready' Src Kt Few Body)as(p0&q0&P0&Q0&Add).
assert(KeepT:Yl fin parent 136=panSem.Word tab).
{ unfold Yl;rewrite(YjqX en fin parent tab keys' nodes' ord' tc' size' stride' cur _(parent+n2w 136)%w Mn Fr D Ready' Order' Target Hn Am(proj2 Rm)Body);[exact Target|left;rewrite P136;lia]. }
pose proof(eq_trans Me1(eq_trans Me2(eq_trans Me3 Me4)))as Mt.
change(Yx(set_locals(locals b)fin))with(Yx fin)in Mt.
assert(Mem':memory t=memory fin)by exact(f_equal fst Mt).
rewrite(Ylun fin t parent(fun a _=>f_equal(fun h=>h a)Mem')).
rewrite<-(Ylun s en parent).
- unfold YJd;rewrite Target,KeepT,P0,Q0;exact Add.
- intros a A;rewrite Kn;[exact(KeepR a(or_introl A))|].
destruct(Yjr5 s parent prec a Pk0 Fr RecGap A)as[->|[(_&_&t0&_&U1&U2&_)|(b0&len&Seg&In)]];[rewrite Yq by lia;lia|lia|].
pose proof(YjrE s parent prec b0 len hp Pk0 H Seg)as Low;unfold YD in In;lia.
Qed.
Theorem Ylv0(s t:S)parent prec child hp bs tx msg fence first ct count:mapped s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YcG s parent prec ->Ykl s bs tx msg fence first parent ->w2n prec+104<=w2n parent ->Yjr0 s parent ->w2n child+280<=w2n prec ->Yl s child 136=panSem.Word ct ->scratchStart<=w2n ct ->w2n ct+88<=w2n child ->Yl s ct 24=panSem.Word count ->w2n count<=QWI.Ykgo ->evaluate(Ydt,s)=(None,t) ->YJd t parent<=YJd s parent+w2n count.
Proof.
intros Ms Fr Gap Ev Ch H0 Al0 Lim0 Pk Res RecGap OrdS Gc Ct Lct Hct Cc Few Run.
pose proof YBF as BW;pose proof YjeG as BL.
pose proof(YbOB Ydt s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(Yaz YA Ydt s)as(k&W).
destruct(YCb _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&Lk&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=YaxT s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
assert(Sep0:YaLB parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:Ya en(strlit "child")child)by(unfold Ya,en,YaxT;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfR9 en z parent child rv(proj1 Me)Evc Chc Sep0)as(u&last&Cut&Mz&Gz&Dz&Bz&Cu&_&At&_).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia.
- intros i I;apply(Ycr en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(reached_trans _ _ _ _ _ _ Visit At)as Au.
destruct(YfR1 s u parent child YYl(proj1 Ms)Ev Ch Sep0 Au ltac:(vm_compute;reflexivity))as(Keep&G&Lc&_).
pose proof(YbH _ _ _ _ Au)as Dom.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply Yq;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->memory u a=memory s a).
{ intros a A;apply Keep;intros i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:memory u(parent+n2w 136)%w=memory s(parent+n2w 136)%w).
{ apply Keep;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H88:memory u(parent+n2w 88)%w=memory s(parent+n2w 88)%w).
{ apply Keep;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals u))by(intros low Lw;unfold YaJ in*;rewrite G;exact Lw).
assert(Pku:YcG u parent prec).
{ refine(YoF s u parent prec Pk Dom Mono _).
intros a A;destruct(YfR6 s parent prec hp a(YfC _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact H88|exact H136|apply Num;now left]. }
assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact H0).
change(w2n Yy)with scratchStart in*.
pose proof Pk as Pk0.
destruct Pk as(tab&keys&nodes&ord&tc&size&stride&T136&Ready&Order&Own&RecOrd&TabL&Clear).
unfold YsR in Order;destruct Order as(O1&O2&O3&O4&O5).
assert(Tl:w2n tab+88<=w2n parent)by lia.
destruct Own as(l&data&m&cap&LS& (V0&V8&V16) &Lh&Lp&_&_&Le&_).
assert(Th:scratchStart<=w2n tab)by lia.
assert(TabS:forall i,i<=80 ->Yl u tab i=Yl s tab i).
{ intros i I;unfold Yl;apply Num;left;rewrite Yq by lia;lia. }
pose proof(Yluz s u last parent prec hp rv child ct count Ms Fr Ev H0 Au Hu Al0 Lim0 Pku)as Rows.
assert(Cu0:forall a,YTa s parent a ->memory u a=memory s a).
{ intros a A.
destruct(Yjr5 s parent prec a Pk0 Fr RecGap A)as[->|[(_&_&t0&_&U1&U2&_)|(b0&len&Seg&In)]];[exact H136|apply Num;left;lia|apply Num;left].
pose proof(YjrE s parent prec b0 len hp Pk0 H0 Seg)as Low;unfold YD in In;lia. }
assert(Post:YJd last parent<=YJd u parent+w2n count).
{ apply Rows;clear Rows.
- intros l1 d1 c1 L1 D1 E1 B1.
unfold Yl in L1;rewrite H88 in L1;unfold Yl in LS;rewrite LS in L1;injection L1 as<-.
assert(Li:forall i,i<=16 ->memory u(l+n2w i)%w=memory s(l+n2w i)%w)by(intros i I;apply Num;left;rewrite Yq by lia;lia).
unfold Yl in D1,E1;rewrite Li in D1,E1 by lia.
unfold YEW;change(w2n Yy)with scratchStart.
destruct(N.lt_ge_cases(w2n d1)scratchStart)as[Sm|Hd0];[left|now right].
destruct(Res l d1 c1 LS D1 E1 B1 Sm)as(_&owns&Rt&O).
pose proof Rt as(h&_&_&_&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(h=hp)by(unfold Yn in H0,Hh;rewrite Hh in H0;now injection H0);subst h.
exact(proj2(proj2(Bnd d1(8*c1)O))).
- exact RecGap.
- exact(Yjr3 s u parent OrdS Cu0).
- exact Gc.
- exact Lc.
- unfold Yl in*;rewrite Num;[exact Ct|left;rewrite Yq by lia;lia].
- exact Lct.
- exact Hct.
- unfold Yl in*;rewrite Num;[exact Cc|left;rewrite Yq by lia;lia].
- exact Few.
- exact Cut. }
rewrite(Ylun s u parent Cu0)in Post.
rewrite(Ylun last _ parent);[exact Post|intros a _;cbn[set_locals memory];now rewrite Mz].
Qed.
End Qedy.
Module Qedz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import asm.
Import alignment.
Import SourceAllocation.
Import extra.
Import alist.
Import SourceSemantics Parameters.
Import Parameters.
Import SourceSemantics.
Import Qia QcR9 QcPL Qbxv QbwB Qaw Qhh Qah QcQG Qih QrY QrW Qd2 QaQ Qcj Qbp QaH Qai QY QG.
Import QcQT QcQU.
Import SiteTracker.
Import Q9b Qau QcQq QhD QPW.
Import QtL QAJ QcQz QfL QjJ QiV Qaa Qan QcR8 QcQr QgA Qaz QIa Qc0E Qc0F Qtl Qup.
Import QuE QcE Qas QZ Qdv Qgp Qcs Qcm FrameIterationWork Qa3 Qap QfB QbJ QaX QaP QQ Qbu Qac QCW Qct QJ Qab Qk4 QcQp QcR0 Qmi QN Qa2 Qs7 Qcp.
Import QcQx QcR1 QcRB QcQv Qbgx QcQM QcQK QbAX QUO Qkh Qc04 Qm4 QdAC QdAE QdAG QdAh Qd18 QdAg QdAi.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdAj Qedt Qedy.
Local Opaque evaluate Yi guestAst.
  Theorem Ylv1(x y:S)child rec parent prev rest root stack bs tx msg fence first:nested_frames root stack((child,rec)::(parent,prev)::rest) ->scratchStart<=w2n prev -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YcG x p r) ->YGe x parent prev ->Ya9 y parent prev ->Yeu x y parent prev ->YjtX x y parent -> (forall p r,List.In(p,r)rest ->YhL4 x y p) ->YjtZ x y child rec parent prev bs tx msg fence first(YTa x parent) ->Yjr1 x((parent,prev)::rest) ->YcG x child rec ->Y5D y((parent,prev)::rest)<=Y5D x((child,rec)::(parent,prev)::rest).
Proof.
intros N Low Packets Log St Obs Bank Park Kept Os PkC.
destruct(Ymh _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaK _ _ _ Sub)as((_&Gap&_) &_).
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Older:Y5D y rest=Y5D x rest).
{ apply Yluo;intros p r I;apply Ylun;intros a A.
destruct(Ymh _ _ _ _ _ Sub p r I)as(Ab&Frp).
assert(Gp:w2n r+104<=w2n p)by exact(proj1(proj2(Yjr8 _ _ _ _ _ _ _ Sub I))).
assert(High:w2n parent+280<=w2n a ->memory y a=memory x a).
{ intro H;apply Obs;split;[now right|intros ->].
rewrite Yq in H by(pose proof(w2n_lt parent);lia);lia. }
destruct(Yjr5 x p r a(Packets p r(or_intror I))Frp Gp A)as[E|[(Lo&_)|(b&len&Seg&C)]].
- apply High;rewrite E,(frame_offset p 136 Frp)by lia;lia.
- apply High;lia.
- exact(Park p r I b len Seg a C). }
change(YJd y parent+Y5D y rest<=YJd x child+(YJd x parent+Y5D x rest));rewrite Older.
enough(YJd y parent<=YJd x parent+YJd x child)by lia.
pose proof(Os parent prev(or_introl eq_refl))as Ox.
destruct Kept as[(W&_)|(u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Fu&Lu&E& (W&Wc) &B1&B2& (Fz&Lz) &Suf&_)].
{ rewrite(Ylun x y parent W);lia. }
pose proof(Yjr3 x u parent Ox W)as Ou.
pose proof(proj1(proj1 I))as Au.
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
pose proof PkC as(ct&keys&nodes&ord&tcap&size&stride&P136&Ready&Order&_&RecOrd&_).
pose proof(proj1(proj2 Fc))as RoofC;change scratchEnd with 2965299200 in RoofC.
destruct(QWI.Ykgp x child ct keys nodes ord tcap size stride Ready Order ltac:(lia))as(count&Cell&Few).
pose proof Order as Order0;unfold QDa.YsR in Order0;destruct Order0 as(O1&O2&O3&O4&O5).
change scratchStart with 2952790016 in*.
assert(Uc:Yl u child 136=panSem.Word ct).
{ unfold Yl;rewrite Wc;[exact P136| |].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Ut:Yl u ct 24=panSem.Word count).
{ unfold Yl;rewrite Wc;[exact Cell| |].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);cbn in J;intuition lia. }
pose proof(Ylv0 u z parent prev child hp bs tx msg fence first ct count M Fr ltac:(lia)Au Ch Ptr Al Limit Fu Lu Gap Ou ltac:(lia)Uc ltac:(change scratchStart with 2952790016;lia)ltac:(lia)Ut Few E)as Oz.
rewrite(Ylun x u parent W)in Oz.
assert(Kc:YJd x child=w2n count)by(unfold YJd;rewrite P136,Cell;reflexivity).
rewrite Kc.
destruct(Yf74 u z hp M Ptr Al Limit E)as(stop&Hz&_&_&Lz2).
rewrite(Ylun z y parent);[exact Oz|intros a A;apply Suf].
destruct(Yjts z parent prev Fz Fr Low Gap Lz)with(a:=a)as[(b&len&Seg&C)|Sc];[|exact A| |now right].
- intros base cap Hb Hc.
destruct St as(_&_&_&b0&sp&c0&fp&top&Pb&_&Pc&_&_&_&Top&_).
assert(Same:forall i,List.In i[8;232] ->Yl z parent i=Yl y parent i).
{ intros i J;rewrite(B2 i J),(B1 i J);symmetry;exact(Bank i J). }
rewrite(Same 8 ltac:(cbn;tauto)),Pb in Hb;rewrite(Same 232 ltac:(cbn;tauto)),Pc in Hc.
injection Hb as<-;injection Hc as<-;exact Top.
- left;destruct(YjrE z parent prev b len stop Fz Hz Seg)as(Roofz&Lim).
exists stop;split;[exact Hz|split;[exact Lim|unfold YD in C;lia]].
Qed.
Theorem Ylv2 input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->YbW bs tx log bo arr floor ->forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->Yb4 start x ->YbS(dec_clock x)y j ->Yv2 start x ->YtB x msg ->Ytn x bs tx msg fence first ->Yu7 x ->YbC x log ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->Yav x ->Yo4 bs tx msg fence first x ->YiKM x y bs pl rows n bo arr tx log buf msg fence first ->Y8e x ->forall N,tally x N ->tally y N.
Proof.
intros D start Layout U P Res H Low Addr Geo x y j Pre On Run Ony Time Bx Step Full Floor Own Order Jx Warm Links Keys Sites Os N0 Few0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Qaw.Yaa _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(Yck head x Pre)))as Mx.
destruct(Res head x y j H Pre On Run Ony Step Time Bx)as(SO&SM&CB).
pose proof(YiKE input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Time Bx Step)as Support.
pose proof(YiJN input ctxt s0 k(cut+1) (clock y)D U P Time)as Get.
pose proof(YiJJ input ctxt s0 k D)as Clear.
destruct(YiFT input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Time Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeu x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaC x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
destruct(Ymh _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as Nn.
inversion Nn as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaK _ _ _ Sub)as((_&Gap&_) &_).
assert(LowPrev:scratchStart<=w2n prev)by(pose proof(proj1 Fc);lia).
assert(St:Ya9 y parent prev)by exact(conj R5(conj R6(conj E R8))).
assert(Bank:YjtX x y parent).
{ intros i I;unfold Yl;apply W;right;exists i;split;[cbn in I|-*;tauto|reflexivity]. }
destruct(proj2 Full _ _ _ C)as((_&_& (PkC&Packets&_) &_) & (l&Place&Slot) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
assert(Log:YGe x parent prev)by exact(ex_intro _ l(conj Slot Place)).
  assert(Park:forall p r,List.In(p,r)rest ->YhL4 x y p).
{ destruct(YiKN start x y j bs pl rows n bo arr tx log buf msg fence first floor M Base Low Jx Mx Bx Full Own Floor Warm Addr Links Geo Run Ony Step Keys Sites Get Clear SO Support child rec parent prev rest C Fr ltac:(lia)St Obs Before)as(_&Paths).
assert(Eff:YiIQ x y bs tx msg fence first parent prev rest).
{ destruct Paths as[(Span&Pass)|(u&z&pl1&rows1&n1&bo1&arr1&log1&builder&M1&Ch1&I&Call&Prefix&Suffix&Pass&End)].
- exact(YiIV x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(YiIW x u z y child rec parent prev rest bs pl1 rows1 n1 bo1 arr1 tx log1 builder msg fence first C Floor Own Order Fr ltac:(lia)Before M1 Ch1 I Call Prefix Suffix Pass End). }
exact(proj1(proj2 Eff)). }
assert(Kept:YjtZ x y child rec parent prev bs tx msg fence first(YTa x parent)).
{ refine(Yjtr start x y j bs pl rows n bo arr tx log buf msg fence first floor M Base Low Jx Mx Bx Full Own Floor Warm Addr Links Geo Run Ony Step Keys Sites Get Clear SO Support child rec parent prev rest(YeY x parent)(YTa x parent)C Fr ltac:(lia)St Obs Before _ _ _ _).
- destruct Own as(owns&Rt&Seg);exists owns;split;[exact Rt|].
intros b len I;exact(Seg child rec _ C parent prev(or_intror(or_introl eq_refl))b len(or_introl I)).
- intros a A;refine(Yjts x parent prev Before Fr LowPrev Gap Log _ a A).
intros base cap Hb Hc.
destruct St as(_&_&_&b0&sp&c0&fp0&top&Pb&_&Pc&_&_&_&Top&_).
rewrite(Bank 8 ltac:(cbn;tauto)),Hb in Pb;rewrite(Bank 232 ltac:(cbn;tauto)),Hc in Pc.
injection Pb as<-;injection Pc as<-;exact Top.
- intros count Nm Pos b len I.
exact(proj2(Sites child rec parent prev rest C Fr ltac:(lia)St Obs Before count Nm Pos)parent prev(or_introl eq_refl)b len I).
- intros b len I;exact(Floor child rec _ C parent prev(or_intror(or_introl eq_refl))b len(or_introl I)). }
pose proof(Ylv1 x y child rec parent prev rest root _ bs tx msg fence first N LowPrev Packets Log St Obs Bank Park Kept(fun p r I=>Os child rec _ C p r(or_intror I))PkC)as Oy.
assert(Ct:YaC y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T0);injection T0 as<- <- <-.
exact(YqU x y parent prev _ _ More(proj1(Yra _ _ _ _ _ Sub))Obs). }
intros e r tl Cy;rewrite<-(YGw y _ _ _ _ _ _ Ct Cy);exact(N.le_trans _ _ _ Oy(Few0 child rec _ C)).
Qed.
End Qedz.
Module Qee0.
Import Q6T QcY3 QBs QBj QpH QmH.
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
Import Qas QT Qj5 Qbp QaP QaH QJ QcYu QcXG Qo7 QhK QgQ QpX QcU5 QpB QfF QN Qab Qlj QqC Qlp Qoo QfI QqH QcYI QcYv Q7R QcQ2 Qa3 QcSA QcSB QcSM QcUs QcUr QiV Qn6 Q5b Qpn Qi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QhK QN Qgs Qqt Qas Qbp Qab QcSY QaP Qa3 QcJ Qo7 Qat.
Import QT SiteTracker.
Import QcQD QcQF QhV Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qdl Qa3 Qbp QaP QaH Qbu QJ Qab QiV QgQ Qn6 QcKY Qpn Qi4 QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qj5 FrameIterationWork Qa3 Qbp QaP QaH Qbu QJ Qab QgQ QcKu QN Qa2.
Import BBCopy.
Import BBPc.
Import QiV Qas QcRr Q4P QcRD QcRC QcS4 QbWz QcS6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgp FrameIterationWork Qa3 Qbp QaP QaH Qbu QJ Qab QgQ Q5b QcS7 QN.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qbmi FrameIterationWork Qa3 Qdc Qbp QaP QaH QJ QcXD QfF QN Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qgp Qbu QBh QcKu QN Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbxv QbwB Qc04 Qgp FrameIterationWork Qa3 Qap Qbp QaP QaH Qbu QJ QcQG QN.
Import SiteTracker QhD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qcs FrameIterationWork Qa3 Qap QaQ QaX Qbp QaP QaH QJ Qab QcQp QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qj5 FrameIterationWork Qa3 Qbp QaP QaH Qbu QJ Qab QgQ QcKu QN Qa2.
Import BBCopy.
Import BBPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qbu Qab QcKu Q5b QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QbWz Qgp Qap Qpd Qbu QBh Qab QcKu Q5b QN Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgp Qbu QJ Qab QcKu Q5b QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbld Qbu Qab QcKu Q5b QN Qat.
Import QT SiteTracker.
Import QcQD QcQF QhV Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qdl Qa3 Qbp QaP QaH Qbu QJ Qab QiV QgQ QcKY Qpn Qi4 QN.
Import QcQG QcS7 QcS4 QcS6 QcQD Qoo QcKu QfI Qo7 QpX Q5b Qn6 QcSA QdAL QdAM QsG QcU6 QcTS.
Import FrameIterationWork QeG Qd22 QdAG QdAb QdAe QdAj.
Open Scope N_scope.
Import QdAk Qedt Qedu Qedw Qedx Qedz.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  End Qee0.
Module Qee1.
Import Q6T QcY3 QBs QBj QpH QmH.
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
Import Qas QT Qj5 Qbp QaP QaH QJ QcYu QcXG Qo7 QhK QgQ QpX QcU5 QpB QfF QN Qcp Qab Qlj QqC Qlp Qoo QfI QqH QcYI QcYv Q7R QcQ2 Qa3 QcSA QcSB QcSM QcUs QcUr QiV Qn6 Q5b Qpn Qi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QhK QN Q3F Qgs Qqt Qas Qbp Qab QcSY QaP Qa3 QcJ Qo7 Qat.
Import QT SiteTracker.
Import QcQD QcQF QhV Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qdl Qa3 Qbp QaP QaH Qbu QJ Qab QiV QgQ Qn6 QcKY Qpn Qi4 QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qj5 FrameIterationWork Qa3 Qbp QaP QaH Qbu Qb4 QJ Qab QgQ QcKu QN Qa2.
Import BBCopy.
Import BBPc.
Import QiV Qas Qcp QcRr Q4P QcRD QcRC QcS4 QbWz QcS6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgp FrameIterationWork Qa3 Qbp QaP QaH Qbu Qb4 QJ Qab QgQ Q5b QcS7 QN.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qbmi FrameIterationWork Qa3 Qdc Qbp QaP QaH QJ QcXD QfF QN Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qgp Qbu QBh QcKu QN Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbxv QbwB Qc04 Qgp FrameIterationWork Qa3 Qap Qbp QaP QaH Qbu QJ QcQG QN.
Import SiteTracker QhD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qcs FrameIterationWork Qa3 Qap QaQ QaX Qbp QaP QaH QJ Qab QcQp QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qj5 FrameIterationWork Qa3 Qbp QaP QaH Qbu Qb4 QJ Qab QgQ QcKu QN Qa2.
Import BBCopy.
Import BBPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qbu Qab QcKu Q5b QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QbWz Qgp Qap Qpd Qbu QBh Qab QcKu Q5b QN Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgp Qbu QJ Qab QcKu Q5b QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbld Qbu Qab QcKu Q5b QN Qat.
Import QT SiteTracker.
Import QcQD QcQF QhV Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qdl Qa3 Qbp QaP QaH Qbu QJ Qab QiV QgQ QcKY Qpn Qi4 QN.
Import QcQG QcS7 QcS4 QcS6 QcQD Qoo QcKu QfI Qo7 QpX Q5b Qn6 QcSA QdAL QdAM Qlp Qol QcbK QcbL QhO Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas FrameIterationWork Qa3 QaP QaH Qb4 QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp QT QnK Qoi QoJ Qq6 QiV QsG QcU6 QcTS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqg QcdG Qx9 QhO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcei QcgJ Qqc Qp7 Qp5 Qp6 Q3F QdAL QdAM QdAN.
Import HostMemory.
Import ListNotations.
Import Qedt Qee0.
Import HostMemory.
Local Opaque evaluate Yi guestAst.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yav x) /\Ycs x.
  End Head.
End Qee1.
Module Qee2.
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
Import SourceSemantics Parameters.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import ffi.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qap.
Import SiteTracker.
Import Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab Qng QN.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QtX.
Local Opaque evaluate Yi guestAst.
  End Qee2.
Module Qee3.
Import QcTQ QhQ QcTT QcTV QcTS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng Qaa QaG SiteTracker QbF QY Qx4.
Import Qwz QVF QQi Qag Qcu QiB QT Qap Qai Qna Qaf QJ Qab Qck QN QG Qb0 Qil QiK QeW QQ Qah Qac QmD QjF.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai Qaf QJ QY QN QG Qap QaG QjF QcK.
Import Parameters.
Import extra.
Import QeW Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qck Qb0 Qab QbF.
Import Qil SiteTracker.
Import QiK Qaa QjF QaG QQ Qdx QG QJ Qaf QN QT QY QVF Qap Qag Qcu Q8R QmV QbR5 QQi.
Import list.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qcu Qag Qap QG QJ Qaf QN QT QY Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qaa Qna Qng Qn2 QnN QjF QiK.
Import QdAO QdAQ QcTY QwM QbP QaH Qa2 QkR.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Quf.
Local Opaque evaluate Yi guestAst.
Import QdAR Qedt.
Local Opaque evaluate Yi guestAst.
  Theorem Ylv3 input ctxt s0 k lower head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->Yoy head ->tally head 0.
Proof.
intros D start U P Setters Rows Sites At Time Root ev rec tail(Ev&Cur&Spill).
destruct Root as(p0&r0&E0&R0&Tag);change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Ev in E0;injection E0 as<-;rewrite Cur in R0;injection R0 as<-.
pose proof(YmQ head ev rec _ Spill _(spill_root head ev rec Tag))as Eq0;injection Eq0 as ->.
change(YF head ev)in Ev.
pose proof(proj1(Ym0 start lower(lower+1)ltac:(lia)Rows))as Auth.
pose proof(YiQY input ctxt s0 k lower D U P(proj2 Rows))as Auth136.
pose proof(YiQX input ctxt s0 k lower D U P(proj2 Rows))as Fields.
pose proof(YiQU input ctxt s0 k lower D U P Setters(YiQW input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields))as OpF.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
destruct(YcN7 _ _ C At)as(x&y&Cl&Cy&Xt&Call&End).
assert(Cx:=YN _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YF in Ev;rewrite Eq in Ev,Cur.
rewrite(Yao _ _(proj1 active_writer_table)(Qck.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yao _ _(proj2 active_writer_table)(Qck.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(YiQc input ctxt s0 k x lower D U P Setters Auth136(proj2 Rows)OpF ltac:(lia)Xt)as(ev' &rec' &l&Evx&Curx&Fr&Rlow&Gap&Px&Where&Pl&L88).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Evx in Ev;injection Ev as ->.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Curx in Cur;injection Cur as ->.
pose proof(Ye8 input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Scr:forall a,YeP x ev a ->scratchStart<=w2n a)by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(Out:forall a,YeP x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a)by(intros a A;destruct(Where a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
assert(Bound:forall a,YeP x ev a ->w2n rec<=w2n a)by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
pose proof(YI _ _ _ _ Call Mx)as My.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Keep:Yjs0 x y ev).
{ refine(YjsJ input ctxt s0 k x y ev rec D M Xt Call Empty Evx Curx Fr Gap Rlow Px Scr Out _).
intros entry en MG Act2 Here FrameX Frame r z Run Good Z a A.
refine(YiQe input ctxt s0 k(lower+1)x en r z ev rec D U P(YiC _ _ Setters)Auth Sites _ Xt Evx Curx(reached_trans _ _ _ _ _ _ Act2 Here) (eq_trans Frame FrameX)Run Good _ a _);[lia|lia|].
destruct A as[Own|[-> | ->]];[exact(Bound a Own)|rewrite Off by lia;lia|rewrite Off by lia;lia]. }
destruct(YjsF input ctxt s0 k x lower D U P Setters Auth136(proj2 Rows)ltac:(lia)Xt)as(e&E&O).
rewrite Evx in E;injection E as<-.
destruct(Yjs3 x y ev Keep O)as(tab&keys&ord&_&T&_&Z&_).
change(YJd head ev+0<=0).
rewrite(Ylun y head ev(fun a _=>f_equal(fun m=>m a)(f_equal fst End:memory head=memory y))).
unfold YJd;rewrite T,Z;change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qee3.
Module Qee4.
Import QhD QZ Qgp Qcs QzL Qap QaG QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ Qd9.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW Qhb Qgs Qee QCY.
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
Import QAk QBO Qgr QeW QcJ QoX Qsm QzJ QN QEG QE7 QGh QaH.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl Qa2 QFR QGU QHQ Qdx Qcg QHI QIO QrP QsJ.
Import QrP QsJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnv QdUL QdUM QdUN QdUO QdUR QdUW QdUX Qdxe Qdxi Qdxl.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap QaG Qa2 Qby Qup Qmv Qwr QJs Qab QZ QT QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQc QN QaT.
Import words alignment.
Import QcQb QZ QT Qcs Qap QaG QJ QcQl QN Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qbvw Qdl QbF Qbe QiN QN QT QJ QaM Qdc QaX QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT QZ.
Import panSem.
Import Qas QT QJ Qab QN QaT Qnu Qap Qa9 Qat QbaY.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Q7X Qas QZ QT Q7l Qcs Qap QaG QJ Qab QcX1 QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN Qa2 Qby QjJ Qcp4 Qcp2.
Import QiV SiteTracker QbRb Qwa.
Import Qcp2 QaQ Qap QRk QF4 Qe0 QtL QaG Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp Qug Q9b.
Import QdKz Qsu QCY QN QT QJ QZ QbX QeW QsG SiteTracker FrameIterationWork.
Import Qd9 Qcp6 Qsp Qfl.
Import QHI QsJ QHQ QGU Qedt Qee0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition key_budget:N:=YFk+196.
Definition Ylv4:N:=Eval vm_compute in key_budget/98.
Definition counted(s:state 64 HostMemory.HostMemory):=exists N n l b,tally s N/\Yfx s n/\frames s l/\(b=98 \/b=0/\cold s) /\98*N+n+98*N.of_nat l+b<=key_budget.
Lemma Ylv5(s t:state 64 HostMemory.HostMemory)fr:memory t=memory s ->Y5D t fr=Y5D s fr.
Proof. intro Me;induction fr as[|(p,r)fr IH];[reflexivity|change(YJd t p+Y5D t fr=YJd s p+Y5D s fr);rewrite IH;unfold YJd,Yl;rewrite Me;reflexivity]. Qed.
Lemma Ylv6(s t:state 64 HostMemory.HostMemory)N:memory t=memory s ->globals t=globals s ->tally s N ->tally t N.
Proof.
intros Me G T ev rec tail(E&R&C);rewrite(Ylv5 s t _ Me);apply T.
split;[unfold YF in*;rewrite<-G;exact E|split;[rewrite<-G;exact R|exact(Qhb.Yhj t s ev rec _(eq_sym Me)C)]].
Qed.
  End Qee4.
Module Qee5.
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
Import QaP QeQ QU QbM QT QN QaN Qds QeC Qm0 QGO QFy Qhc QGt QcQ QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import words.
Import QT QN QU Qny QQ QaDz Qdo QaN Qef.
Import Parameters.
Import QnC Qat Qcz Qcg QbM QJ QcQ Qedi.
Import alignment.
Import Qat Qa9 QQ QJ QU QT QN QEH QnC Qap Qef Qab QE1 Qedi Qedn Qedp QiA Qedq.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import Qedr Qee4.
  Definition Ylv7(r n:N):N:=16157*r+89*(n*r+r*r).
Lemma Ylv8 r n m p:YluP n m p ->80+p+Ylv7 r m<=Ylv7(r+1)n.
Proof.
unfold Ylv7,YluP,YluO;intros[(C& [->|[->|(-> & ->)]])|(C& ->)];rewrite ?N.mul_add_distr_l,?N.mul_add_distr_r,?N.mul_1_r,?N.mul_1_l;lia.
Qed.
Definition Ylv9:N:=Eval vm_compute in 16157*Ylv4+89*(Ylv4*(Ylv4+1)).
Section Loop.
Context {F:Type} (start:state 64 F) (tab ks ns os:word 64) (c size stride rate:N).
Local Abbreviation root:=(Yh guestFn_htab_union_into).
Hypothesis Code:code start=Yi.
Hypothesis Dst:Ya start(strlit "dst")tab.
Hypothesis Origin:c<4194304.
Hypothesis Rate:96<=rate.
Local Abbreviation ready:=(fun(s:state 64 F)n=>Qedp.holds tab ks ns os c size stride s n).
Theorem YlvA s count n:reached root start union_scan s ->mapped s ->has_heap s ->ready s n ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->Ycl rate s union_scan(4+Ylv7(YD3 count)n).
Proof.
intros A M H Hs Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCg).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)v=>(reached root start union_scan st/\mapped st/\has_heap st) /\Ya st bound count/\exists i m,Ya st index_key i/\ready st m/\v=Ylv7(YeS count-YeS i)m).
refine(alive_potential rate Inv scan_guard body eq_refl _ _ _ _ s _(N.le_refl _)_).
- intros st v flag u k((R&Ms&Hp) &Nval&i&m&Ival&Hm& ->)G NZ Live B Work.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
pose proof G as Gd;cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:YeS i<YeS count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
pose proof(YhI index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YO9 i 1(YeS count)Lt ltac:(rewrite N.add_0_r;unfold YeS;apply N.mod_lt;discriminate))as Step.
pose proof(Ylug tab ks ns os c size stride ltac:(first[exact Origin|lia])_ _ Hm)as(Z&Lm).
destruct(Yluc start tab ks ns os c size stride rate Code Dst ltac:(first[exact Origin|lia])Rate(dec_clock st)u k m Z Hm(reached_child _ _ _ _ _ _ R(while_body_run scan_guard body st flag Gd NZ ltac:(lia)))Ms B Work)as(m' &p&Hu&Cost&Paid).
pose proof(Ylug tab ks ns os c size stride ltac:(first[exact Origin|lia])_ _ Hu)as(_&Lu).
change(room(dec_clock st))with(room st)in Paid.
pose proof(Ylv8(YeS count-YeS(i+n2w 1)%w)m m' p Cost)as Drop.
replace(YeS count-YeS(i+n2w 1)%w+1)with(YeS count-YeS i)in Drop by lia.
exists(Ylv7(YeS count-YeS(i+n2w 1)%w)m');split.
+split;[split;[exact(reached_child _ _ _ _ _ _ R(while_next_run _ _ _ _ _ _ Gd NZ ltac:(lia)B(or_introl eq_refl)))|split;[exact(YI _ _ _ _ B Ms)|exact(proj2(YdS body(dec_clock st)u _ ltac:(vm_compute;reflexivity)Ms Hp B eq_refl))]]|].
split;[unfold Ya;rewrite(Ybg bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w,m';auto.
+change(4+k+rate*room u+Ylv7(YeS count-YeS(i+n2w 1)%w)m'<=Ylv7(YeS count-YeS i)m+rate*room st);lia.
- intros st v r u((_&Ms&_) &_)B Al;exact(row_alive_none(dec_clock st)u r Ms B Al).
- intros st v((_&_&Hp) &_);exact Hp.
- split;[auto|split;[exact Count|exists(n2w 0),n;auto]].
Qed.
End Loop.
Print Ylv9.
End Qee5.
Module Qee6.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import QZ QT QU Qcu Qaa Qap QaG QQ QJ Qab QN Qbf Qg0 QAC Qh0 QaK Qcf Qzp QpI QbF Qac QdF Qaq Qaj Qmx Qfz Qak QbYq QbiT QbiM QbZQ QbYi QbiZ QbiV QbiX Qbic Qdl Qbie Qas Qbu QG QbZO QE4 QaM QbYg QbZR Qbvr Qbvu Qbsa Qbvz Qbvx Qba5 QblR Qbr Qc9 QbZo QbZN QbYh Qba3 Qzv Qba4 QcLU QbiY Qwr Qbo QIS QjJ QCJ SiteTracker QCw Qbia QbZU Qd24 Qag.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QAC Qh0 QT QU QCJ Qaa QsI QQ QdH Qbu Qac Qkm Qe0 Qaq QJ Qab Qaj Qbj QjJ QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import ListNotations.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf Qg0 QAC QbIW Qh0 QZ QT Qcu QD2 Qaa Qap QaK Qcf QaG QgJ Qbo Qzp QpI QQ QbF Qac QdF Qaq QJ Qab Qaj Qmx Qfz QN SiteTracker Qa2 Qge Qak.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import SiteTracker QbsZ QbYq Qbf QD2 QgJ QZ QaG Qam.
Import panSem.
  Lemma YlvB {F}(root:prog 64)(h x z:state 64 F)ev q r watch:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YI8 q=true ->lreach root h q x ->evaluate(q,x)=(r,z) ->YaX r ->watch<>(ev+n2w 104)%w ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:YmY(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qaj.YmY Qab.YmY];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(YgH _ NoCalls q Read x z r(Ydb _ _ _ _ C At)Run)as Eq.
unfold spendable,Ybw,Yl;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with YwN _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.
Theorem YlvC {F}(root:prog 64)(h t:state 64 F)ev r lower:Qdx.Yfm YI8 Yzv root=true ->Qag.keeps_key(strlit "ev")YnL root=true ->mapped h ->YF h ev ->YH ev -> (forall site f args x body ls rt v z,List.In f YOK ->lreach root h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i) ->evaluate(root,h)=(r,t) ->YaX r ->lower<=clock t ->spendable t ev<=spendable h ev.
Proof.
intros Checked Act M Ev Fr Write Run Good Time.
assert(Active:forall q x,lreach root h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Act L))Ev). }
refine(YEx root h(fun u=>spendable u ev<=spendable h ev)YI8 Yzv M _ _ _ Checked r t(N.le_refl _)Run _).
- intros x y _ Eq _ _;unfold spendable,Ybw,Yl;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply(YlvB root h x z ev q o _ C Active Fr Check L Body Flow).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->| ->];discriminate. }
rewrite(YP9 x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold Yzv in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
unfold spendable,Ybw,Yl;rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+exact(frame_credit x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow).
+apply bool_decide_spec in Mask;subst f.
destruct En as(vs&_&Look&_);set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl en ev i).
{ intros i I;unfold Yl;apply(proj2(Yxy en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));rewrite Yq by lia;lia. }
rewrite(YP9 en z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgQJ f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
pose proof(Write site f args x body ls rt v z W L Here En Body ltac:(lia))as Keep.
rewrite(YP9 x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- exact Good.
Qed.
Lemma YlvD {F} f args v(x y:state 64 F):evaluate(panLang.Call(Some(None,None))f args,x)=(Some(panSem.Return v),y) ->False.
Proof.
intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate Run].
destruct(clock x=?0);[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(p,_))as[o u].
destruct o as[[| | | |w|tag ex|evt]|];try discriminate Run.
destruct(negb _)in Run;discriminate Run.
Qed.
Lemma YlvE {F} k sh f args p out(x t:state 64 F):evaluate(DecCall k sh f args p,x)=(Some(panSem.Return out),t) ->exists b ls rt val z u,QJ.entry_call x f args b ls rt/\evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ lchild(DecCall k sh f args p)x p(set_var k val(set_locals(locals x)z)) /\ evaluate(p,set_var k val(set_locals(locals x)z))=(Some(panSem.Return out),u) /\memory t=memory u/\clock t=clock u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock x=?0)eqn:C;[discriminate|];apply N.eqb_neq in C;rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[r u]eqn:U;intros[= -> <-].
assert(En:QJ.entry_call x f args b ls rt)by(exists vs;auto).
exists b,ls,rt,v,z,u;split;[exact En|split;[exact B|split;[|split;[exact U|split;reflexivity]]]].
eapply l_cont;[exact En|exact B|congruence|congruence].
Qed.
Lemma YlvF {F} k sh e p out(x t:state 64 F):evaluate(Dec k sh e p,x)=(Some(panSem.Return out),t) ->exists v u,eval x e=Some v/\lchild(Dec k sh e p)x p(set_var k v x) /\evaluate(p,set_var k v x)=(Some(panSem.Return out),u) /\memory t=memory u/\clock t=clock u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval x e)as[v|]eqn:Read;[|discriminate].
destruct(bool_decide _)eqn:Sh;[|discriminate];apply bool_decide_spec in Sh.
destruct(evaluate(p,_))as[r u]eqn:Run;intros[= -> <-].
exists v,u;split;[reflexivity|split;[exact(l_dec _ _ _ _ _ _ Read Sh)|split;[exact Run|split;reflexivity]]].
Qed.
Lemma YlvG {F}(m d:state 64 F)ev c:mapped m ->YF m ev ->YH ev ->Ya m(strlit "gas_cost")c ->evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[Var Local(strlit "gas_cost")],m)=(None,d) ->spendable d ev+w2n c<=spendable m ev.
Proof.
intros M A Fr G Pay.
pose proof(YgQt m d ev _ M A Pay)as Keep.
destruct(Ydh m d None _ _ Pay)as(p&ls&rt&v&z&En&Run&Eq&_).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QD2.charge_lookup)as ->.
destruct En as(vs&V&L&_);cbn[extra.OPT_MMAP eval]in V;unfold Ya in G;rewrite G in V;injection V as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite QD2.charge_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YEV en ev 64 M Fr A ltac:(lia)eq_refl)as(before&Before).
destruct(YWQ en z ev before c v A eq_refl Before Run)as(after&After&Sum).
assert(C64:Yl m ev 64=panSem.Word before).
{ pose proof(Yfl en ev 64)as Fsr.
assert(Cell:exists w,Yl en ev 64=panSem.Word w)by(destruct(Yl en ev 64)as[w];eauto).
destruct Cell as(w&Cw).
pose proof(Fsr w A(Ycr en ev 64 M Fr ltac:(lia)eq_refl)Cw)as R.
change(eval en(Ybc(strlit "ev")64)=Some(ValWord w))in R;rewrite Before in R;injection R as ->;exact Cw. }
assert(D64:Yl d ev 64=panSem.Word after)by(unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory d=memory z);exact After).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(D192:Yl d ev 192=Yl m ev 192).
{ unfold Yl;apply Keep;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
unfold spendable,Ybw;rewrite C64,D64,D192;lia.
Qed.
Theorem YlvH {F}(h t:state 64 F)ev v lower:mapped h ->YF h ev ->YH ev -> (forall site f args x body ls rt v z,List.In f YOK ->lreach opcode h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i) ->evaluate(opcode,h)=(Some(panSem.Return v),t) ->lower<=clock t ->spendable t ev+5000<=spendable h ev.
Proof.
intros M Ev Fr Write Run Time.
assert(Active:forall q x,lreach opcode h q x ->YF x ev).
{ intros q x L;exact(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvw L))Ev). }
assert(Mapped:forall q x,lreach opcode h q x ->mapped x)by(intros q x L;exact(path_mapped _ _ _ _ M(Y8 _ _ _ _ L))).
assert(Same:forall x y:state 64 F,memory y=memory x ->spendable y ev=spendable x ev)by(intros x y E;unfold spendable,Ybw,Yl;now rewrite E).
pose proof(lr0 opcode h)as L0.
destruct(QCw.seq_split _ _ _ _ _ Run)as[(s&Stat&Pop)|(_&Bad)];[|destruct(YlvD _ _ _ _ _ Bad)].
pose proof(lrs _ _ _ _ _ _ L0(l_seqr _ _ _ _ Stat))as L1.
assert(P1:spendable s ev<=spendable h ev).
{ refine(YlvC _ h s ev None 0 _ _ M Ev Fr _ Stat Logic.I(N.le_0_l _));[vm_compute;reflexivity|vm_compute;reflexivity|].
intros site f args x body ls rt v0 z I L Here;exfalso.
refine(Yjh _ _ _ _ _ _ _ L Here);cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;reflexivity. }
destruct(YlvE _ _ _ _ _ _ _ _ Pop)as(b2&ls2&rt2&v2&z2&t2&En2&Go2&Ch2&Run2&Me2&Ck2).
pose proof(lrs _ _ _ _ _ _ L1 Ch2)as L2.
pose proof(frame_credit s z2 ev(strlit "stack_pop")_ _ _ _ _(Mapped _ _ L1)Fr(Active _ _ L1)ltac:(vm_compute;reflexivity)En2 Go2 Logic.I)as P2.
lazymatch type of L2 with lreach _ _ _ ?u=>set(u2:=u)in*end.
change(spendable z2 ev)with(spendable u2 ev)in P2.
destruct(YlvE _ _ _ _ _ _ _ _ Run2)as(b3&ls3&rt3&v3&z3&t3&En3&Go3&Ch3&Run3&Me3&Ck3).
pose proof(lrs _ _ _ _ _ _ L2 Ch3)as L3.
assert(P3:spendable z3 ev=spendable u2 ev).
{ destruct En3 as(vs&_&Look&_);set(en:=set_locals ls3(dec_clock u2))in*.
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1(Mapped _ _ L2))D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall i,i=64 \/i=192 ->Yl z3 ev i=Yl en ev i).
{ intros i I;unfold Yl;apply(proj2(Yxy en z3 ev v3(proj1(Mapped _ _ L2))(Active _ _ L2)ltac:(lia)Go3));rewrite Yq by lia;lia. }
exact(YP9 en z3 ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto))). }
lazymatch type of L3 with lreach _ _ _ ?u=>set(u3:=u)in*end.
change(spendable z3 ev)with(spendable u3 ev)in P3.
destruct(YlvE _ _ _ _ _ _ _ _ Run3)as(b4&ls4&rt4&v4&z4&t4&En4&Go4&Ch4&Run4&Me4&Ck4).
pose proof(lrs _ _ _ _ _ _ L3 Ch4)as L4.
assert(P4:spendable z4 ev=spendable u3 ev).
{ destruct En4 as(vs&_&Lk&_);rewrite(proj1(Mapped _ _ L3))in Lk.
pose proof(Yb3 8(strlit "is_warm_address")ltac:(vm_compute;reflexivity)vs _ _ _ Lk(set_locals ls4(dec_clock u3))z4 _(proj1(Mapped _ _ L3))Go4)as Eq.
exact(Same(set_locals ls4(dec_clock u3))z4(f_equal fst Eq)). }
lazymatch type of L4 with lreach _ _ _ ?u=>set(u4:=u)in*end.
change(spendable z4 ev)with(spendable u4 ev)in P4.
destruct(YlvF _ _ _ _ _ _ _ Run4)as(v5&t5&Rd5&Ch5&Run5&Me5&Ck5).
cbn[eval]in Rd5;injection Rd5 as<-.
pose proof(lrs _ _ _ _ _ _ L4 Ch5)as L5.
lazymatch type of L5 with lreach _ _ _ ?u=>set(u5:=u)in*end.
assert(G5:Ya u5(strlit "gas_cost")(n2w 5000)).
{ unfold u5,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(QCw.seq_split _ _ _ _ _ Run5)as[(m&Adj&Pay)|(_&Bad)].
2:{ exfalso;rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad.
destruct(eval _ _)as[[[w]| |]|]in Bad;try discriminate Bad.
destruct(negb _)in Bad;rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;[|discriminate Bad].
destruct(eval _ _)in Bad;[|discriminate Bad];destruct(is_valid_value _ _ _ _)in Bad;discriminate Bad. }
pose proof(lrs _ _ _ _ _ _ L5(l_seqr _ _ _ _ Adj))as L6.
assert(Cost:memory m=memory u5/\exists c,Ya m(strlit "gas_cost")c/\5000<=w2n c).
{ rewrite evaluate_eqn in Adj;cbn[evaluate_body]in Adj.
destruct(eval _ _)as[[[w]| |]|]in Adj;try discriminate Adj.
destruct(negb _)in Adj;rewrite evaluate_eqn in Adj;cbn[evaluate_body]in Adj.
- destruct(eval _ _)as[w1|]eqn:Sum in Adj;[|discriminate Adj].
cbn[eval extra.OPT_MMAP]in Sum;unfold Ya in G5;rewrite G5 in Sum;cbn in Sum;injection Sum as<-.
destruct(is_valid_value _ _ _ _)in Adj;[|discriminate Adj];injection Adj as<-;split;[reflexivity|].
eexists;split;[unfold Ya;cbn[set_var set_locals locals set_kvar];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]|vm_compute;discriminate].
- injection Adj as<-;split;[reflexivity|exists(n2w 5000);split;[exact G5|vm_compute;discriminate]]. }
destruct Cost as(Mm&c&Gm&Big).
destruct(QCw.seq_split _ _ _ _ _ Pay)as[(d&Debit&Rest)|(_&Bad)];[|destruct(YlvD _ _ _ _ _ Bad)].
pose proof(lrs _ _ _ _ _ _ L6(l_seqr _ _ _ _ Debit))as L7.
pose proof(YlvG m d ev c(Mapped _ _ L6)(Active _ _ L6)Fr Gm Debit)as P7.
pose proof(Same u5 m Mm)as P6;change(spendable u5 ev)with(spendable u4 ev)in P6.
assert(P8:spendable t5 ev<=spendable d ev).
{ refine(YlvC _ d t5 ev _ lower _ _(Mapped _ _ L7)(Active _ _ L7)Fr _ Rest Logic.I ltac:(lia));[vm_compute;reflexivity|vm_compute;reflexivity|].
intros site f args x body ls rt v0 z I L;exact(Write site f args x body ls rt v0 z I(Qd2H.lreach_compose _ _ _ _ _ _ L7 L)). }
assert(E:spendable t ev=spendable t5 ev)by(apply Same;congruence).
lia.
Qed.
End Qee6.
Module Qee7.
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
Import QiD QbZU Qbsa QAC QbsZ Qba5 QbZQ QbYi QbiV QbiX Qdl QI8 Qbia QZ QT Qgp Qan QaF QfB QaG QcLU QQ Qba Qbu Qac Qai Qaq QJ Qab QY QN Qc5 SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Theorem YlvI input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ykl s bs tx msg fence first ev ->forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOK ->lreach opcode h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
refine(Yh7E input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YKM input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTu input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi3l input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y15 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSv s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End Qee7.
Module Qee8.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import QZ QT QU QTf QgH QdX Qcu QaF Qaa QbQ Qap QaG QaV QQ Qbc Qay QJ Qab Qgz QN QJ8 QbFv Qao QfP QAC Qba2 QpI QbF Qac QaU QiD QbYq QbiT QbiM QbZQ QbYi QbiZ QbiV QbiX Qbic Qdl QI8 Qbie Qas Qan Qba Qbu Qai Qc5 QG QbZO QE4 QaM QbYg QbZR Qbvr Qbvu Qbsa Qbvz Qbvx Qba5 QblR QbZo QbZN QbYh Qba3 QbX9 Qzv Qba4 QcLU QbiY Qwr QjJ QCJ SiteTracker Qbia QbZU QbiP Qd24 Qag.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QE1.
Import panSem.
Import QdAd Qee6 Qee7 Qa2 Qge QaU.
Import panSem.
  Section Destruct.
Context(input:Basic.InputBlob)(ctxt:list(decname*struct_info))(initial:S)(k:N)(s:S)(root:word 64)(stack:list(word 64))(ev rec:word 64) (tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64)(a b:Qat.table_instance) (lower:N)(tab:word 64).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial.
Local Abbreviation boot:=(set_clock k initial).
Hypothesis U:YC QG.entry_call boot lower.
Hypothesis P:YB QG.entry_call boot lower.
Hypothesis Sys:reached QG.entry_call boot Yz s.
Hypothesis Map:mapped s.
Hypothesis Fetch:eval s Yar=Some(ValWord(n2w 255)).
Hypothesis Bo:Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s.
Hypothesis Loc:YcA bs tx msg fence first s ev.
Hypothesis Floor:w2n YG<=w2n bs.
Hypothesis Order:Yaj bs tx.
Hypothesis Time:lower<=clock(snd(evaluate(Yz,s))).
Hypothesis Io:Ybu s bs pl rows n bo arr tx log builder msg fence first.
Hypothesis Journal:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Hypothesis Log:Ykl s bs tx msg fence first ev.
Hypothesis Pub:Yl s ev 136=panSem.Word tab.
Local Abbreviation Cells:=(YjtL s ev rec bs tx msg fence first).
Local Abbreviation Keeps:=(fun u v:S=>forall p,Cells p ->memory v p=memory u p).
Local Abbreviation Path:=(reached_root Yz s).
Local Abbreviation One0:=(YjtM initial k s ev rec bs tx msg fence first tab).
Theorem YlvJ out:evaluate(Yz,s)=(None,out) ->Keeps s out \/(One0 out/\spendable out ev+5000<=spendable s ev).
Proof.
intros Call.
destruct(YaK _ _ _(proj1 Bo))as((Fe&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj1(proj2 Bo)))))as Live.
set(op:=255)in Fetch.
assert(Kind:List.In op YfZl)by(right;now left).
set(Q:=fun(r:option(panSem.result 64))(y:S)=>(Keeps s y \/((One0 y/\spendable y ev+5000<=spendable s ev) /\exists v,r=Some(panSem.Return v))) /\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=Ya2 s(n2w op)).
pose proof(Yjn Yz s s out _(proj1 Map)Path Fetch Call)as Dispatch.
assert(Pcl:forall r r1 x y,Yj y=Yj x ->(forall v,r=Some(panSem.Return v) ->exists v1,r1=Some(panSem.Return v1)) ->Q r x ->Q r1 y).
{ intros r r1 x y SF Rr(W&St).
split.
{ destruct W as[K|(One&v& ->)];[left;intros p C;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);exact(K p C)|right].
split;[|exact(Rr v eq_refl)].
destruct One as((y0&z0&key&value&ret&A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11) &Py).
split;[|unfold spendable,Ybw,Yl in*;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);exact Py].
exists y0,z0,key,value,ret.
refine(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10 _)))))))))).
intros q Nq;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);exact(A11 q Nq). }
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached Yz s(Yh(Ywi op))h ->Yj h=Yj s ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->Q r y).
{ intros h y r Visit Eq Eval Good.
split.
{ destruct(ProofBatch0150.QdAd.Body_outcome input ctxt initial k s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower tab D U P Sys Map Fetch Bo Loc Floor Order Time Io Journal Log Pub h y r Visit Eq Eval Good)as[K|(One&v& ->)];[left;exact K|right].
split;[split;[exact One|]|exists v;reflexivity].
pose proof(path_mapped _ _ _ _ Map Visit)as Mh.
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 Bo)))))).
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Visit))as End;rewrite Eval in End.
change(spendable y ev+5000<=spendable(Yj s)ev);rewrite<-Eq.
refine(YlvH h y ev v lower Mh Eh Fe _ Eval End).
intros site f args x body ls rt v0 z I At Here En Cal2 L i J.
refine(YlvI input ctxt initial k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Path Fetch Bo Loc Order Floor Time Io Journal Log h site f args x body ls rt v0 z Visit Eq I At Here En Cal2 L _ _).
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 Map)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Ywi op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Ywi op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q r z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO Yz s en z op _ _ ret(YXW op Kind) (YXV op Kind)(proj1 Map)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl _ _ y z Fin(fun v E=>ex_intro _ _ eq_refl)(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN Yz s en z op _ _ exn(YXW op Kind) (YXV op Kind)(proj1 Map)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
refine(Pcl _ _ y z Fin _(Post h y _ Visit Eq Eval eq_refl));intros v E;discriminate E. }
destruct(Yaz YA Yz s)as(kw&W).
destruct(YhL s out _ kw(proj1 Map)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(proj1(Pcl _(Some(panSem.Return rv))z(set_locals(locals s)z)eq_refl(fun v E=>ex_intro _ _ eq_refl) (Act z _ Run Logic.I)))as[K|(One&_)];[now left|now right].
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run Map)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(_&Words).
destruct Qz as[Kz|(_&v0&Bad)];[|discriminate Bad].
left;intros p C;refine(eq_trans _(Kz p C)).
rewrite(f_equal(@memory 64 _)End:memory out=memory u);assert(Pl:Yfq ev rec p/\YNw ev p/\w2n p+8<=w2n ev+240)by(eapply ProofBatch0150.QdAd.Place;eassumption).
exact(Words p(proj1 Pl)).
Qed.
End Destruct.
End Qee8.
Module Qee9.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import lemmas.
Import extra.
Import alignment.
Import list.
Import words alignment.
Import panSem.
Import pan_commonProps.
Import alist.
Import Ast.
Import SourceSemantics Parameters.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qvc Qra.
Import BBPc QhK QcUk QfI QcUo QpB.
Import QcVe Qm4 Qp2 Qpf Qpn QcVg Qo7 QcRD Qfb QcSM QcVz QcWB QcWI.
Import QiM Qlu Qas QdM Qcd5 QcSG Qux Qn6 Qlp Qd27 Qd28 Qd2B Qk4 Qmi Qey Q5b QgQ Qcp QcLd QcPS QcPU QcPa.
Import QcPd QcPc QcPZ QcPY QkK Qq7 QQz QbZ Qac QaR Qaj.
Import QdN Qgd BBCopy Qb1 QaF Qcm FrameIterationWork Qa3 QbS QbJ QaG Qah Qbp QaP QaH Qbu Qai Qay QJ Qab Qmg QiV QcKd QdL QjV QcQ4 QcQ0 QcQ2 Qim Qi4 QcQ1 QcQ6 QY QG Qao.
Import Qgs QcPg Qdv Qdl QcKW QcQC QoX QcNy QcNp QgA QhV QcQ3 QcQ8 QeJ Qan Qaz QkJ Qpd Qa2 Qih Qhh Qgp Qww QAw QaZ Qb4 QfY.
Import QN QT Qam QZ Qa7 QmZ QQ Qad Qbe Qr7 Qaa QNj QaQ Qcr7 Qd18 QcKu Qau Qd2C Qd2D Qap QcrG.
Import Qa9 QaT Qd2F.
Import QdN BBCopy Qp2 Qmi.
Import QcS6 QaH Qd29 Qd2L Qd2M QcUo Qlp QcUk.
Import Qd2P QVS QcU5 Qfp QeJ BBPc Qcm QkJ.
Import QIv Qd2B QgA Qdl Qvk Qru Qat.
Import Qq7 QaF FrameIterationWork QbS QhV QXf QlZ Qpn QkK.
Import QbDz Qe0 Qam Q3y.
Import Qjy.
Import QbX5 QbfE QbZ Qai Qby.
Import QbfJ QbnW.
Import QZ QfB QVF QbCE.
Import SiteTracker.
Import QNj Qc2Z Qey Qd2K QbfL Qan QCi Qxd QbfG QDs QbfI QT QcK Qil QiK Qah QQ Qac QjF QJ Qaj Qsv QY Qc5 QG Qas Qwr QaR Qau Qad QoQ QkF QfI Qux Qlu QbWz Qgp Qhh QdM Qaa Qap QbJ QaG Qbu QwM QBh Qab QcKu Q5b Qk4 QN Qa2 Qih Qd2O Qd2N Qd2J Qd18 QdAT QdAU QcVf QcS4 QcRC QiM Qfb Qpd Qm4.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qcg0 Qd2J Qd2N QdAV QdAW QpX QcVg Qo7 QiM Qfb QcRC QcRD QdAc QdAd Qk4 QKh QIv Qdl QdAF Qd2S QiD.
Import Qd2R Qd2J Qd1p Qd22 QdAC QdAZ QdAG QdAa Qgv QdAE.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Import QdAe Qedt Qedv.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal Qad QY.
Import Qam QZ Qaa Qac QaF Qay Qao Qaj Qcm QbS Qa7 QEx Qhh Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qai Qbp QG QaP Qah Qa3.
Import SourceSemantics.
Import Qkz Qa3 QbJ QeG Qge QjK Qo2 Qih Qee8 Qa2.
Import panSem.
  Definition YlvK(x y:S):Prop:=(forall N,tally x N ->tally y N) \/ ((forall N,tally x N ->tally y(N+1)) /\forall n m,Yfx x n ->Yfx y m ->m+4999<=n).
Theorem paid_potential {F}(s t:state 64 F)ev rec tail origin stack n m:nested_frames origin stack((ev,rec)::tail) ->YaC s ev rec tail ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yeu s t ev rec ->spendable t ev+5000<=spendable s ev ->Yfx s n ->Yfx t m ->m+4999<=n.
Proof.
intros Nest(Es&Rs&Spill)Et Rt Obs Drop Input Out.
destruct(YaK _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YYy tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaK _ _ _ Old)as(G&_);exact(YbUa parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yhk t tail=Yhk s tail).
{ apply(Y83 s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YqU s t ev rec _ _ Spill(proj1(Yra _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yhk s((ev,rec)::tail)).
{ apply(YHY s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(P:Yfx t(Yhk t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
rewrite(YHY t _ _ Out P),N.
change(spendable t ev+1+YgL t ev rec+Yhk t tail+4999<=spendable s ev+1+YgL s ev rec+Yhk s tail).
assert(Bit:YgL t ev rec<=1)by(unfold YgL;destruct(_&&_)%bool;lia).
lia.
Qed.
Theorem YlvL(s t:S)root stack ev rec tail l tab Cell:nested_frames root stack((ev,rec)::tail) ->YaC s ev rec tail ->xinv ev rec tail l s ->YaE t ev rec ->Yeu s t ev rec ->Yl s ev 136=panSem.Word tab -> (forall c,YTa s ev c ->Cell c) -> (forall p r b len c,List.In(p,r)tail ->YeY s p b len ->YD b len c ->YTa s p c ->Cell c) -> (forall c,YTO s tab c ->Cell c) -> (forall c,Cell c ->memory t c=memory s c) ->forall N,tally s N ->tally t N.
Proof.
intros Nest Cs Xs Ex Obs T Rows Older Live Keep N O.
refine(tally_kept s t root stack ev rec tail N Nest Cs Ex Obs _ O).
intros p r c[I|I]A;[injection I as<- <-;exact(Keep c(Rows c A))|].
destruct(Yjr9 s root stack ev rec tail l p r c Nest Xs I A)as[B|(b&len&Seg&In)];[|exact(Keep c(Older p r b len c I Seg In A))].
apply Obs;split;[now right|];destruct(YaK _ _ _ Nest)as((_&Gap&_) &_).
intros ->;rewrite Yq in B by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem YlvM input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,Live x ->Y7 x bs tx msg fence first owns) ->Ynp start lower ->Yqx start lower ->YkT head lower Live ->forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->lower+1<=clock x ->source_work YA YR(dec_clock x)=Some j ->live_history Live head x ->Live x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yim bs pl rows n bo arr tx log buf msg fence first x ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc -> ~Ye6 a op ->w2n op=255 ->Yfz a u bs tx msg fence first ->Yav a ->YlvK x y.
Proof.
intros D start At U P Bound Geo Front Query Tables Aw Light Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op a NC Pc Here Fetch Call EndClock No Byte Move CLinks.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(End:Yj y=Yj u)by(rewrite EndClock;reflexivity).
assert(TimeU:lower<=clock u)by(rewrite EndClock in Cut;exact Cut).
pose proof Head as((Bank&_) & (Full&Floor&Owned&Orders) &_).
pose proof Bank as(ev&rec&tail&root&stack&L0&Nest&Spill&_).
pose proof(proj1 L0)as(E&Cur&_).
assert(Cx:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l&X) &_).
assert(Entry:Yj a=Yj x)by reflexivity.
pose proof(YfR x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
assert(Ca:YaC a ev rec tail)by exact(Y9z a x ev rec tail Entry Cx).
pose proof(YDa x a bs tx msg fence first Entry Owned)as Oa.
assert(NoLaunch:List.In(w2n op)Ypd ->Ye6 a op)by(rewrite Byte;intros Bad;cbn in Bad;intuition discriminate).
destruct(YjgC input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D At U P Bound Geo Front Query Tables Aw Light Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op ev rec tail NC Pc Here Fetch Call EndClock Cx NoLaunch)as(Obs&_).
destruct(YjrH input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D At U P Bound Geo Front Query Tables Aw Light Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op ev rec tail NC Pc Here Fetch Call EndClock Cx NoLaunch Move CLinks)as(Ex&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
  pose proof(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&Warm&Core&Links&Names).
pose proof(proj1 Names)as Jname.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as(Sponge&Order&Handles).
pose proof(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a(dec_clock x)eq_refl Warm)as Ax.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Ax(proj1 Xa))as(_&Child&W1&W2).
pose proof(Ya0 x a bs tx msg fence first eq_refl owns(Tables x Lx))as Rx.
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail Cx(proj2(proj1 Head))Saved).
- exact(YuM head x bs tx msg fence first ev owns Query(Tables x Lx) (YuQ head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))Cx Missing)). }
pose proof(Yfh bs tx msg fence first x a ev eq_refl Target)as Ta.
destruct(Ygt start x bs tx msg fence first Full Floor Owned)as(Resx&Logs).
assert(Res:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Resx ev rec tail Cx)as(o1&R1&Chn);exists o1;exact(conj(Ya0 x a bs tx msg fence first eq_refl o1 R1)Chn). }
pose proof(Yta x a bs tx msg fence first ev eq_refl(Logs ev rec tail Cx ev rec(or_introl eq_refl)))as Log.
assert(Fields:Yt9 a ev rec).
{ pose proof(proj1(proj2(proj2 Light)))as Ready.
assert(Writer:List.In(w2n op)Yf2)by(rewrite Byte;cbn[Yf2 List.In];do 19 right;left;reflexivity).
pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
exact(Ready head x y j At Past On Run Next Cut Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch Byte ev rec(proj1 Xa)Fe Gap). }
destruct Fields as(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&ra&rb& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&FieldsA&Linked) &_).
pose proof Runtime as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(B:Yco a root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ra rb a).
{ exact(conj Nest(conj(conj Xa(conj Res(fun _ _=>eq_refl)))(conj(conj Startup(conj Runtime(conj Access Child)))Handles))). }
assert(Init:Ybu a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj FieldsA Linked))).
assert(CutS:lower<=clock(snd(evaluate(Yz,a))))by(rewrite Call;exact TimeU).
pose proof Xa as(_& (Pk&TailF&_) &_).
pose proof Pk as(tab&okeys&onodes&oord&ocap&size&stride&Pub&Ready&Ord& (lg1&data&cnt&cap&LS& (D0&D8&D16) &Hs&Le&Pos&Fit&Roof&Disj) &_&Above&_).
assert(Fetch':eval a Yar=Some(ValWord(n2w 255))).
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch;exact Fetch. }
pose proof(proj1(proj2 Fe))as RoofE;change scratchEnd with 2965299200 in RoofE.
assert(CapS:cap<dimword 64)by(pose proof(w2n_lt lg1);lia).
  assert(Out:forall c,(~YPQ lg1 data cap c) ->YjtK a ev c).
{ intros c Not l1 d1 c1 L1 E0 E16 Sm V;apply Not.
rewrite LS in L1;injection L1 as<-;rewrite D0 in E0;injection E0 as<-;rewrite D16 in E16.
assert(c1=cap).
{ injection E16 as Eq;rewrite !N.mod_small in Eq by assumption;now symmetry. }
subst c1;exact V. }
pose(Cell:=YjtL a ev rec bs tx msg fence first).
assert(Heap:forall p r b len c,List.In(p,r)((ev,rec)::tail) ->YeY a p b len ->YD b len c ->YjtJ a bs tx msg fence first c).
{ intros p r b len c I Seg C;destruct Oa as(sel&Rs&All);exists sel,b,len.
exact(conj Rs(conj(All ev rec tail Ca p r I b len(or_introl Seg))(conj(YzZ x a msg eq_refl Floor ev rec tail Ca p r I b len(or_introl Seg))C))). }
assert(Rows:forall c,YTa a ev c ->Cell c).
{ intros c Oc;split.
+destruct(Yjr7 a root stack ev rec tail l c Nest Xa Oc)as[(B1&_&B3)|(b&len&R&C)].
*left;split;[exact B1|exact B3].
*right;exact(Heap ev rec b len c(or_introl eq_refl)R C).
+apply Out;exact(YjrK a root stack ev rec tail l bs tx msg fence first c lg1 data cap Nest Xa Ca Oa LS D0 D16 CapS Le Roof Oc). }
assert(Older:forall p r b len c,List.In(p,r)tail ->YeY a p b len ->YD b len c ->YTa a p c ->Cell c).
{ intros p r b len c I Seg C Oc;split;[right;exact(Heap p r b len c(or_intror I)Seg C)|].
apply Out;intro V.
destruct(Yi27 a ev rec tail l(YEJ x a eq_refl Orders)Ca Xa)as(Apart&_).
pose proof Oa as(sel& (hp&_&_&_&Hp&_&Hi&_) &_).
pose proof(YjrE a p r b len hp(TailF p r I)Hp Seg)as Lo.
change(w2n Yy)with scratchStart in Hi;unfold YD in C.
destruct V as[(i&J& ->)|(V1&V2)].
{ rewrite Yq in C by(change(dimword 64)with 18446744073709551616;cbn in J;intuition(subst;lia));lia. }
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Sm|Bg];[|lia].
specialize(Apart lg1 data cap LS D0 D16 CapS Sm p r b len I Seg);unfold YU in Apart;lia. }
assert(Live0:forall c,YTO a tab c ->Cell c).
{ intros c Bc;split.
+pose proof Oa as(sel& (hp&_&_&_&Hp&_&Hi&_) &_).
change(w2n Yy)with scratchStart in Hi.
assert(Own:YeP a ev c)by(left;exists tab;exact(conj Pub(or_intror(or_intror Bc)))).
specialize(Above lg1 LS).
destruct(YAd a ev rec hp c(YfC a ev rec Pk)Fe Hp Own)as[Old|[Band|[->| ->]]].
*destruct(YLi a ev rec hp c(YfC a ev rec Pk)Fe Hp Own Old)as(b&len&Seg&C).
right;exact(Heap ev rec b len c(or_introl eq_refl)Seg C).
*destruct(Y9S a ev hp tab okeys onodes oord ocap size stride Hp Ready Ord c Bc)as[Low|(_&Tp)];[lia|].
left;split;[lia|left;lia].
*left;split;[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|right;exists 88;split;[cbn;tauto|reflexivity]].
*left;split;[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|right;exists 136;split;[cbn;tauto|reflexivity]].
+apply Out;intro V;exact(Disj c(or_intror(or_intror Bc))V). }
assert(To:forall N,tally u N ->tally y N)by(intros N;apply(Yluq u y);rewrite EndClock;reflexivity).
assert(Of:forall N,tally x N ->tally a N)by(intros N;exact(Yluq x a N eq_refl)).
destruct(YlvJ input ctxt s0 k a root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ra rb lower tab D U P Site Ma Fetch' B Ta Front Order CutS Init Jname Log Pub u Call)as[K|((y1&z&key&value&ret&_&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11) &Pay)].
- left;intros N O;exact(To N(YlvL a u root stack ev rec tail l tab Cell Nest Ca Xa Ex Obs Pub Rows Older Live0 K N(Of N O))).
- right;split.
+intros N O;refine(To(N+1) (Yluv a u root stack ev rec tail l tab Cell Nest Ca Xa Ex Obs Pub Rows Older Live0 _ N(Of N O))).
right;exists y1,z,key,value,ret.
refine(conj A2(conj A3(conj A5(conj _(conj A6(conj A7(conj A8(conj A9(conj A10 A11))))))))).
intros q Q;destruct(A4 q Q)as(stop&R1&R2&_);exists stop;auto.
+intros n1 m1 P1 P2.
refine(paid_potential a u ev rec tail root stack n1 m1 Nest Ca(proj1(proj1 Ex)) (proj1(proj2(proj1 Ex)))Obs Pay(QE2.YMr x a n1 eq_refl eq_refl P1) (QE2.YMr y u m1 _ _ P2)).
1,2:rewrite EndClock;reflexivity.
Qed.
End Qee9.
Module QeeA.
Import Q6T QcY3 QBs QBj QpH QmH.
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
Import QbZ Qas QT Qj5 Qan Qah Qbp QaP QQ QaH Qai QJ QcYu QcXG Qo7 QhK QgQ QdL QpX QcU5 QpB Qim QfF QaJ QaR QN QG Qaz Qcp Qd2 Qn4 Qab Qlj QaE QqC Qlp Qoo QfI QqH QcYI QcYv Q7R QcQ2 Qac Qcc Qaw Qcj Qa3 QcSA QcSB QcSM QcUs QcUr QiV Qn6 Q5b QY Qpn Qmg Qdv Qi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qai QhK QY QN QG Q3F QQ QfL Qah Qd2 QdL Qgs Qqt Qas Qcj Qbp Qab QcSY QaP Qa3 QcJ Qo7 Qat.
Import QT SiteTracker.
Import QcQD QcQF QhV Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qdl QbZ QaF Qa3 Qah Qbp QaP QQ QaH Qbu Qac Qai QJ Qab QiV QgQ QdL Qn6 QcKY Qpn Qim Qi4 QaR QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qf3 Qaw Qgp Qj5 QaF Qcm FrameIterationWork Qa3 QbS Qah Qcj Qbp QaP QaH Qbu Qb7 Qai Qcc Qay Qb4 QlP QJ Qab QgQ QcKu QY QaR QN QG Qao Qa2.
Import QfY.
Import QeJ BBCopy.
Import Qk4 QcLT Qlu.
Import QlE BBPc.
Import QiV Qan Qaz Qas QcQV QcRB Qdv Qcp QcRr QbZ Q4P QcRD QcRC Qac QcS4 QbWz QcS6 QQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy Qlu QfY QeJ Qf3 Qgp QaF Qcm FrameIterationWork Qa3 QbS Qbp QaP QaH Qbu Qay Qb4 QJ Qab QgQ Q5b QcS7 Qk4 QN QG Qao.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qbmi FrameIterationWork Qa3 Qdc Qcj Qbp QaP QaH QJ QcXD QfF QY QN Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qgp Qbu QBh QcKu Qk4 QaR QN Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd2 Qlu Qbxv QbwB Qc04 Qaw Qgp Qcm FrameIterationWork Qa3 Qap Qah Qcj Qbp QaP QQ QaH Qbu Qac Qai QJ Qk4 QcQG QY QN QG.
Import SiteTracker QhD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd2 Qgp Qcs Qcm FrameIterationWork Qa3 Qap QaQ Qcj QaX Qbp QaP QaH Qb7 Qai QJ Qab Qk4 QcQp QcQK QcQM QY QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qf3 QbZ Qaw Qgp Qj5 QaF Qcm FrameIterationWork Qa3 QbS Qah Qcj Qbp QaP QQ QaH Qbu Qb7 Qac Qai Qcc Qay Qb4 QlP QJ Qab QgQ QcKu QY QaR QN QG Qao Qa2.
Import QfY Qan.
Import QeJ BBCopy.
Import Qk4 QcLT Qlu.
Import QlE BBPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlu Qgp Qbu Qab QcKu Q5b Qk4 QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qlu QbWz Qgp Qap Qpd Qbu QBh Qab QcKu Q5b Qk4 QN Qa2 QaR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy QbZ Qgp QaF QQ Qbu Qac QJ Qab QcKu Q5b Qk4 QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlu Qbld QbZ Qbu Qab QcKu Q5b Qk4 QaR QN Qat.
Import QT SiteTracker.
Import QcQD QcQF QhV Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qdl QbZ QaF Qa3 Qah Qbp QaP QQ QaH Qbu Qac Qai QJ Qab QiV QgQ QdL QcKY Qpn Qim Qi4 QaR QN QG.
Import QcQG QcQK QcS7 QcS4 QcS6 QcQD Qoo Qk4 QcKu Qn7 QfI Qo7 Qmg QpX Q5b Qn6 QcSA QdAL QdAM Qia QsG QcU6 QcTS.
Import FrameIterationWork QeG QcLT Qd22 QlP QdAG QdAb QdAe QdAj.
Open Scope N_scope.
Import QdAk Qedt Qedu Qedw Qedx Qedz Qee0 Qee9.
Import panSem.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YlvN input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (lower<=clock head ->YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head)) ->YkT head high Live ->owns(n2w 88:word 64)(w2n bs+80-88) ->Yjv head msg owns -> (forall x,reached driver head Yce x ->YbC x log) -> (forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav x) -> (forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x) ->Yqx start lower ->Y1F start lower ->YiM9 head lower bs tx msg fence first Live ->Yf7 start(high+1) ->YwX start high ->Yi3f start bs tx msg fence first Live ->Y8e head ->forall x y,live_history Live head x ->live_history Live head y ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Live x ->Live y ->YlvK x y.
Proof.
intros D start lower Site U P Front Before After Bound Geo Entry Fuel Owned88 Query Journal Tables Heads Light LaunchReady Regions Layout Clean Read Base.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Fuel1:YkT head lower Live)by(intros x Pr G T;exact(Fuel x Pr G ltac:(unfold lower in T;lia))).
destruct(YidO input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Front Before After Bound Geo Fuel1 Query Journal Tables Heads Light LaunchReady Regions Layout Clean)as(Packets&_&_&_&Steps).
destruct(YiNo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site Before After Entry Packets Steps)as(Cases&_).
pose proof(fun x H O T=>Y0x input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site Before After Entry Packets Steps x H O T)as Every.
destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first Live Site(fun x L=>ex_intro _ owns(conj(proj1(Tables x L))Query)))as(Targets&Creates&Warm&_).
pose proof(Yje4 input ctxt s0 k lower D U P Warm Targets Creates)as CellsReady.
assert(Addr:w2n(YE bs)+59<=w2n tx)by(destruct Geo as(_&_&_&Limit&_);lia).
intros x y Past Hist Prefix On Run Next Low Lx Ly.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(QdAk.driver_orders input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Front Before After Bound Geo Entry Fuel Owned88 Query Journal Tables Heads Light LaunchReady Regions Layout Clean Read Base x Past On ltac:(lia))as Ox.
pose proof(Heads x Past On ltac:(lia))as Hd.
pose proof(Every x Past On ltac:(lia))as St.
pose proof Hd as((Bank&Keys) & (Full&Floor&Owned&Order) &_&Root).
pose proof(Root Prefix Lx x eq_refl)as(Runtime&_&_&_&ActWarm&_).
pose proof(Yck head x Prefix)as Local.
pose proof(reached_trans _ _ _ _ _ _ Site Local)as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(Yaz YA YR(dec_clock x))as(j&W).
destruct(Tables x Lx)as(Rx&_&Links).
destruct(classic(YbS(dec_clock x)y j))as[Done|NC].
{ destruct(Ygt start x bs tx msg fence first Full Floor Owned)as(Res&Logs).
left;intros N0 T0;refine(Ylv2 input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor D Layout U P Clean Site Front Addr Geo x y j Prefix On Run Next Low Bank Done Full Floor Owned Order(Journal x Local)ActWarm Links Keys(Cases x y j Prefix On Run Next Lx Past Ly Low W Bank Full Floor Owned Order Res Logs Done)Ox N0 T0). }
destruct(Ym9 _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(Yk6 _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Full0.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
pose proof(reached_child _ _ _ _ _ _ Local(while_body_run _ _ _ w Guard NZ Cl))as InDriver.
destruct(Yg5L _ head(dec_clock x)y(proj1 Mi)InDriver Run)as[Fin|(q&result&Q&LocalSite&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
change(evaluate(Yz,a)=(None,result))in RunCall.
rewrite Call in RunCall;injection RunCall as<-.
assert(TimeU:lower<=clock u)by(rewrite EndClock in Low;exact Low).
assert(LinksA:Yav a)by exact(Ycc x a eq_refl Links).
assert(Tx:lower+1<=clock x)by lia.
destruct(classic((((Ylf op \/w2n op=64) \/w2n op=92) \/Ynd a(w2n op)) \/Ye6 a op))as[Easy|Hard].
- assert(Move:Yfz a u bs tx msg fence first).
{ destruct(classic(Ylf op \/w2n op=64 \/w2n op=92))as[Ar|NAr].
{ exact(Read x a u op Lx Ar eq_refl Full0 Fetch Call). }
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
destruct(proj2 Full ev rec tail(conj E(conj Cur Spill)))as((l&X) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
refine(Yi3c input ctxt s0 k a u ev rec op bs tx msg fence first owns D Full0 _ Front Buf _ Fetch(path_mapped _ _ _ _ M Full0)Fr Gap(proj1 X) (Ya0 x a bs tx msg fence first eq_refl owns Rx)Owned88 Call).
- destruct Easy as[[[[Bad|Bad]|Bad]|Mem]|Pr];[exfalso;tauto|exfalso;tauto|exfalso;tauto|right;exact Mem|left;exact Pr].
- exact(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia)). }
left;intros N0 T0;refine(Yluu input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Bound Geo Front Query(fun z L=>proj1(Tables z L))Warm Light Fuel1 x y j Prefix On Run Next Low Tx W Past Lx Hd St pc u op NC Pc LocalSite Fetch Call EndClock _ _ Move LinksA N0 T0).
+intro B;destruct Easy as[Rd|Pr];[exfalso;exact(Yjtv a op _ Rd eq_refl(or_intror B))|exact Pr].
+intro B;destruct Easy as[Rd|Pr];[exfalso;exact(Yjtv a op _ Rd eq_refl(or_introl(eq_sym B)))|exact Pr].
- assert(OtherOp:~(((Ylf op \/w2n op=64) \/w2n op=92) \/Ynd a(w2n op)))by tauto.
assert(No:~Ye6 a op)by tauto.
assert(Writer:List.In(w2n op)Yf2).
{ refine(Yi3j a op OtherOp No _);intro Range.
exact(YHX start a x(proj1 M)Full0 eq_refl(Fuel1 x Prefix On Tx Past a op eq_refl LocalSite Fetch(or_introl Range))). }
destruct(Regions x Prefix On Tx Lx Past a u op eq_refl LocalSite Fetch No Writer Call TimeU)as(Move&Copy).
destruct(classic(List.In(w2n op)Ypd))as[Launch|Quiet].
{ left;intros N0 T0;exact(Yluw input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Bound Geo Front Query Journal Tables Light LaunchReady CellsReady x y j Prefix On Run Next Low W Lx Ly(conj Full(conj Floor(conj Owned(conj Order St))))Hd pc u op NC Pc Full0 Fetch Call EndClock No LocalSite Writer Move Copy Launch N0 T0). }
destruct(N.eq_dec(w2n op)255)as[Byte|N255].
{ exact(YlvM input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Bound Geo Front Query(fun z L=>proj1(Tables z L))Warm Light Fuel1 x y j Prefix On Run Next Low Tx W Past Lx Hd St pc u op NC Pc LocalSite Fetch Call EndClock No Byte Move LinksA). }
left;intros N0 T0;exact(Yluu input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Bound Geo Front Query(fun z L=>proj1(Tables z L))Warm Light Fuel1 x y j Prefix On Run Next Low Tx W Past Lx Hd St pc u op NC Pc LocalSite Fetch Call EndClock(fun B=>False_ind _(Quiet B)) (fun B=>False_ind _(N255 B))Move LinksA N0 T0).
Qed.
End QeeA.
Module QeeB.
Import Q6T QcY3 QBs QBj QpH QmH.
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
Import QaD Q8h Qas QT Qj5 Qan Qah Qbp QaP QQ QaH Qai QJ QcYu QcXG Qo7 QhK QgQ QpX QcU5 QpB Qim QfF Qb0 QaJ QaR QN QG Qaz Qcp Qn4 QaG Qab Qlj QaE QqC Qlp Qoo QfI QqH QcYI QcYv Q7R QcQ2 Qac Qcj Qa3 QcSA QcSB QcSM QcUs QcUr QiV Qn6 Q5b Qpn Qmg Qdv Qi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qai QhK QbL QN QG QkV Q3F QQ QkS QfL Qct Qah Qgs Qqt Qas QeK Qcj Qbp Qab QcSY QaP Qa3 QcJ Qo7 QkM Qat.
Import QT SiteTracker.
Import QcQD QcQF QhV Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qdl Qa3 QaG Qah Qbp QaP QQ QaH Qbu Qac Qai QJ Qab QiV QgQ Qn6 QcKY Qpn Qim Qi4 QaR QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qj5 FrameIterationWork Qa3 Qah Qcj Qbp QaP QaH Qbu Qb7 Qai Qb4 QJ Qab QgQ QcKu QaR QN QG Qa2.
Import QfY.
Import BBCopy.
Import BBPc.
Import QiV Qan Qaz Qas QcQV QcRB Qdv Qcp QcRr Q4P QcRD QcRC Qac QcS4 QaG QbWz QcS6 QQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QfY Qgp FrameIterationWork Qa3 Qbp QaP QaH Qbu Qb4 QJ Qab QgQ Q5b QcS7 QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qbmi FrameIterationWork Qa3 Qdc Qcj Qbp QaP QaH QJ QcXD QfF QN Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qgp QaG Qbu QBh Qct QcKu QaR QN Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbxv QbwB Qc04 Qgp FrameIterationWork Qa3 Qap Qah Qcj Qbp QaP QQ QaH Qbu Qac Qai Qct QJ QcQG QN QG.
Import SiteTracker QhD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qcs FrameIterationWork Qa3 Qap QaG QaQ Qcj QaX Qbp QaP QaH Qb7 Qai Qct QJ Qab QcQp QcQK QcQM QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qj5 FrameIterationWork Qa3 QaG Qah Qcj Qbp QaP QQ QaH Qbu Qb7 Qac Qai Qb4 QJ Qab QgQ QcKu QaR QN QG Qa2.
Import QfY Qan.
Import BBCopy.
Import BBPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qbu Qab QcKu Q5b QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QbWz Qgp Qap QaG Qpd Qbu QBh Qab QcKu Q5b QN Qa2 QaR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgp QQ Qbu Qac QJ Qab QcKu Q5b QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbld Qbu Qab QcKu Q5b QaR QN QkM Qat.
Import QT SiteTracker.
Import QcQD QcQF QhV Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qdl Qa3 QaG Qah Qbp QaP QQ QaH Qbu Qac Qai QJ Qab QiV QgQ QcKY Qpn Qim Qi4 QaR QN QG.
Import QcQG QcQK QcS7 QcS4 QcS6 QcQD Qoo QcKu QfI Qo7 Qmg QpX Q5b Qn6 QcSA QdAL QdAM QoU QkD Qlp Qol QcbK Qb3 QaD QcbL QhO Qq1 QoF QqG Qoz QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas Qb2 Qdv Qan FrameIterationWork Qa3 QaG QaP QQ QaH Qb7 Qai Qb4 QJ Qqt QnZ Qmg Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qim Qi4 Qjx QcG QbL Qb0 QaR QN Qgn QG Qa2 Qaz Qcp.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QaE QoJ Qq6 Qcj QiV Quf QsG QcU6 QcTS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqg QcdG Qx9 QhO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcei QcgJ Qqc Qp7 Qp5 Qp6 Qzq QdZ Q3F QdAL QdAM QdAN.
Import HostMemory.
Import ListNotations.
Import Qedt Qee0.
Import HostMemory.
Import Qee1 Qee9 QeeA.
Import panSem.
Local Opaque evaluate Yi guestAst.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yav x) /\Ycs x.
Theorem run_paid input ctxt s0 k(head:state 64 HostMemory.HostMemory)high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->code start=Yi ->reached QG.entry_call start driver head ->Yis start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall x,reached driver head Yce x ->YbC x log) ->Y7 head bs tx msg fence first owns ->Yjv head msg owns -> (Yoy(Ydf head) ->Yp2 head bs msg(Ydf head)) -> (forall child,YF head child ->Ybi head child msg) -> (forall ev,YF head ev ->Ybw head ev 16=0) ->mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Yny owns head -> (YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head)) ->YkT head high Live ->Ybe start pl ->Yg0 start driver head -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->Live head ->YfH dir(w2n arr+128) (w2n tx)sel head ->Yga sel head -> (forall p len,sel p len ->owns p len) -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->Yoy head ->forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->high+1<=clock y ->YlvK x y.
Proof.
intros D start U P Seeds Cstart At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Root.
assert(Uy:YC QG.entry_call start(high))by(intros p0 s1 f args b ls sh A B C E T G;exact(U p0 s1 f args b ls sh A B C E ltac:(lia)G)).
assert(Py:YB QG.entry_call start(high))by(intros tag s1 sc fr A T B C;exact(P tag s1 sc fr A ltac:(lia)B C)).
assert(Balance:YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns head(high)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(YQP input ctxt s0 k(high)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head a u op D Uy Py H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
assert(Handlers:YLP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)).
{ refine(YDX bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)Mapped0(YDZ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D(conj Code(YQ _ _ _ D))At eq_refl SubR H17 H8 H9(YDY bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)D(conj Code(YQ _ _ _ D))At Uy Py(YDW bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D Under Uy Py Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(YioY bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel input ctxt s0 k head(high)D Uy Py(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18(fun _=>H19)Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior&Dispatch&Inputs&Restore).
  destruct(Ycd _ _ _ Uy Py)as(Uz&Pz).
assert(Keep:forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->high+1<=clock x ->live_history Live head x/\ (YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) /\Yav x) /\Ycs x).
{ intros x0 Px Ox Tx.
refine((YilU bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns input ctxt s0 k head(high+1)D Uz Pz(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _(fun _=>H19)_ _ Nib Under SubR Init _ _ x0 Px Ox Tx)).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(Yms _ _ _ _ O)Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(Yms _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr&St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(Yms _ _ _ _ O)La ep Epi ltac:(lia)). }
assert(M:mapped start)by exact(conj Code(YQ _ _ _ D)).
pose proof(YiNQ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head high Code At H14 H15 H16 H17 H18 Balance Fuel(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Yms _ _ _ _ O)))as Pass.
destruct(Seeds high(N.le_refl _))as(Ready&Auth&Prologue&_&Light&LaunchReady&Layout&Clean).
assert(Heads:forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x)by(intros x H O T;exact(proj1(Prior x H O T))).
assert(Tables:forall y,Live y ->Y7 y bs tx msg fence first owns/\ Yak y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav y).
{ intros y((R&Link) &_);exact(conj(proj1 R)(conj(YeA y bs tx msg fence first _ owns(proj1 R)H6)Link)). }
assert(Regions:YiM9 head(high+1)bs tx msg fence first Live).
{ intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia)X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
assert(Front:w2n YG<=w2n bs)by lia.
pose proof H8 as(BsLog&LogBo&BoArr&ArrTx&_).
assert(LogTx:w2n log+YP<=w2n tx)by lia.
assert(Fuel1:YkT head(high+1)Live)by(intros x Pr G T;exact(Fuel x Pr G ltac:(lia))).
assert(Area88:owns(n2w 88:word 64)(w2n bs+80-88))by(apply H6;left;left;right;right;right;right;right;auto).
assert(Read:Yi3f start bs tx msg fence first Live).
{ intros y a u b((R&W) &ev&rec&Fr&Small&Gap&Stack)Op E Site Fetch Call.
refine(YiGi input ctxt s0 k a u b bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns D M Site Fetch Call Op H1 H3 H4 H5 H6 H7 H8 _).
split;[split;[exact(YgR y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|exact(Ycc y a E W)]|].
exists ev,rec;split;[exact Fr|split;[exact Small|split;[exact Gap|change(Ya9(Yj a)ev rec);now rewrite E]]]. }
intros x y Px Ox Run On Ty.
assert(Tx:high+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Keep x Px Ox Tx)as(Hx&Lx).
destruct(Keep y(Qbp.prefix_next _ _ _ Px Ox Run)On Ty)as(Hy&Ly).
pose proof(QaI.Yas _ _ _ _(Yck head x Px))as Th;change(clock x<=clock head)in Th.
refine(YlvN input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns Live D At Uz Pz Front BsLog LogTx H7 H8(fun _=>H19)Fuel Area88 H11 H9 Tables Heads Light LaunchReady Regions Layout Clean Read _ x y Hx Hy Px Ox Run On Ty Lx Ly).
exact(QdAR.YjsK input ctxt s0 k high head D Uz Pz(QeW.YiC _ _ Ready)Auth(Y4F start high(high+1)ltac:(lia)Prologue)At ltac:(lia)Root).
Qed.
End Head.
End QeeB.
Module QeeC.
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
Import SourceSemantics Parameters.
Import Qas FrameIterationWork Qa3 QaP QQ QaH Qai Qb4 QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG Qb0 QN QG Qa2 Qcp.
Import QpX QcJ QfI Qik Qn8 Qah QgZ QeD Qbp Qac QT Qq6 QhO.
Import ffi.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qap.
Import SiteTracker.
Import Qbu QdH Qcs QjX QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs Qik QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qb4 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab Qb0 Qng Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qjo QjG Qqg QeD.
Import panSem.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QtX.
Import Qee9 QeeB.
Import panSem.
Local Opaque evaluate Yi guestAst.
Theorem YlvO input ctxt s0 k c(s:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbI start c ->Ypb start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~Yl3 s ->Yrj s c ->Yoy s ->forall x y,Qbp.driver_prefix s x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->c+1<=clock y ->YlvK x y.
Proof.
intros D start U P Seeds Heads At Low Open Meter Root.
destruct(Heads s At Low Open)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&Facts).
cbv zeta in Facts.
destruct Facts as(H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&Nib&Under&SubR&Init& (sel&Cover&ClearSel&Incl&Sizes)).
pose proof(YXc s(c) (fun s:state 64 HostMemory.HostMemory=>(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav s) /\Ycs s)Meter)as Fuel.
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
exact(QeeB.run_paid bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns sel input ctxt s0 k s c D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Root).
Qed.
Theorem YlvP input ctxt s0 k c:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbI start c ->Ypb start c ->YoU start c ->forall s,reached QG.entry_call start driver s ->c+1<=clock s ->~Yl3 s ->Yoy s ->forall x y,Qbp.driver_prefix s x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->c+1<=clock y ->YlvK x y.
Proof.
intros D start U P Seeds Heads Meter s At Low Open.
exact(YlvO input ctxt s0 k c s D U P Seeds Heads At Low Open(Y0o input ctxt s0 k c D U P Seeds Heads Meter s At Low Open)).
Qed.
End QeeC.
Module QeeD.
Import QhD Qgp Qcs QzL Qap Qcj QaX Qbp Qbu Qb7 Qab QHs.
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
Import Qjv QBv Qwa QT Qkz Qvr QeG Qa3 QaQ QAa QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW Qac QyS Qgs Qee QCY Quf.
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
Import QG QAk QBO Qgr QeW QcJ Qb0 QoX Qsm QaI QzJ QY QN QEG QE7 QGh QgB QaH.
Import QJ FrameIterationWork QbL.
Import QGY QaP Qzk Qfl Qcl Qcn QcR Qej QE2 Qb6 Qcy Qa2 QFR QGU QHQ Qdx Qcg QHI QIO QrP QsJ.
Import QrP QsJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnv QdUM QdUN QdUO QdUR QdUW QdUX Qdxe Qdxi Qdxl.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 QY Qby Qup Qmv Qwr QJs Qab QT QQ Qac QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QN QG QaT.
Import words alignment.
Import QcQb Qac QT Qcs Qap QQ QJ QcQl QY QN QG Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qbvw Qdl QbF Qbe QiN QN QT QJ QaM Qdc QQ QY QaX QG Qaw QhI QaI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QaT.
Import panSem.
Import Qas QT QQ Qac QJ Qab QN QaT Qap QG Qa9 Qat QbaY QY Qaw.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Q7X Qas QT Q7l Qcs Qap QQ QJ Qab QcX1 QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN QG Qa2 Qby QY Qac QjJ Qcp4 Qcp2.
Import QiV SiteTracker QbRb Qwa.
Import Qcp2 Qac QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp Qug Q9b.
Import QdKz Qsu QCY QN QT QJ QQ Qcj QY QbX Qaw QeW QsG QbL SiteTracker FrameIterationWork Qb7.
Import Qb6 Qcy Qcp6 Qb0 QjX Qsp Qcl Qcn QcR Qej Qfl.
Import QHI QsJ QHQ QGU Qedt Qee0.
Import Qee4 Qee9.
Import panSem.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YlvQ:N:=Eval vm_compute in key_budget/4999.
Definition YlvR(s:state 64 HostMemory.HostMemory):=exists N n,tally s N/\Yfx s n/\4999*N+n<=key_budget.
Lemma YlvS(s:state 64 HostMemory.HostMemory):YlvR s ->tally s YlvQ.
Proof.
intros(N&n&T&_&Le)ev rec tail C;specialize(T ev rec tail C).
change key_budget with 30000198 in Le;change YlvQ with 6001;lia.
Qed.
Theorem YlvT(start x y:state 64 HostMemory.HostMemory):mapped start ->Y0Q QG.entry_call start ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YlvK x y ->YlvR x ->YlvR y.
Proof.
intros M Pay At On Run On' Step(N&n&T&Pot&Le).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Yfo x On)as(v&G&Nz&Tick).
destruct(Yfo y On')as(v' &G' &Nz' &_).
destruct(Pay _ _ _ At Mx(ex_intro _ v(conj G Nz))Tick Pot Run(ex_intro _ v'(conj G' Nz')))as(m&Pm&Less).
destruct Step as[Same|(More&Drop)].
- exists N,m;split;[exact(Same N T)|split;[exact Pm|lia]].
- exists(N+1),m;split;[exact(More N T)|split;[exact Pm|pose proof(Drop n m Pot Pm);lia]].
Qed.
Theorem YlvU:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start driver head ->~Yl3 head ->Qbp.driver_prefix head x ->Yam Yap x=true ->3<=clock x ->tally x YlvQ).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yab _ _ Ycn Yei)Ykfl))).
intros input ctxt s0 k(D& (Facts&Meter&_) &Fund);cbv zeta in Fund|-*;intros head x Hd Open Pre On Late.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_&_&Pay&_).
pose proof(Ykeu input ctxt s0 k D Meter Sites)as Prem.
pose proof(Qaw.Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock k s0)M Bs(Yfb _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
destruct Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as(((_&_&Later) &LateF) &_).
destruct(LateF(N.le_0_l _))as((Seeds&_) &Replay).
destruct Replay as(_&_&Heads&_).
change(0+1)with 1 in*.
pose proof(QaI.Yas _ _ _ _(Qcj.Yck head x Pre))as Bd;change(clock x<=clock head)in Bd.
destruct(Seeds 1(N.le_refl _))as(Ready&Auth&Prologue&_).
assert(Root:Yoy head).
{ exact(YGG input ctxt s0 k 1 D(QeW.YiC _ _ Ready) (proj1 Auth) (Tr _ U1 P1)U1 P1 head ltac:(lia)Hd). }
apply YlvS.
induction Pre as[|x y Pre IH Ox Run].
- pose proof(path_mapped _ _ _ _ M Hd)as Mh.
destruct(Fund head Hd Mh)as(n&q&Pn&_& (m&l&Pm&Fs& ->) &Cap).
exists 0,m;split;[|split;[exact(YMr head(Ydf head)m eq_refl eq_refl Pm)|unfold key_budget;lia]].
refine(Ylv6 head(Ydf head)0 eq_refl eq_refl _).
exact(Qee3.Ylv3 input ctxt s0 k 1 head D U2 P2(QeW.YiC _ _ Ready)Auth(Y4F start 1(1+1)ltac:(lia)Prologue)Hd ltac:(lia)Root).
- pose proof(evaluate_clock _ _ _ _ Run)as Fall;change(clock y<=clock x-1)in Fall.
pose proof(QaI.Yas _ _ _ _(Qcj.Yck head x Pre))as Bx;change(clock x<=clock head)in Bx.
pose proof(reached_trans _ _ _ _ _ _ Hd(Qcj.Yck head x Pre))as Atx.
refine(YlvT start x y M Pay Atx Ox Run On _(IH Ox ltac:(lia)Bx)).
exact(QeeC.YlvP input ctxt s0 k 1 D U1 P1 Seeds Heads Later head Hd ltac:(lia)Open Root x y Pre Ox Run On ltac:(lia)).
Qed.
End QeeD.
Module QeeE.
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
Import QaP QeQ QU QbM QT QN Qa8 Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import words.
Import QT QN QU QZ Qny QQ Qef.
Import Parameters.
Import QnC Qat Qcg QbM QJ Qa8 QdJO QRM Qedi.
Import alignment.
Import Qat Qa9 QQ QJ QU QT QN QnC Qap Qef Qab QE1 Qedi Qedn QiA.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import Qee5 QeeD.
Import panSem.
  Definition paid_total:N:=Eval vm_compute in 16157*YlvQ+89*(YlvQ*(YlvQ+1)).
Lemma YlvV r n c:n<=2*c+1 ->r+c<=YlvQ ->Ylv7 r n<=paid_total.
Proof.
intros Ln Lr.
assert(A:n*r+r*r<=YlvQ*(YlvQ+1)).
{ rewrite<-N.mul_add_distr_r.
assert(n+r<=2*YlvQ+1-r)by lia.
transitivity((2*YlvQ+1-r)*r);[apply N.mul_le_mono_r;assumption|].
remember(YlvQ-r)as d eqn:E;assert(K:YlvQ=r+d)by lia;rewrite K;replace(2*(r+d)+1-r)with(r+2*d+1)by lia.
rewrite ?N.mul_add_distr_l,?N.mul_add_distr_r;lia. }
change paid_total with(16157*YlvQ+89*(YlvQ*(YlvQ+1)));unfold Ylv7.
assert(16157*r<=16157*YlvQ)by lia;pose proof(N.mul_le_mono_l _ _ 89 A);lia.
Qed.
Definition YlvW:N:=14+paid_total.
Theorem YlvX {F} C(s:state 64 F)tab ks ns os c size stride src count pos:96<=C ->mapped s ->Ya s(strlit "dst")tab ->c<4194304 ->YnX s tab ks ns os c size stride ->Ya s(strlit "src")src ->Yl s src 24=panSem.Word count ->Yl s tab 24=panSem.Word pos ->w2n count+w2n pos<=YlvQ ->Ycl C s YxV YlvW.
Proof.
intros Rate M Dst Origin Rd Src Count Many Le.
assert(H:has_heap s).
{ destruct Rd as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&hpinfo&_).
destruct hpinfo as(hp&Hp&Bounds);exists 0,hp;split;[exact Hp|lia]. }
destruct(YluT _ _ _ _ _ _ _ _ Rd ltac:(first[exact Origin|lia]))as(n&Sn&Bn).
destruct(Qeds.Yluj s tab ks ns os c size stride n Rd Sn)as(pos0&Pos0&Half);rewrite Many in Pos0;injection Pos0 as<-.
pose proof(N.div_mod n 2 ltac:(discriminate))as Dm;pose proof(N.mod_lt n 2 ltac:(discriminate))as Dl.
refine(YiT C s _(5+(2+(1+((4+paid_total)+2))))_ _ _);[|unfold YlvW;lia].
refine(YVe C s _ _ _ _(2+(1+((4+paid_total)+2)))_);intros cap A _.
pose proof(YsQ _ _ _ _ _ _ Src Count A)as ->.
refine(YVe C _ _ _ _ _(1+((4+paid_total)+2))_);intros i Ei _;injection Ei as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
assert(At:reached YxV s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
refine(YiA C entry union_scan _ _ _ _ _).
- refine(YiT C _ _ _ _(YlvA s tab ks ns os c size stride C(proj1 M)Dst ltac:(first[exact Origin|lia])Rate entry count n At M H(conj Rd Sn)_ _)_).
1,2:unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
pose proof(YlvV(YD3 count)n(w2n pos)ltac:(lia)ltac:(pose proof(YkTR count(w2n count) (N.le_refl _)ltac:(change YlvQ with 6001 in Le;lia));lia));lia.
- intros u R Hu;pose proof(YI _ entry _ _ R M)as Mu;apply YoA;[reflexivity|exact Mu|exact Hu|].
intros r0 t0 k0 E0 N0 W0;exact(@YdY F _ YFD(panLang.Return(Const(n2w 0)))2 eq_refl u r0 t0 k0 Mu E0 N0 W0).
Qed.
Print paid_total.
Print YlvW.
End QeeE.
Module QeeF.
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
Import QN QT QJ Qaf Qaq Qav QcT QaW Que QU QbX Qab Qbv.
Open Scope N_scope.
Import Qam Qmt Qcu Qag QaG.
Local Abbreviation root:=Ydt.
Local Abbreviation union:= (Yh guestFn_htab_union_into).
Import Q8e.
Local Opaque Yi evaluate.
Theorem destination_exists {F}(start en:state 64 F)parent:code start=Yi ->YF start parent ->reached root start union en ->exists dst,Ya en(strlit "dst")dst.
Proof.
intros Code Ev R. destruct deletion_checks as(Decl&Parents&Closed&Sites&Check&Fn).
destruct(Ygm union_header(fun _=>false)named_union Decl Parents root start en union Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yf8T site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YaR _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc7 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _ Code Check At))Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybc(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(YlN 136))as[src|]eqn:S;[|discriminate].
injection Args as<-.
unfold Ybc in T;cbn[eval]in T;rewrite(YdQ caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory caller)(parent+n2w 136)%w)in T;injection T as<-.
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ At),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate].
exists(load_table(memory caller)parent 136);reflexivity.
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
Import QaG QJ Qaf QN QT Qap QQ ProtectedGlobal Qag QcK Qk2 Qcu SiteTracker Qaq QZ.
Import panSem.
Import Qk2 Qdx QpI.
Import QSu QRp QaG QU QN QT Qaf QQ QZ ProtectedGlobal Qaq Qas Qae Qab Qap.
Import Qb5y Q9X QaQ Qbv Q9y Qb5z Qb60 Qam QaM Qav Qag QcK Q2V QJ.
Import SiteTracker QtL QDq.
Import lemmas.
Import QT QN QU Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QZ Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw Qag CoreSites2 SiteTracker Qam Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qam Qag Qcs Qjc QcG Qby Qae Q2V QRp QcK Qaq.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QAJ Qmt QZ Que Qap QaG Qaq QQ Qae QN QT QJ QU Qbv Qab Qag.
Import Qk2 Qlc Qav.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ Qag ProtectedGlobal Qae.
Import Qam Qaq Qaf.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA QaW QcT Qef QgV Qow QiB QJZ QLT QLE QbX QtK Qcu QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR Qbb QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef Qav.
Import Classical.
Import QbX Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby Qaf.
Import QeG QaH FrameIterationWork Qab.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 QtL QU Que QaG Qap QZ SiteTracker QbRO QJ QQ QT QN Qbv QAJ ProtectedGlobal.
Import QaQ Qmt QRk QhD QcT QaW Qbp Qaq Qav QaX Qef Qag Qcu Qbb.
Import Qam Q7l Qae QbRy Qcs QbRq QKh QE1 QbAZ Q3y Q8e QPQ QAv QAZ Qgb.
Open Scope N_scope.
Theorem packet_destination {F}(u:state 64 F)child parent prev:mapped u ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YF u parent ->Ya u(strlit "child")child ->YEa u parent prev ->forall en,reached root u union en ->exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ cap<4194304/\ YnX en dst keys nodes ord cap size stride.
Proof.
intros Mu Fr Above Low Gap Act Ch(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold Yl in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp&Ptr&Limit).
rewrite<-Etab in Own,R,Order.
intros en At;destruct(destination_exists u en parent(proj1 Mu)Act At)as(dst&D).
destruct(Yf8V u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfR4 u parent child Mu Act Ch Above Fr)Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite<-Etab;unfold load_table;now rewrite Field).
rewrite E in D;rewrite Etab in R,Order,Keep.
destruct(Yf7A u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YnX en tab keys nodes ord cap size stride).
{ refine(YWM u en tab keys nodes ord cap size stride R(YbH _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists tab,keys,nodes,ord,cap,size,stride;split;[exact D|split;[|exact Re]].
destruct Order as(Base&Orders&Nodes&Keys&Tab).
change(2952790016<=w2n ord)in Base;lia.
Qed.
End QeeF.
Module QeeG.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qaa Qap QaG Qa2 Qbjn QY Qby Qup Qmv Qwr Qad QJs QU Qab QZ QT QQ Qac QJ QcQb QcQa QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QcQa QN QG QaT.
Import words alignment.
Import QcQb Qac QZ QT QU Qcs Qaa Qap QaG QQ QJ QcQl QcQa QY QN QG Qby Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN Qai QN QT QJ QaM Qdc QQ QY QaX Qad Qah QG QU Qaa QhI QaI Qbw QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QaT QZ.
Import panSem.
Import Qas QT QU QQ QO5 Qac QJ Qab QN QaT Qad Qnu Qap QG Qai Qc7 Qa9 Qaa Qat QbaY QY Qah.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QZ QT QU Q7l Qcs Qaa Qap QbJ QaG QQ QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN QG Qa2 Qby Qad QY Qac QjJ Qia Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 Qcp6 QbAp Q8e Qac QaQ Qap QQ QRk Q3y QF4 Qe0.
Import SiteTracker QtL QZ QT QU.
Import QaG Qab QJ.
Import QP2 Qmt QN QhD QAJ Qup Qad Qaa.
Import Qsu Qia QfH QdKv Qbu QjX QfB Qcj Qa3 QaP QaH Qbp Qug Qua Qrm Qyz Qts Qgf QeY Qit Qai Qbw FrameIterationWork QbJ Qb7.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Import QdKz QeeF QdLe QcpK QfB QbF QE1.
Lemma exact_site {F}(iter site:state 64 F):follows_route YwE YR iter YmH site ->exists ep,site=set_var(strlit "err2")(ValWord(n2w 0))ep.
Proof.
intros(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&q6&s6& [= <-] &E6&q7&last& [= <-] &E7&_& ->).
exists s6;inversion E7;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end.
Qed.
Theorem finish_destination input ctxt s0 k(fin u en:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start 1 ->Ykio start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykh5 start ->Ykh6 start ->reached QG.entry_call start Qcs.finish_body fin ->2<=clock fin ->reached Qcs.finish_body fin Ydt u ->reached Ydt u(Yh guestFn_htab_union_into)en ->exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ cap<4194304/\ YnX en dst keys nodes ord cap size stride.
Proof.
intros D start Heads Price(r&z&Top&Ztime)U P Live Stop Fin Fclk Vu Ven.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdDM start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Yfo pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yas _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiFH input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydyd _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(YdyO _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(Yl3 head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Y9W input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZc start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yl in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaK _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YF fin child)by(unfold YF;rewrite Ke;exact Ev).
destruct(YZc start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yl pre rec 16=panSem.Word kd).
{ unfold Yl in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yl pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg7e pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaC pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yl fin rec 0=panSem.Word parent).
{ unfold Yl in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yq by lia;lia]. }
pose proof(QAv.YifF fin u _(proj1 Mf)Vu(proj1 QAv.YifG))as Lu.
destruct(Ykh2 fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
destruct(exact_site _ _ Route)as(ep0& ->).
destruct(evaluate(Qcs.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya7 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact(packet_destination u child parent prev(path_mapped _ _ _ _ Mf Vu)Fp ltac:(lia)Sc Gp1 ActU Kid(YfC _ _ _(Yj5J fin u parent prev Ready Lu))en Ven).
Qed.
End QeeG.
Module QeeH.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 QY Qby Qup Qmv Qwr QJs Qab QT QQ QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QN QG QaT.
Import words alignment.
Import QcQb QT Qcs Qap QQ QJ QY QN QG Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QQ QY QaX QG QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT.
Import panSem.
Import Qas QT QQ QJ Qab QN QaT Qap QG Qa9 Qat QbaY QY.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QQ QJ Qab Q9o QN QG Qa2 Qby QY QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Import Qcp2 QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp.
Import Qcl Qfl QN QT QJ QQ QY QbX QeW QsG SiteTracker FrameIterationWork.
Import QbF.
Import QiA IRBackCapBuilderShift Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YlvY C(region p:prog 64)n:Prop:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)region s ->forall x,reached region s p x ->mapped x ->has_heap x ->Ycl C x p n).
Theorem YlvZ C d region p n:covered_starts(fun _ _ s0 k=>Yfi d s0 k ->forall s,reached QG.entry_call(set_clock k s0)region s ->forall x,reached region s p x ->mapped x ->has_heap x ->Ycl C x p n) ->YlvY C region p n.
Proof.
intro A;refine(YRr d _ _ A _).
intros input ctxt s0 k Calm B s Hs x At M Hp r t w Run N W Al.
pose proof(Y1h _ _ _ _ Calm(reached_trans _ _ _ _ _ _ Hs At))as Cs.
refine(B(raised d s)(Yvq d _ _ _ _ Hs)(raised d x)(Yvq d _ _ _ _ At)M Hp r(raised d t)w(YBl d _ _ _ _ Run N)N _ Al).
rewrite(Y1Y _ d p x Cs);exact W.
Qed.
End QeeH.
Module QeeI.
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
Import QN QT QJ QU QbX Qab Qbv.
Open Scope N_scope.
Import Qmt QaG.
Local Abbreviation root:=Ydt.
Local Abbreviation union:= (Yh guestFn_htab_union_into).
Import Q8e.
Local Opaque Yi evaluate.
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
Import QaG QJ QN QT Qap Qaa QQ ProtectedGlobal QcK Qk2 SiteTracker QZ.
Import panSem.
Import Qk2 Qdx QpI.
Import QSu QRp QaG QU QN QT QQ QZ ProtectedGlobal Qas Qae Qab Qap.
Import Qb5y Q9X QaQ Qbv Q9y Qb5z Qb60 QaM QcK Q2V QJ.
Import SiteTracker QtL QDq.
Import lemmas.
Import QT QN QU Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QZ Qaa.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QT QN QQ QZ Qgk QaG QaH QJ Qa3 QaP Qab QU.
Import Qap Qaa FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Q2V QRp QcK.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QAJ Qmt QZ Qap QaG QQ Qae QN QT QJ QU Qbv Qab.
Import Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR Qbb QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby.
Import QeG QaH FrameIterationWork Qab.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 QtL QU QaG Qaa Qap QZ SiteTracker QbRO QJ QQ QT QN Qbv QAJ ProtectedGlobal.
Import QaQ Qmt QRk QhD Qbp QaX Qef Qbb.
Import Q7l Qae QbRy Qcs QbRq QKh QE1 QbAZ Q3y Q8e QPQ QAv QAZ Qgb.
Open Scope N_scope.
Import QeeF.
Local Opaque evaluate Yi guestAst.
  Theorem Ylva {F}(u:state 64 F)child parent prev:mapped u ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YF u parent ->Ya u(strlit "child")child ->YEa u parent prev ->forall en,reached root u union en ->exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ cap<4194304/\ YnX en dst keys nodes ord cap size stride/\ Yl u parent 136=panSem.Word dst/\Yl en dst 24=Yl u dst 24.
Proof.
intros Mu Fr Above Low Gap Act Ch(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold Yl in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp&Ptr&Limit).
rewrite<-Etab in Own,R,Order.
intros en At;destruct(destination_exists u en parent(proj1 Mu)Act At)as(dst&D).
destruct(Yf8V u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfR4 u parent child Mu Act Ch Above Fr)Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite<-Etab;unfold load_table;now rewrite Field).
rewrite E in D;rewrite Etab in R,Order,Keep.
destruct(Yf7A u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YnX en tab keys nodes ord cap size stride).
{ refine(YWM u en tab keys nodes ord cap size stride R(YbH _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists tab,keys,nodes,ord,cap,size,stride;split;[exact D|split;[|split;[exact Re|split;[exact Htab|]]]].
destruct Order as(Base&Orders&Nodes&Keys&Tab).
change(2952790016<=w2n ord)in Base;lia.
destruct Order as(_&_&_&_&Tab).
unfold Yl;rewrite Mem2;apply Keep;left;pose proof(w2n_lt parent)as Bp;rewrite Yq by lia;lia.
Qed.
End QeeI.
Module QeeJ.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qaa Qap QaG Qa2 Qbjn QY Qby Qup Qmv Qwr Qad QJs QU Qab QZ QT QQ Qac QJ QcQb QcQa QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QcQa QN QG QaT.
Import words alignment.
Import QcQb Qac QZ QT QU Qcs Qaa Qap QaG QQ QJ QcQl QcQa QY QN QG Qby Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN Qai QN QT QJ QaM Qdc QaS QQ QY QaX Qad Qah QG QU Qaa QhI QaI Qbw QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QjI QaT QZ.
Import panSem.
Import Qas QT QU QQ QO5 Qac QJ Qab QN QaT Qad Qnu QjI Qap QG Qai Qc7 Qa9 Qaa Qat QbaY QY Qah.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QZ QT QU Q7l Qcs Qaa Qap QbJ QaG QQ QjI QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN QG Qa2 Qby Qad QY Qac QjJ Qia Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Open Scope N_scope.
Import ListNotations.
Import Qcp2 Qcp6 QbAp Q8e Qac QaQ Qap QQ QRk Q3y QCn QF4 Qe0.
Import SiteTracker QtL QZ QT QU.
Import QaG Qab QJ.
Import QP2 Qmt QN QhD QAJ Qgb QaS Qup Qad Qaa.
Import Qsu QkE Qia QfH QdKv QdKw QWI Qbu QjX QfB Qcj Qa3 QaP QaH Qbp Quh Qug Qua Qrm Qyz Qts Qgf QeY Qit QlR QcKa Q9b QjI Qai Qbw FrameIterationWork QbJ Qb7.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QdKz QeeF QdLe QcpK QfB QbF QE1.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qaa Qap QaG Qa2 Qbjn QY Qby Qup Qmv Qwr Qad QJs QU Qab QZ QT QQ Qac QJ QcQb QcQa QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QcQa QN QG QaT.
Import words alignment.
Import QcQb Qac QZ QT QU Qcs Qaa Qap QaG QQ QJ QcQl QcQa QY QN QG Qby Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN Qai QN QT QJ QaM Qdc QaS QQ QY QaX Qad Qah QG QU Qaa QhI QaI Qbw QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QjI QaT QZ.
Import panSem.
Import Qas QT QU QQ QO5 Qac QJ Qab QN QaT Qad Qnu QjI Qap QG Qai Qc7 Qa9 Qaa Qat QbaY QY Qah.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QZ QT QU Q7l Qcs Qaa Qap QbJ QaG QQ QjI QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN QG Qa2 Qby Qad QY Qac QjJ Qia Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Open Scope N_scope.
Import ListNotations.
Import Qcp2 Qcp6 QbAp Q8e Qac QaQ Qap QQ QRk Q3y QCn QF4 Qe0.
Import SiteTracker QtL QZ QT QU.
Import QaG Qab QJ.
Import QP2 Qmt QN QhD QAJ Qgb QaS Qup Qad Qaa.
Import Qsu QkE Qia QfH QdKv QdKw QWI Qbu QjX QfB Qcj Qa3 QaP QaH Qbp Quh Qug Qua Qrm Qyz Qts Qgf QeY Qit QlR QcKa Q9b QjI Qai Qbw FrameIterationWork QbJ Qb7.
Open Scope N_scope.
Import QdKz QeeG.
Local Opaque evaluate Yi guestAst.
  Theorem Ylvb input ctxt s0 k(fin u en:T)few:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start 1 ->Ykio start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->Yj3q start 0 ->Yf2m start 0 ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykh5 start ->Ykh6 start ->reached QG.entry_call start Qcs.finish_body fin ->2<=clock fin ->reached Qcs.finish_body fin Ydt u ->reached Ydt u(Yh guestFn_htab_union_into)en -> (forall head pre,reached QG.entry_call start driver head ->~Yl3 head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->clock fin<clock pre ->Qedt.tally pre few) ->exists src count dst pos keys nodes ord cap size stride,Ya en(strlit "src")src/\Yl en src 24=panSem.Word count/\ Ya en(strlit "dst")dst/\cap<4194304/\YnX en dst keys nodes ord cap size stride/\Yl en dst 24=panSem.Word pos/\w2n count+w2n pos<=few.
Proof.
intros D start Heads Price(rtop&ztop&Top&Ztime)Facts Clean U P Live Stop Fin Fclk Vu Ven Few.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdDM start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Yfo pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge)as Visit.
assert(Later:clock fin<clock pre)by(pose proof(Yas _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
assert(Late:2<=clock pre)by lia.
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiFH input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydyd _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(YdyO _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(Yl3 head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Y9W input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZc start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yl in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaK _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YF fin child)by(unfold YF;rewrite Ke;exact Ev).
destruct(YZc start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yl pre rec 16=panSem.Word kd).
{ unfold Yl in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yl pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg7e pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaC pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(Full _ _ _ Chain)as((l& (_& (PackC&Tail&_) &_)) &_).
pose proof(Tail parent prev(or_introl eq_refl))as PackP.
destruct PackC as(tab&keys&nodes&ord&tcap&size&stride&P136&Ready&Order&_&Rord&_).
destruct(Ykgp pre child tab keys nodes ord tcap size stride Ready Order ltac:(lia))as(count&P24&Small).
assert(Tabs:scratchStart<=w2n tab/\w2n tab+88<=w2n child)by(destruct Order as(O1&O2&O3&O4&O5);lia).
destruct Tabs as(T0&T1).
assert(RecTab:w2n rec<=w2n tab)by(destruct Order as(O1&O2&O3&O4&O5);lia).
pose proof(Ykgh pre parent prev child tab PackP Fp Fc Gp0 T0 T1)as OwnP.
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yl fin rec 0=panSem.Word parent).
{ unfold Yl in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yq by lia;lia]. }
pose proof(QAv.YifF fin u _(proj1 Mf)Vu(proj1 QAv.YifG))as Lu.
destruct(Ykh2 fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
pose proof(f_equal(@memory 64 _)Eq)as Mu;change(memory u=memory m)in Mu.
pose proof(f_equal(@memory 64 _)Fsn)as Msn;change(memory sn=memory fin)in Msn.
pose proof(Y8 _ _ _ _ Psn)as Stage.
pose proof(path_mapped _ _ _ _ Mf Stage)as Mrs.
destruct(YgNb input ctxt s0 k 1 fin child D Heads Fin ltac:(lia)ActF)as(Rows&Data).
pose proof(YV1 fin sn child(f_equal(@memory _ _)Fsn)(f_equal(@memaddrs _ _)Fsn)(f_equal(@be _ _)Fsn)Rows)as Seed.
assert(FlagS:Yl sn child 160=panSem.Word(n2w 0)).
{ destruct(classic(kd=n2w 2))as[Two|Other];[|rewrite<-(Skip Other);unfold Yl in Flag|-*;rewrite<-Mu;exact Flag].
destruct(classic(Yl sn child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact Z|exfalso].
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yl fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yifd fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
apply NZ;unfold Yl in NZ,Flag|-*;rewrite Mu in Flag.
rewrite(proj2(YgNc fin sn m child Mrs Fsn Kn Ks NZ Seed Data Pre)(child+n2w 160)%w)in Flag;[exact Flag|].
change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
destruct(YdDY _ site Ci Route)as(mid&ep&_&Mid&Epi&End).
assert(Same:Yj fin=Yj pre).
{ change(Yj mid=Yj pre)in Mid;rewrite Fs,End,<-Mid;apply(Yi0s mid ep child).
- change(code(Yj mid)=Yi);rewrite Mid;exact Ci.
- unfold YF;rewrite(f_equal(@globals 64 _)Mid:globals mid=globals pre);exact Ev.
- unfold Yl in FlagS|-*;rewrite(f_equal(@memory 64 _)Mid:memory mid=memory pre),<-Hi,<-Msn;[exact FlagS|].
change(w2n Yy)with scratchStart;rewrite Yq by lia;lia.
- exact Epi. }
pose proof(f_equal(@memory 64 _)Same)as Mfp;change(memory fin=memory pre)in Mfp.
pose proof(f_equal(@globals 64 _)Same)as Gfp;change(globals fin=globals pre)in Gfp.
  assert(Keep:(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory m a=memory pre a) /\memory m(child+n2w 136)%w=memory pre(child+n2w 136)%w).
{ destruct(classic(kd=n2w 2))as[Two|Other].
2:{ rewrite(Skip Other),Msn,Mfp;split;reflexivity. }
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yl fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yifd fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
rewrite<-Mfp,<-Msn;split.
- exact(proj1(proj2(Clean fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)))).
- exact(Ykge input ctxt s0 k 0 136 eq_refl D U P Facts fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)). }
destruct Keep as(Keep&Keep136).
destruct(YiJY fin sn m Mf Fsn Pre)as(_&Grow).
assert(Alloc:YaJ sourceBase(globals u)).
{ apply(Yifb m u v ww _ Eq),Grow;rewrite Gfp;destruct Ready as(ks&ns&od&pos&next&rt&tg&c&_&_&_&_&_&_&_&_&_&_&_&_&_&A&_);exact A. }
destruct Alloc as(hp&Ptr&_&Lim).
pose proof Fp as(_&FpHi&_);change(w2n parent+280<=2965299200)in FpHi.
assert(OwnU:YjJ u parent(Ykgg parent child tab)).
{ apply(Ykh3 pre u parent _);[| |exact FpHi|exact OwnP].
- intros a A0 A1(lg&Lg&La);rewrite Mu;apply Keep;[|right];destruct PackP as(tp&kp&np&op&cp&zp&dp&_&_&Op&_&Gpp&Low&_);pose proof(Low lg Lg);destruct Op as(Q1&Q2&Q3&Q4&Q5);lia.
- unfold Yl;rewrite Mu;apply Keep;rewrite Yq by lia;lia. }
pose proof(path_mapped _ _ _ _ Mf Vu)as Muu.
destruct(Ykh4 u en parent child tab count hp Muu ActU Kid OwnU Ptr Lim Fp Fc ltac:(lia)T0 T1)as(Src&Cell).
- unfold Yl in P136|-*;rewrite Mu,Keep136;exact P136.
- unfold Yl in P24|-*;rewrite Mu,Keep;[exact P24|rewrite Yq by lia;lia|left;rewrite Yq by lia;lia].
- exact Ven.
- pose proof(Few head pre Head Open Prefix On Later child rec _ Chain)as Total.
change(Qedt.YJd pre child+(Qedt.YJd pre parent+Qedt.Y5D pre rest)<=few)in Total.
assert(Kchild:Qedt.YJd pre child=w2n count)by(unfold Qedt.YJd;rewrite P136,P24;reflexivity).
assert(PackU:YEa u parent prev).
{ destruct(exact_site _ _ Route)as(ep0&Es);subst site.
destruct(evaluate(Qcs.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya7 _ _ _ _ _ _ _ _ Fin Top Run)as Endc.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as ReadyP.
exact(YfC _ _ _(Yj5J fin u parent prev ReadyP Lu)). }
destruct(QeeI.Ylva u child parent prev Muu Fp ltac:(lia)Sc Gp1 ActU Kid PackU en Ven)as(dst&k1&n1&o1&c1&z1&d1&Dst&Orig&Rd&Pd&Pc).
destruct PackP as(tp&kp&np&op&cp&zp&dp&Tp&_&Op&_&Gpp&_).
assert(TpLow:w2n prev<=w2n tp/\w2n tp+88<=w2n parent)by(destruct Op as(Q1&Q2&Q3&Q4&Q5);lia).
assert(Up:Yl u parent 136=Yl pre parent 136)by(unfold Yl;rewrite Mu;apply Keep;[rewrite Yq by lia;lia|right;rewrite Yq by lia;lia]).
rewrite Up,Tp in Pd;injection Pd as<-.
assert(Ut:Yl u tp 24=Yl pre tp 24)by(unfold Yl;rewrite Mu;apply Keep;[rewrite Yq by lia;lia|right;rewrite Yq by lia;lia]).
destruct(Yl en tp 24)as[pos]eqn:Pos.
assert(Kparent:Qedt.YJd pre parent=w2n pos)by(unfold Qedt.YJd;rewrite Tp,<-Ut,<-Pc;reflexivity).
exists tab,count,tp,pos,k1,n1,o1,c1,z1,d1.
refine(conj Src(conj Cell(conj Dst(conj Orig(conj Rd(conj Pos _))))));lia.
Qed.
End QeeJ.
Module QeeK.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 QY Qby Qup Qmv Qwr QJs Qab QT QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQc QN QaT.
Import words alignment.
Import QcQb QT Qcs Qap QJ QY QN Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QY QaX Qaw QhI QaI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT Qaf.
Import panSem.
Import Qas QT QO5 QJ Qab QN QaT Qnu Qap Qc7 Qa9 Qat QbaY QY Qaw.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QJ Qab Q9o QN Qa2 Qby QY QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Import Qcp2 QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp.
Import QdKz Qcn QcR Qej Qfl Qsu QN QT QJ Qcj Qaf QY QbX Qcy Qaw QdKx Qb6 QeW QhQ QsG QbL SiteTracker FrameIterationWork.
Import Qsp QdLg QbF.
Import QiA IRBackCapBuilderShift Qcg.
Open Scope N_scope.
Import QeeH QeeJ QeeD QeeE.
Import panSem.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem Ylvc C:96<=C ->YlvY C YR(Yh guestFn_htab_union_into)YlvW.
Proof.
intro Rate;refine(YlvZ C 3 _ _ _ _).
refine(Ya8 _ _ _(Yab _ _ Ykj8(Yab _ _ Ye5(Yab _ _ Ykgi(Yab _ _ Ycn(Yab _ _ Yei YlvU)))))).
intros input ctxt s0 k(Price&D&Open&Facts& (Meter&_) &Tallies) (result&last&Top&_&Ztime)s At en Inside Men Hen.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock k s0)M Bs(Yfb _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YM1 start(0+1))by(intros q Late R;exact(YGG input ctxt s0 k(0+1)D(YiC _ _ Setters) (proj1(Ym0 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YM1 start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj43 input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3u input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:Ykh5 start).
{ intros head pre Hd Px On Late Op.
pose proof(Yas _ _ _ _(Qcj.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykh6 start).
{ intros head pre Hd Px On Late Dn;exact(Yj41 input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(YkhM s en(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).
pose proof(reached_trans _ _ _ _ _ _ At Fin)as LF.
destruct(evaluate(Qcs.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(Yas _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(Ylvb input ctxt s0 k fin u en YlvQ D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))Facts0 Clean0 U1 P1 Lv St LF Late Vu Ven)as(src&count&dst&pos&keys&nodes&ord&cap&size&stride&Src&Cell&Dst&Origin&Ready&Pos&Small).
{ intros head pre Hd Op Px On Lt;exact(Tallies head pre Hd Op Px On ltac:(lia)). }
exact(YlvX C en dst keys nodes ord cap size stride src count pos Rate Men Dst Origin Ready Src Cell Pos Small).
Qed.
End QeeK.
Module QeeL.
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
Import Qwb QJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QFL QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import QxV.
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
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QFL.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Q3m.
Import QeaY.
Import Q3m QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QFL Qeaa Qeab.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qeac Qeae Qeb4 Qeb6 QebF QedY.
  Definition fine_ranges:list rng:=Eval vm_compute in List.app[(96,159);(160,164);(165,239);(241,241);(242,242);(243,243);(244,244);(254,2^64-1)] (List.map(fun k=>(N.of_nat k,N.of_nat k)) (List.app(List.seq 0 84) (List.app(List.seq 86 10) (List.seq 246 8)))).
  Definition transient_mid T X P:=fold_live lean_rate T X P 200[(strlit "op_tstore",[]:list rng)] (low_mid T X P).
Definition low_mid_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(List.app open_rows(transient_mid T X P)))fine_ranges.
Definition low_mid_flat_of:=match low_mid_most with Some n=>n|None=>0 end.
Definition low_mid_flat:=Eval vm_compute in low_mid_flat_of.
Lemma low_mid_checked:YdF low_mid_most low_mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:QdzB.YoS Q9E.rate root start(Qff.Ybh Q9E.rows).
Lemma transient_mid_hold:List.Forall(Ybs lean_rate root start) (transient_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
unfold transient_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_mid_hold root start Given Pre Hot)].
Qed.
End Alive.
End QeeL.
Module QeeM.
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
Import Qfl QaP QbM.
Import Qcz Qwb QJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum Qbc QbM QaF Qab.
Import QbS QrF.
Import Qcm Qcz Qds Qfo Qcg QEz QF2 QFL QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import QxV.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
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
Import Qjv QBv Qwa QfY Qiq QT Qkz Qvr QaF QeG Qa3 QaQ QoL QQ QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qao Qay.
Import QJ Qbc QbS FrameIterationWork Qcm QlP.
Import QaP Qzk Qfl QwT Qa2 QjS Qjq Qdx Qcz Qcg Qff QlB.
Import QGP QeW Qff QKA QFL.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Q3m.
Import QeaY.
Import Qao Qay QbM Qbc Qgz QlP QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QwT QjS Qfl QrF QBT QQ Qjq Qcz Qcg Qvu Qhf Qfo QeC.
Import QaF FrameIterationWork Qcm Qab.
Import QlB QyD Qeac QeeL QFL Qeaa Qeab.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QebF QedY.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk op_rows op_loops Yel YfW fold_live grow.
  Definition low_quick_price:=Eval vm_compute in 139+low_mid_flat.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:QdzB.YoS Q9E.rate root start(Qff.Ybh Q9E.rows).
  Hypothesis Calls:List.Forall(Ybs lean_rate root start)open_rows.
Let skip:=[84;85;240;245].
Lemma low_ranges:List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)fine_ranges))Ykdg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mid_alive(s:state 64 F)a:List.In a fine_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->Ycl lean_rate s dispatcher low_mid_flat.
Proof.
intros Ia Site M H Kn.
destruct(YD4 _ _ _ a(YdT _ _ low_mid_checked)Ia)as(j&Q&Le).
exact(YiT _ _ _ _ _(lwalk_ok _ _ _ _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (proj2(List.Forall_app _ _ _) (conj Calls(transient_mid_hold root start Given Pre Hot)))200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Theorem low_opcodes s t k:reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->has_heap t/\room t<=room s/\ (k+lean_rate*room t<=low_quick_price+lean_rate*room s \/(exists b j,List.In(w2n b)skip/\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
Proof.
intros At M Heap Run W.
destruct(YdS _ s t None YYS M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
pose proof low_ranges as All.
destruct(classic(YbS s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(Ym9 s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybp(YaZ s)pc)in*;set(entry:=Ya2 at_call(w2w b))in*.
destruct(YhL at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\alive r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yj t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YMb YA 3 _ _ YW8(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yj t)<=room z);rewrite Same;exact(proj1(YdS _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None Y1v Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (Ykdh b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
pose proof(Yk6 root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yjn root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(Yc8 y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,Ya2 in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Ykdp a _ Ha). }
destruct(mid_alive entry a Ia There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change low_quick_price with(139+low_mid_flat);lia.
Qed.
End Round.
End QeeM.
Module QeeN.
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
Import QJ Qff.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qoq Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QrL.
Import Qds Qfo Qcg QcO QF2 QDg QFL QpU QU3.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import QxV.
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
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff Qoq.
Import QrL QGP QeW Qff QKA QFL QeaW.
Import QU3 QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ.
Import QeaY.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QjS Qfl Qjq Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QyD QeeM QlQ QFL Qeab.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qeb5 QebF.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk YbL low_opcodes.
  Lemma extras_from {F} (s:state 64 F):List.Forall(YaW YR s)Yfd ->YbZ YR s(Yh guestFn_destroy_storage)YiL ->List.Forall(YaW YR s)extras.
Proof.
intros G Site;unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdK _ _ "destroy_storage" _ _ _ Site);vm_compute;reflexivity|exact(List.Forall_inv_tail G)].
- constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]].
Qed.
Lemma more_from {F} (s:state 64 F):List.Forall(YaW YR s)Yfd ->YbZ YR s(Yh guestFn_destroy_storage)YiL ->List.Forall(YaW YR s)more_extras.
Proof. intros G Site;exact(more_given _ _(extras_from s G Site)). Qed.
Lemma hot_inside {F} root(start s:state 64 F):reached root start YR s ->QdzB.YoS Q9E.rate root start(Qff.Ybh Q9E.rows) ->QdzB.YoS Q9E.rate YR s(Qff.Ybh Q9E.rows).
Proof. intros At E f ps body rt n D Q;exact(QdzB.hot_inside _ _ _ _ _ _ _ At(E f ps body rt n D Q)). Qed.
Section Premises.
Hypothesis Sm:YmP YR(Yh guestFn_destroy_storage)YiL.
Hypothesis Given:YkR Yfd.
Lemma select_edge {F} (s:state 64 F):reached YR s(Seq Yex Ybo) (YaZ s).
Proof. refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). Qed.
End Premises.
End QeeN.
Module QeeO.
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
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ Qce.
Import alist.
Import Qhf.
Import QpU QiA QlQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P:list YbJ.
Variable R:list YbJ.
Variable Mk:prog 64 ->option N.
Fixpoint Yeeh(p:prog 64):bool:=match Mk p with Some _=>true|None=>match p with|Seq a b|If _ a b=>orb(Yeeh a) (Yeeh b) |Dec _ _ _ a|DecCall _ _ _ _ a|While _ a=>Yeeh a|_=>false end end.
Fixpoint mwalk fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match(if lethal p then Some 0 else if orb(special(YkZb::R)p) (Yeeh p)then match p with|Seq a b=>match Mk p with Some n0=>plus(Some 1) (plus(Some n0) (mwalk fuel[]b))|None=>if YM7 a then plus(Some 1) (plus(Ywm T X l a) (option_map(fun n=>n-C) (mwalk fuel(stay a l)b)))else plus(Some 1) (plus(mwalk fuel l a) (if gone l a then Some 0 else mwalk fuel(behind a l)b))end|If e a b=>let g:=flat(range l e)in plus(Some(YA p)) (if snd g=?0 then mwalk fuel(refine e false l)b else if 1<=?fst g then mwalk fuel(refine e true l)a else match mwalk fuel(refine e true l)a,mwalk fuel(refine e false l)b with Some x,Some y=>Some(N.max x y)|_,_=>None end) |Dec x _ e q=>plus(Some(YA p)) (mwalk fuel(setr x(range l e)l)q) |DecCall x sh f args q=>plus(Some(YA p)) (match Ybh R f(List.map(range l)args)with Some n=>plus(Some n) (mwalk fuel(rdrop x l)q)|None=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(option_map fst(T f(List.map(range l)args))) (option_map(fun n=>n-C*gap_of f l args) (mwalk fuel(rdrop x l)q))else None end) |panLang.Call kind f args=>if negb(YkZc kind)then walk C T X P fuel l p else if Yg8 p then plus(Some(YA p)) (plus(Ybh R f(List.map(range l)args)) (match kind with Some(_,Some(_,(_,h)))=>mwalk fuel[]h|_=>Some 0 end))else None|_=>Ywm T X l p end else Ywm T X l p)with Some n=>Some n|None=>Ywm T X l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YtU root start f args out.
Hypothesis Xs:YAs root start X.
Local Abbreviation Ybs:=(QlQ.Ybs C root start).
Hypothesis Ps:List.Forall(Yb2 C root start)P.
Hypothesis Rs:List.Forall Ybs R.
Hypothesis Mks:forall a b n(s:state 64 F),Mk(Seq a b)=Some n ->reached root start(Seq a b)s ->mapped s ->has_heap s ->Ycl C s a n.
Lemma Ylvd f es n vs body ls sh(s:state 64 F)l:Ybh R f(List.map(range l)es)=Some n ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->has_heap s ->knows s l ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->Ycl C(set_locals ls(dec_clock s))body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as[|[g[pats k]]r Hd Hr IH];cbn[Ybh]in Q;[discriminate Q|].
destruct(Yc8 f g)as[->|Df];cbn[andb]in Q;[|exact(IH Hr Q)].
destruct(QeC.fits _ pats)eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D(set_locals _(dec_clock s))vs Rb M H eq_refl Shp(fits_sound _ _ _ Ft A)).
Qed.
Lemma Ylve l p n(s:state 64 F):Ywm T X l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Ycl C s p n.
Proof. intros Q Re M H K;destruct(YJN T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(YoA C s p n Fl M H B). Qed.
Theorem Ylvf fuel:forall p l n(s:state 64 F),mwalk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Ycl C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn[mwalk]in Q].
lazymatch type of Q with(match ?w with Some _=>_|None=>_ end)=_=>destruct w as[m0|]eqn:Q0;[injection Q as ->;rename Q0 into Q|exact(Ylve l p n s Q Re M H K)]end.
destruct(lethal p)eqn:Le.
{ injection Q as<-;destruct p;try discriminate Le;apply YkZ8;exact(proj1(negb_true_iff _)Le). }
clear Le;destruct(orb(special(YkZb::R)p) (Yeeh p))eqn:Sp;[|exact(Ylve l p n s Q Re M H K)].
clear Sp;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(Ylve l _ n s Q Re M H K).
- apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply YVe;intros v V Shp.
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- destruct(Mk(Seq p1 p2))as[n0|]eqn:Mq.
{ apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply plus_some in Q as(a&b& [= <-] &Qb& ->).
apply YiA;[exact(Mks _ _ _ s Mq Re M H)|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(knows_none _ u)). }
destruct(YM7 p1)eqn:Cp;apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
+destruct(mwalk fuel _ p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
destruct(YJN T X root start Ts Xs l p1 a s Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M K)as[B Fl].
apply YkZ7;[exact M|exact H|exact Fl|exact B|intros u E;exact(YkUz s u p1 Cp M E)|intros u E Hu].
exact(IH _ _ _ _ Qc(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(YkV5 p1 l s u K E)).
+apply YiA;[exact(IH _ _ _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(YkV6 p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(knows_behind p1 l s u K E)).
- apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply YkZ6;intros w V.
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run _ _ _ s w V))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(N.eqb_spec(snd(flat(range l e)))0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(mwalk fuel _ p1)as[a|];[|discriminate Q];destruct(mwalk fuel _ p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YiT C _ _ _ _(IH _ _ _ _ Qb Edge M H Kr)(N.le_max_r _ _)).
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(N.leb_spec 1(fst(flat(range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(mwalk fuel _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(mwalk fuel _ p2)as[b|];[|discriminate Q];injection Q as<-.
exact(YiT C _ _ _ _(IH _ _ _ _ Qa Edge M H Kr)(N.le_max_l _ _)).
- destruct(YkZc kind)eqn:Hk;cbn[negb]in Q;[|exact(YkZ4 C s _ n(walk_ok C T X P root start Ts Xs Ps fuel _ l n s Q Re M H K))].
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
apply alive_call;[exact M| |exact Pure| |].
+intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(Ylvd _ _ a vs body ls rt s l Qa(reached_child _ _ _ _ _ _ Re(called_run _ _ _ s body ls rt En))M H K V L).
+intros dst tag key hd ->;cbn[YkZc]in Hk;destruct(Yc8 tag evm_tag);[assumption|discriminate Hk].
+intros dst tag key hd en ->Step Me He;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(knows_none _ en)).
- apply plus_some in Q as(x0&y0& [= <-] &Q& ->).
assert(Cont:forall b,mwalk fuel(rdrop y l)p=Some b ->forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Ycl C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth)). }
destruct(Ybh R _ _)as[a0|]eqn:Rt.
+apply plus_some in Q as(a&b& [= <-] &Qb& ->);apply YuU;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(Ylvd _ _ a0 vs body ls rt s l Rt(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M H K V L).
+destruct(floor_ok _)eqn:Fl;[|discriminate Q];apply plus_some in Q as(a&b&Qa&Qb& ->).
destruct(T _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-.
destruct(mwalk fuel _ p)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply Yzn;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
*intros body ls rt En r t k E Nt W;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(proj1(YEH root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W)).
*intros body ls rt v z En E Fr;unfold gap_of.
destruct(Yc8 f alloc_name)as[->|_];[|lia].
destruct args as[|e0[|? ?]];try lia.
destruct(eval s e0)as[[[w]| |]|]eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(alloc_less _ s e0 w body ls rt v z M H Ev(proj1 Rg)En E). }
all:exfalso;clear -En Ev M;destruct En as(vs&V&L&_);cbn[extra.OPT_MMAP]in V;rewrite Ev in V;first[discriminate V|injection V as<-;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
  Definition Ylvg fuel(a:mlstring*list rng):list YbJ:=match FLOOKUP Yi(fst a)with None=>R|Some(ps,(p,_))=>match mwalk fuel(List.combine(List.map fst ps) (snd a))p with None=>R|Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::R else R end end.
Lemma Ylvh fuel a:List.Forall Ybs(Ylvg fuel a).
Proof.
unfold Ylvg;destruct(FLOOKUP Yi(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(mwalk fuel _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in*;rewrite D in D';injection D' as<- <- <-.
refine(Ylvf fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition Ylvi C T X P Mk fuel l R:list YbJ:=List.fold_left(fun R a=>Ylvg C T X P R Mk fuel a)l R.
Lemma Ylvj {F:Type} root(start:state 64 F)C T X P Mk fuel l:(forall f args out,T f args=Some out ->YtU root start f args out) ->YAs root start X ->List.Forall(Yb2 C root start)P -> (forall a b n(s:state 64 F),Mk(Seq a b)=Some n ->reached root start(Seq a b)s ->mapped s ->has_heap s ->Ycl C s a n) ->forall R,List.Forall(Ybs C root start)R ->List.Forall(Ybs C root start) (Ylvi C T X P Mk fuel l R).
Proof. intros Ts Xs Ps Mks;induction l as[|a l IH];intros R E;[exact E|unfold Ylvi in*;cbn[List.fold_left];apply IH;exact(Ylvh C T X P R Mk root start Ts Xs Ps E Mks fuel a)]. Qed.
End QeeO.
Module QeeP.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qaa Qap Qa2 QY Qby Qup Qmv Qwr QJs Qab QT QQ Qac QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QN QG QaT.
Import words alignment.
Import QcQb Qac QT Qcs Qaa Qap QQ QJ QcQl QY QN QG Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QQ QY QaX QG Qaw Qaa QhI QaI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QaT Qaf.
Import panSem.
Import Qas QT QQ QO5 Qac QJ Qab QN QaT Qnu Qap QG Qc7 Qa9 Qaa Qat QbaY QY Qaw.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qaa Qap QQ QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN QG Qa2 Qby QY Qac QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Import Qcp2 Q8g Qac QaQ Qap QRk Q3y QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup Qaa QdKv Qbu Qa3 QaP QaH Qbp Qug.
Import QrC QdKz Qcl Qcn QcR Qej Qfl Qsu QCY QN QT QJ QQ Qcj Qcp6 Qaf QY QbX Qcy Qaw QdKx Qb6 QeW QhQ QsG QbL Qmt SiteTracker FrameIterationWork.
Import Qsp Qny QcZZ QdL6 QdL0 QdL7 QdL5 QdL2 QiA Qedd Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem merge_read_alive C(u s:T):YkhC<=C*16 ->mapped u ->Ykh8 u ->reached Ydt u(Seq YoK Yu2)s ->has_heap s ->Ycl C s YoK scan_steps.
Proof.
intros Rate Mp(parent&child&tab&hp&Ev&Kid&Own&Ptr&Lim&Fp&Fc&Below&T0&T1)As Hs.
pose proof Fp as(_&Up&_);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(YfR4 u parent child Mp Ev Kid ltac:(lia)Fp s As)as Pre.
pose proof(Yf7F u s parent _ Fp Pre Own)as Owns.
refine(scan_alive C _ _ parent hp(fun a=>a=(parent+n2w 88)%w)Rate Mp Fp Ev Ptr Lim _ eq_refl(reached_child _ _ _ _ _ _ As(seq_left_run _ _ _))_ Hs).
- intros a ->;right;rewrite Yq by lia;lia.
- exact(YifN _ _ _ _(fun a Read=>or_introl Read)Owns).
Qed.
Theorem logs_alive_in_rounds C:YkhC<=C*16 ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YR s ->forall en,reached YR s(Seq YoK Yu2)en ->has_heap en ->Ycl C en YoK scan_steps).
Proof.
intro Rate;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ykgi)(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei))))).
intros input ctxt s0 k(D&Open&Facts&Meter&_)s At en Inside Hs.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock(k+2)s0)M Bs(Yfb _(proj1 M)Sites))as(U&P).
set(start:=set_clock(k+2)s0)in*.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YM1 start(0+1))by(intros q Late R;exact(YGG input ctxt s0(k+2)(0+1)D(YiC _ _ Setters) (proj1(Ym0 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YM1 start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj43 input ctxt s0(k+2)1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3u input ctxt s0(k+2)0 D Heads1 Made)as Facts0.
assert(Lv:Ykh5 start).
{ intros head pre Hd Px On Late Op.
pose proof(Yas _ _ _ _(Qcj.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykh6 start).
{ intros head pre Hd Px On Late Dn;exact(Yj41 input ctxt s0(k+2)0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(YkhT s en(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).
pose proof(Yg3 2 _ _ _ _(reached_trans _ _ _ _ _ _ At Fin))as LF.
pose proof(Ykh9 input ctxt s0(k+2)(Ycw 2 fin)(Ycw 2 u)D Heads1 Facts0 Clean0 U1 P1 Lv St LF(N.le_add_l _ _) (Yg3 2 _ _ _ _ Vu))as Ready.
exact(merge_read_alive C u en Rate(path_mapped _ _ _ _(M:mapped(set_clock k s0)) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Fin Vu)))Ready Ven Hs).
Qed.
End QeeP.
Module QeeQ.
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
Import Qab QaZp QaM QaX QaQ Qx2 Qat QaCs.
Import QN QT QJ Qem QeN Qcl QdJH Qfl.
Import QbY QdJG QdJI Qhj QY Qa8 FrameIterationWork QG.
Import QcL QQ QnT QaE ProtectedGlobal Qao Qay QbM.
Import Q49 Qcg Qcz Qas QdM2 QdLx QjJ.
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
Import QaD QfL Qas QT Qdv QBm Qb51 QaE QnT QQ QN QaT Qcp Qup Qab QjJ QdM4 Qcg Qcz QiA QdUr Qcl Qfl Q49 QJ QY Qao Qay QbM QbT.
Import IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition quick_price:N:=Eval vm_compute in 7+journal_fee 60723*524288.
Definition quick_bound {F} (s:state 64 F) (r:option(panSem.result 64)) (t:state 64 F)k:Prop:=has_heap s ->alive r=true ->forall C,12<=C ->k+C*room t<=quick_price+C*room s/\has_heap t.
  Definition quick_undo {F} (s:state 64 F):Prop:=forall r t k,evaluate(Yh guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_state_restore)s=Some k ->quick_bound s r t k.
Definition quick_reached {F} root(start:state 64 F):Prop:=forall(s:state 64 F)r t k,reached root start(Yh guestFn_state_restore)s ->mapped s ->evaluate(Yh guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_state_restore)s=Some k ->quick_bound s r t k.
Lemma quick_floor:Qcg.floor_ok(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma quick_flat {F} (s:state 64 F)n:mapped s ->n<=quick_price ->QbT.Ybq s(Yh guestFn_state_restore)n ->quick_undo s.
Proof.
intros M Le B r t k E N W H A C _.
pose proof(YoA C s(Yh guestFn_state_restore)n quick_floor M H B r t k E N W A)as[X Y];split;[lia|exact Y].
Qed.
Lemma body_alive_none {F} (s t:state 64 F)r:mapped s ->evaluate(journal_body,s)=(r,t) ->alive r=true ->r=None.
Proof.
intros M E A;pose proof(YiM journal_body ltac:(vm_compute;reflexivity)_ _ _ E)as X;destruct r as[[]|];try discriminate A;try reflexivity;try(exfalso;exact X).
cbn[alive]in A;destruct(Qds.Yc8 m evm_tag)as[->|];[|discriminate A].
destruct(quiet_ok(clock s)journal_body s t _(N.le_refl _)M ltac:(vm_compute;reflexivity)E).
Qed.
Theorem loop_alive {F} C(s:state 64 F):12<=C ->YkjV s ->mapped s ->has_heap s ->Ycl C s YAu(4+journal_fee 60723*Yx0 s).
Proof.
intros Rate P M Hp.
set(Inv:=fun(st:state 64 F)v=>(mapped st/\has_heap st/\witer journal_guard journal_body s st) /\v=journal_fee 60723*Yx0 st).
refine(Qedr.alive_potential C Inv journal_guard journal_body eq_refl _ _ _ _ s _(N.le_refl _)_).
- intros st v flag u j((Map&Heap&Wi) & ->)G Nz Pos B W.
destruct(P st Wi)as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&prior&Lv).
pose proof(YkjT st u bs pl rows n bo arr tx log buf address msg fence first prior flag j Map Lv G Nz B W)as Cost.
pose proof(Yapo(dec_clock st)u flag Map G Nz B)as Less;change(Yx0(dec_clock st))with(Yx0 st)in Less.
pose proof(YdS journal_body(dec_clock st)u _ ltac:(vm_compute;reflexivity)Map Heap B eq_refl)as[Room Hu];change(room(dec_clock st))with(room st)in Room.
exists(journal_fee 60723*Yx0 u);split.
+split;[split;[exact(YI _ _ _ _ B Map)|split;[exact Hu|eapply wi1;[exact Wi|exact G|exact Nz|lia|exact B|auto]]]|reflexivity].
+assert(Fee:journal_fee 60723=60759)by(vm_compute;reflexivity);rewrite Fee.
change(4+j+C*room u+60759*Yx0 u<=60759*Yx0 st+C*room st).
clear -Cost Less Room Rate;nia.
- intros st v r u((Map&_) &_)B Al;exact(body_alive_none(dec_clock st)u r Map B Al).
- intros st v((_&Hs&_) &_);exact Hs.
- split;[split;[exact M|split;[exact Hp|constructor]]|reflexivity].
Qed.
Theorem live_work {F}(s:state 64 F):YkjV s ->mapped s ->has_heap s ->Yx0 s<=524288 ->quick_undo s.
Proof.
intros P M Hp Bound r t k E Nt W _ A C Rate.
assert(B:Ycl C s(Yh guestFn_state_restore) (1+((4+journal_fee 60723*Yx0 s)+2))).
{ change(Yh guestFn_state_restore)with(Seq YAu(panLang.Return(panLang.Const(n2w 0))):prog 64).
apply YiA;[exact(loop_alive C s Rate P M Hp)|].
intros u R Hu;pose proof(YI _ _ _ _ R M)as Mu;apply YoA;[reflexivity|exact Mu|exact Hu|].
intros r0 t0 k0 E0 N0 W0;exact(@YdY F _ restore_lookup_env(panLang.Return(panLang.Const(n2w 0):exp 64):prog 64)2 eq_refl u r0 t0 k0 Mu E0 N0 W0). }
pose proof(B r t k E Nt W A)as[X Y];split;[|exact Y].
pose proof(N.mul_le_mono_l _ _(journal_fee 60723)Bound)as L.
change quick_price with(7+journal_fee 60723*524288);lia.
Qed.
Theorem payment_undo_work {F}(en:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:let builder:=BuilderKeyBuffer buf in mapped en ->Yav en ->YbW bs tx log bo arr floor ->Ysf en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->quick_undo en.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&prior&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv).
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
refine(live_work en _ M _(remaining_capacity en rn N Cap)).
- intros w Wi;exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,prior.
exact(Yes5 en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi).
- destruct Rt as(hp&old&fresh&warm&Ptr&_&Lim&_).
exists 0,hp;exact(conj Ptr(conj(N.le_0_l _)Lim)).
Qed.
  Definition quick_inside(region:prog 64):Prop:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)region s ->quick_reached region s).
Theorem quick_inside_late d region:covered_starts(fun _ _ s0 k=>Yfi d s0 k ->forall s,reached QG.entry_call(set_clock k s0)region s ->quick_reached region s) ->quick_inside region.
Proof.
intro A;refine(YRr d _ _ A _).
intros input ctxt s0 k C B s Hs x r t w At M Run N W.
pose proof(Y1h _ _ _ _ C(reached_trans _ _ _ _ _ _ Hs At))as Cs.
refine(B(raised d s)(Yvq d _ _ _ _ Hs)(raised d x)r(raised d t)w(Yvq d _ _ _ _ At)M(YBl d _ _ _ _ Run N)N _).
rewrite(Y1Y _ d(Yh guestFn_state_restore)x Cs);exact W.
Qed.
Print quick_price.
End QeeQ.
Module QeeR.
Import QCY.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Open Scope N_scope.
Import QaN5 Qa3.
Import QaH QeG Qa2 QQ QG QT QN QJ Qah Qgr QEl Q6O QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque YcAb baselineSubmission YYf.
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
Import QG QN Qap QaH QJ Qa3 QaP Qcs Qf9.
Open Scope N_scope.
Open Scope N_scope.
Import Qa3 QaP Qcs Qap Qbp QaX QJ Qcn QpE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qac QaN6 QaY Qjj Qbv QaQ.
Import QZ QbM Qap QpE QcU Qfu Qac2 Qat Qa2y Qab Qac4 Qa9 QEl Qd2b Qad Qay Qao Qfl.
Open Scope N_scope.
Import Q6L.
  Import Parameters.
Import Qad.
Definition cap_limit(size:N):=if size=? 20 then 4194301 else 2735413.
Lemma limited_count {F}(s:state 64 F)hp r:YaT s hp r ->Yaw r=20 \/Yaw r=52 ->w2n(load_table(memory s)(Yo r)24)<=cap_limit(Yaw r).
Proof.
intros((Base&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_) &_)Size.
destruct Layout as((A1&A2&A3) &K0&K1&Pc&Wid&_&_&_&_& (_&Cell) &_).
assert(E:load_table(memory s)(Yo r)24=pos)by(unfold load_table,Yl in*;rewrite Cell;reflexivity).
rewrite E;change(w2n Yy)with 2952790016 in A3;change sourceBase with 2701131776 in Base.
lazymatch type of K1 with context[?a* ?stride] =>pose proof(N.mul_le_mono_l _ _ a Wid)as Mult end.
clear -Base K0 K1 A2 A3 Pc Mult Size.
destruct Size as[S|S];rewrite S in Mult|-*;[change(cap_limit 20)with 4194301|change(cap_limit 52)with 2735413];try lia.
Show.
Qed.
Definition cut_rows_price size:=match Y2E size(cap_limit size)with Some n=>n|None=>0 end.
Definition thin_cut:N:=54128352459.
Lemma thin_cut_checked:(Y2E 20(cap_limit 20)=Some(cut_rows_price 20) /\cut_rows_price 20<=thin_cut) /\ Y2E 52(cap_limit 52)=Some(cut_rows_price 52) /\cut_rows_price 52<=thin_cut.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma thin_cut_work {F}(s:state 64 F)hp r saved:mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "n")saved ->YaT s hp r ->Yaw r=20 \/Yaw r=52 ->QbT.Ybq s(Yh guestFn_htab_truncate)thin_cut.
Proof.
intros M T N Row Size.
assert(Fit:Yaw r+32<dimword 64)by(destruct Size as[-> | ->];vm_compute;reflexivity).
set(d:=w2n(load_table(memory s)(Yo r)24)-w2n saved).
assert(L:d<=cap_limit(Yaw r))by(pose proof(limited_count s hp r Row Size);unfold d;lia).
destruct thin_cut_checked as((Q1&B1) &Q2&B2).
assert(Q:exists bound,Y2E(Yaw r)d=Some bound/\bound<=thin_cut).
{ destruct Size as[S|S];rewrite S in L|-*.
- destruct(Y2E 20 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(YkeG _ _ _ _ _ L X Q1);lia]|].
exfalso;unfold Y2E in X,Q1;destruct(YaZu _ _);discriminate.
- destruct(Y2E 52 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(YkeG _ _ _ _ _ L X Q2);lia]|].
exfalso;unfold Y2E in X,Q2;destruct(YaZu _ _);discriminate. }
destruct Q as(bound&Q&Le);intros x t k E Ok W.
pose proof(Yd6C s hp r saved bound M T N Row Fit Q x t k E Ok W);lia.
Qed.
Theorem thin_rows_cut {F}(start:state 64 F):mapped start ->Yd6H start ->YbZ QG.entry_call start(Yh guestFn_htab_truncate)thin_cut.
Proof.
intros Map Rows en x t k At _ E Ok W.
destruct(YcQ9 start en(proj1 Map)At)as(caller&child&ti&ni&Prefix&Here&Ch&_&_&Mem&T&N).
pose proof(path_mapped _ _ _ _ Map At)as Men.
destruct(Yjgq _ _ _ _ At)as(Da&Be);destruct(Yjgq _ _ _ _ Here)as(Da1&Be1).
assert(R:exists hp r,Yo r=load_table(memory caller)child ti/\YaT caller hp r/\(Yaw r=20 \/Yaw r=52)).
{ destruct Prefix as[(-> & -> &Site)|(-> & -> &s&Site&A)].
- destruct(Rows caller child Site Ch)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
exists hp,account;auto.
- assert(C:Ya s(strlit "child")child)by(unfold Ya in*;rewrite(Yil _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Site C)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
pose proof(path_mapped _ _ _ _ Map Site)as M.
destruct(Yaz YA(YQd 168 264)s)as(j&J).
destruct(Yd6G s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc&AM&Write&AC).
pose proof(Yd5y s caller hp account storage SR Away(proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))Write)as SM.
assert(Slot:load_table(memory caller)child 176=load_table(memory s)child 176)by(unfold load_table;f_equal;exact(Write _ Outside)).
exists hp,storage;rewrite Slot;auto. }
destruct R as(hp&r&Addr&Row&Size).
refine(thin_cut_work en hp r(load_table(memory caller)child ni)Men _ N _ Size x t k E Ok W).
- rewrite Addr;exact T.
- exact(Yh6 caller en hp r Mem(eq_trans Da(eq_sym Da1))(eq_trans Be(eq_sym Be1))Row).
Qed.
Theorem thin_cut_covered:YjL(Yh guestFn_htab_truncate)thin_cut.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 YkeC)).
intros input ctxt s0 k(D&Rows);unfold start_setup in D;refine(thin_rows_cut _ _ Rows).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
Qed.
End QeeR.
Module QeeS.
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
Import Qwb QJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QIm QtH Qsp QIN.
Import QVA Qds Qfo Qcg QEz QF2 QFL QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import QxV.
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
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QtH QKA QFL QVA.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Q3m.
Import QeaY.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QjS Qfl Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QlB.
Import QyD Qeac QebJ.
Import Parameters SourceSemantics.
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 Qbjn Qby Qup Qmv Qwr QJs Qab QT QJ QcQb QcQa QN.
Import SourceSemantics Parameters.
Import QcQc QaT QcQb QT Qcs Qap QJ QcQl QcQa QN Qby.
Import Parameters.
Import HostMemory.
Import Qdl QbF Qbe.
Import QaM Qdc QaX QhI QbY QfS.
Import Qhl ProtectedGlobal.
Import QaT Qa9 Qat QbaY QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN Qa2 Qby QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Import Qcp2 QbAp QRk Q3y QF4 Qe0.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp Qug.
Import QdKz Qfl Qsu QCY Qcp6 QeW QsG Q8e SiteTracker.
Import QdL6 QdL0 QdL7 QN QT QaT Qab QiP QhA QaX QbX Qbe Qhl Qat Qa9 Qby Qwb.
Import ProtectedGlobal.
Import FrameIterationWork Qay QbM.
Import QtL QSF Qjc Qap Qny QJ QaQ QGt QiA.
Import QdKz Qny Qsp QdL6 QdL0 QdL7 QpU QiA QlQ Qds Qhc QmY Qkw QjS Qfl Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QlB.
Import QebJ QyD QeeO Qeac.
Import QFL Qeaa Qeab.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition log_mark(p:prog 64):option N:=match p with Seq(While _(Seq(panLang.Call _ f _)_))_=>if Ydc f(strlit "log_append")then Some Qede.counted_steps else None|_=>None end.
Definition cut_merge_given:=List.app more_extras[List.last restore_given(strlit "state_restore",0);(strlit "htab_truncate",QeeR.thin_cut)].
Definition cut_union_row:YbJ:=(strlit "htab_union_into",([top;top],QeeE.YlvW)).
  Definition cut_undo_row:YbJ:=(strlit "state_restore",([top],QeeQ.quick_price)).
  Definition cut_merge_plan:=(strlit "stack_push",[top])::(strlit "set_retdata",[top;top])::(strlit "incorporate_child_on_success",[top])::(strlit "frame_epilogue",[])::YE2.
Definition cut_merge_exit T X P:=Ylvi lean_rate T X P log_mark 200 cut_merge_plan(QedY.copy_row::QedY.zero_row::cut_undo_row::cut_union_row::low_base T X P).
Eval vm_compute in(Qede.counted_steps,QeeE.YlvW,List.map(fun a=>(fst a,snd(snd a))) (List.firstn 9(cut_merge_exit(op_rows cut_merge_given)op_loops(few_paid(op_rows more_extras)op_loops)))).
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk mwalk fold_live Ylvi op_rows op_loops Yel YfW grow.
Section Alive.
Context {F:Type} (start:state 64 F).
Let root:=YR.
Hypothesis Cst:panSem.code start=Yi.
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:QdzB.YoS Q9E.rate root start(Qff.Ybh Q9E.rows).
Hypothesis Logs:forall en,reached root start(Seq YoK Yu2)en ->has_heap en ->Ycl lean_rate en YoK Qede.counted_steps.
Hypothesis Union:Ybs lean_rate root start cut_union_row.
Hypothesis Restore:Ybs lean_rate root start cut_undo_row.
End Alive.
End QeeS.
Module QeeT.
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
Import SourceSemantics Parameters.
Import asm.
Import QfL Qbh3 QbXh Qbh4 Qup Qas QT Qdv Qcs QBm Qap QQ QJ Qab Q5F QcX2 Q2W QcR2 QcR6 QjJ QN Qa2 Qcp.
Import Parameters.
Import SourceSemantics.
Import QdM4 Qd12 QeeQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma live_entry_credit {F}(x y:state 64 F):mapped x ->YjY8 x ->Yj y=Yj x ->quick_undo y.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Geo&Live)Eq.
refine(payment_undo_work y bs pl rows n bo arr tx log buf address msg fence first floor _(Ycc x y Eq Links)Geo(Y8G x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Eq Live)).
change(mapped(Yj y));now rewrite Eq.
Qed.
Lemma parked_entry_credit(x y:T)frames bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->Yav x ->YbW bs tx log bo arr floor ->YNh x frames bs pl rows n bo arr tx log buf msg fence first ->Yj y=Yj x ->quick_undo y.
Proof.
intros M Links Geo((address&Live) &_)Eq;refine(live_entry_credit x y M _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End QeeT.
Module QeeU.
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
Import SourceSemantics Parameters.
Import asm.
Import Qbh3 QbXh Qbh4 Qup Qas QT Qdv Qcs Qap QaG QQ QJ Qab Q5F QcX2 Q2W QcR2 QcR6 Qey QjJ QN Qa2 Qcp.
Import Parameters.
Import SourceSemantics.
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
Import QbXg Qwa QA1 Qup Qas QT Qap QaG QQ Qab QjJ QN.
Import Qaq QeeT QdM6 SiteTracker.
Import QeeQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma caught_any {F}(s en z h:state 64 F)child err:mapped s ->YF s child ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->Yj h=Yj z ->YNo s h child.
Proof.
intros M A Pre Run End.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Pre;exact M).
assert(Ae:YF en child)by(change(YF(Yj en)child);rewrite Pre;exact A).
destruct(Ygkg en child z err Me Ae Run)as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals _ _)End)(eq_trans G(f_equal(@globals _ _)Pre))) (conj(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D(f_equal(@memaddrs _ _)Pre))) (conj(eq_trans(f_equal(@be _ _)End)(eq_trans B(f_equal(@be _ _)Pre)))_))).
intros a H;rewrite(f_equal(@memory _ _)End:memory h=memory z),<-(f_equal(@memory _ _)Pre:memory en=memory s).
apply W;intros i I;apply H;cbn in I|-*;tauto.
Qed.
Lemma caught_any_credit(s en z h y:T)child frames err bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YF s child ->Yav s ->YbW bs tx log bo arr floor ->Ycx s bs tx msg fence first frames ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->Yj h=Yj z ->YNh s frames bs pl rows n bo arr tx log buf msg fence first ->Yj y=Yj h ->quick_undo y.
Proof.
intros M Fr Act Links Bounds Reserve Pre Run Caught Park Eq.
destruct Reserve as(owns&Rt&Seg);destruct Park as((address&Live) &Sep).
pose proof(caught_any s en z h child err M Act Pre Run Caught)as Fee.
destruct(YiK1 s h child bs tx msg fence first owns Fr Fee Rt)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
destruct(YiK8 s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor Fr Fee Bounds Live)as(L&MoveSep).
refine(live_entry_credit h y Mh _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj(Lh Links)(conj Bounds L)).
Qed.
Theorem finish_undo_site(s u y:T)q args child frames bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YF s child ->Yav s ->YbW bs tx log bo arr floor ->Ycx s bs tx msg fence first frames ->YNh s frames bs pl rows n bo arr tx log buf msg fence first ->lreach(Yh guestFn_finish_child)s q u ->YJ q(strlit "state_restore")args ->Yj y=Yj u ->quick_undo y.
Proof.
intros M Fr Act Links Geo Seg Park Path Here Eq.
destruct(YkjX s u q args(proj1 M)Path Here)as[Direct|(en&z&exn&Pre&Run&Caught)].
- exact(parked_entry_credit s y frames bs pl rows n bo arr tx log buf msg fence first floor M Links Geo Park(eq_trans Eq Direct)).
- exact(caught_any_credit s en z u y child frames exn bs pl rows n bo arr tx log buf msg fence first floor M Fr Act Links Geo Seg Pre Run Caught Park Eq).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qav QiZ Qlc QQ QJ QN.
Open Scope N_scope.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qas Qdv QQ QJ QN QcXB QcG QT Qcp.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import panProps.
Import Qcfo QcX8.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Lia.
Import Qd11.
Import Qcl4 Qcl6 Qcl7 Qcl5 QcT Qav Qap Qdv Qaq QJ Qab QQ.
Local Abbreviation RS:=(state 64 HostMemory.HostMemory).
Local Definition restore_body_mark(p:prog 64):=match p with|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n") |_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(Yrq restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(YaD(Yiw restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcf QTR QAv Qcl6.
Local Example restore_lexical_scope:List.forallb(YaD Yiuk(Ydz YifE))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finish_restores(s:T)child frames bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YF s child ->Yav s ->YbW bs tx log bo arr floor ->Ycx s bs tx msg fence first frames ->YNh s frames bs pl rows n bo arr tx log buf msg fence first ->quick_reached(Yh guestFn_finish_child)s.
Proof.
intros M Fr Act Links Geo Seg Park x r t k Path Mx.
destruct(Ygm _ _ _ unique_restore_decl restore_parents(Yh guestFn_finish_child)s x _(proj1 M)ltac:(vm_compute;reflexivity)eq_refl Path eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&Fn&Here&Call& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:Yiuk p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct finish_lexical_scope as(_&C&B).
pose proof(YMt _ _ _ _ _ _ restore_lexical_scope C B(proj1 M)At Mark)as Lex.
exact(finish_undo_site s u(set_locals ls(dec_clock u))p args child frames bs pl rows n bo arr tx log buf msg fence first floor M Fr Act Links Geo Seg Park Lex Here eq_refl r t k).
Qed.
End QeeU.
Module QeeV.
Import QfL Qap.
Import QcZT Q9o QcSh QfI QfJ Qlj Qa3 QaP QgQ QfD SiteTracker QaQ Qas.
Import Qbp QhK QXj Qup Qbh4 Qdz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qdv Qcs QaG Qcj QQ QaH Qac Qb4 QJ Qab QcX8 Q60 QhO QcG QN Qaz Qcp QeeQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZd QbJ Qa2 QcSh QT QJ QeeU.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem history_undo_budget start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)) ->forall x a ep en z result child rec parent prev rest,Qbp.driver_prefix head x ->Yam Yap x=true ->lower+1<=clock x ->live_history L head x ->L x ->Yj a=Yj x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x ->Yim bs pl rows n bo arr tx log buf msg fence first x ->Y7e x ->YaC x child rec((parent,prev)::rest) ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->reached driver head Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(result,z) ->lower<=clock z ->quick_reached(Yh guestFn_finish_child)en.
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev rest Past On Tick Hist Lx Same Active Storage Saved Current Epi Test Entry Site Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof Active as((Bank&Keys) &Packet&_&Journal).
pose proof(path_mapped _ _ _ _ M(Yck head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yj a));now rewrite Same).
destruct(YiNs a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Geo(Ycc x a Same(proj2(proj1 Lx))) (Yf0 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same(Storage child rec _ Current))Epi)as(EpLinks&Protected&_).
pose proof(Ycc ep en Entry EpLinks)as Links.
pose proof(YpL x a en(Ynq x a Same) (YpL a ep en Protected(Ynq ep en Entry)))as High.
destruct(Y0N start x ep en Bank Test Entry High)as(kid&slot&par&prev0&kind&pm&tail&Parent).
pose proof Parent as(Chain&_&_&Fc&Low&Gap&Ahead&Fr&RoomP&Act&Cur&Link).
pose proof Current as(A&B&Spill);pose proof Chain as(C&D&Spill0).
rewrite C in A;injection A as<-;rewrite D in B;injection B as<-.
pose proof(YmQ x kid slot _ Spill0 _ Spill)as Equal;injection Equal as -> -> ->.
pose proof(proj1(Saved kid slot parent prev rest Current))as Output.
destruct(YiYU start x a ep en kid slot parent prev rest kind pm bs pl rows n bo arr tx log buf msg fence first floor Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage kid slot _ Chain)Same Epi Entry Output)as(Park&Ready).
destruct Ready as(_&ev&r&p&pr&k&m& (Ev&R&_) & (P0&P8&_) &_&_&_&_&_&_&_&Seg&_).
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;rewrite Cur in R;injection R as<-.
rewrite(proj1 Link)in P0;injection P0 as<-;rewrite(proj1(proj2 Link))in P8;injection P8 as<-.
exact(finish_restores en kid((parent,prev)::nil)bs pl rows n bo arr tx log buf msg fence first floor Me Fc Act Links Geo Seg Park).
Qed.
End Driver.
End QeeV.
Module QeeW.
Import QT QJ QeeV Qap.
Import QcZT Q5F Q9o QfI Qlj Qa3 QaP QgQ SiteTracker QaQ Qas QcE.
Import Qbp QhK Qup QcX4 Qbh4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qdv Qcs Qcj QaH Qb7 Qac QJ Qab QcX8 Q60 QhO QcG QY QN Qcp QeeQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZe QcZc QcZd QbJ Qa2.
Import QcZf Qcp0 Qcov QcJ Qb1c Qa3 QaP QfH FrameIterationWork QcZb Qai QcE Qbp Qmg Qbw QG QbL Qcdy Qcfq QWu Qzq.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition cleanup_inputs(start head:T)cut:=exists bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns,Yj2x bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ YkT head(cut+1)(Yj2w bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Import QaX.
Definition undo_driver_heads(start:T)lower:=forall head x,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->lower+1<=clock x ->Yb4 start x ->Y7e x/\ (forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->lower<=clock z ->quick_reached Qcs.finish_body en).
Definition undo_driver_dispatch_at(x:T)lower:=(forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->lower<=clock z ->quick_reached Qcs.finish_body en).
Theorem undo_driver_active_site input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in 0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->forall head x,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->cut+1<=clock x ->Y7e x -> (forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->cut+1+1<=clock x ->cleanup_inputs start head cut) ->undo_driver_dispatch_at x cut.
Proof.
intros D start Positive U0 P0 Seeds head x H Pre On Late Saved Data.
intros child rec parent prev rest Chain ep en r z Route Edge Run Time.
pose proof(YdD _ _ _ _ _ Route)as Path.
pose proof(Y34 _ _ _ _ Path)as L.
pose proof(evaluate_clock _ _ _ _ Run)as R.
assert(Spent:clock en=clock ep-1)by(inversion Edge;reflexivity).
change(clock ep<=clock x-1)in L.
assert(Tick:cut+1+1<=clock x)by lia.
destruct(Data child rec parent prev rest Chain Tick)as(bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&owns&Pack&Fuel).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(Yj39 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k head(cut+1)D U P Seeds Pack Fuel)as(Keep&Heads&_).
destruct(Keep x Pre On Tick)as(Hist&Live).
destruct(Heads x Hist On Tick)as(Active&Storage).
pose proof Pack as((Site&Origin&M) & (_&Nib&Sponge&Low&Floor&PL&Bound&Geo&Room) &_&Cover&_).
assert(HeapWords:forall enS,reached driver head Qcs.finish_body enS ->YbC enS log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut(history_setter_heap bs arr tx msg fence first)).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcs.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(HighWords:forall enS,reached driver head Qcs.finish_body enS ->YbC enS log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut Yq0).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YYW input ctxt s0 k cut Qcs.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(Setter:forall enS,reached driver head Qcs.finish_body enS ->YbC enS log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)).
{ intros enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Yg0 start Qcs.finish_body enS).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
exact(proj2(YHW input ctxt s0 k cut Qcs.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names ltac:(split;reflexivity)LocalOrigin(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Yck head x Pre)as Loop.
destruct(Yfo x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(Yifj _ _(proj1(path_mapped _ _ _ _ M Iter))Route)as(a&f&_&Same&Epi&Test&End).
assert(Eq:Yj en=Yj f)by(transitivity(Yj(set_var(strlit "err2")(ValWord(n2w 0))ep));[inversion Edge;reflexivity|exact End]).
exact(history_undo_budget bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head cut M(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Bound Geo Setter x a f en z r child rec parent prev rest Pre On Late Hist Live Same Active Storage Saved Chain Epi Test Eq(reached_trans _ _ _ _ _ _ Iter(reached_child _ _ _ _ _ _ Path Edge))Run Time).
Qed.
Theorem undo_driver_from_active input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in 0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) -> (forall head x,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->cut+1<=clock x ->Yb4 start x ->Y7e x/\(forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->cut+1+1<=clock x ->cleanup_inputs start head cut)) ->undo_driver_heads start cut.
Proof.
intros D start Positive U0 P0 Seeds Inputs head x H Pre On Late Bank.
destruct(Inputs head x H Pre On Late Bank)as(Saved&Data).
split;[exact Saved|].
exact(undo_driver_active_site input ctxt s0 k cut D Positive U0 P0 Seeds head x H Pre On Late Saved Data).
Qed.
Import Qap.
Import QcZT Q5F Q9o QfI Qlj Qa3 QaP QgQ SiteTracker QaQ Qas QcE.
Import Qbp QhK Qup QcX4 Qbh4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qdv Qcs Qcj QaH Qb7 Qac QJ Qab QcX8 Q60 QhO QcG QY QN Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZe QcZc QcZd QbJ Qa2.
Import QcZf Qcp0 Qcov QcJ Qb1c Qa3 QaP QfH FrameIterationWork QcZb Qai QcE Qbp Qmg Qbw QG QbL Qcdy Qcfq QWu Qzq.
Import Qcp1 Qjo QjG Qia QtX QsG.
Import Qcp8 Qbc7.
Import Qcp9.
Theorem undo_driver_from_saved input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj4C start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Later Layout Roll Saved.
apply(undo_driver_from_active input ctxt s0 k cut D ltac:(unfold cut;lia)U P Seeds).
intros head x At Pre On Time Bank.
split;[apply Yj4B;exact(Saved head x At Pre On Time Bank)|].
exact(Yj4A input ctxt s0 k cut D U P Seeds Heads Later Roll head x At Pre On).
Qed.
End QeeW.
Module QeeX.
Import QT QJ QeeV QeeW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import QcpM.
Open Scope N_scope.
Theorem undo_driver_from_dispatch input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj5P start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Disp.
apply(undo_driver_from_saved input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(Yj4a input ctxt s0 k cut D U P Seeds).
intros head x y At Pre On Run Ony Time Old.
destruct(Yj4b input ctxt s0 k cut D U P Seeds Heads Meter Roll head x y At Pre On Run Ony Time)as(Open&Bank).
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D):mapped start) (reached_trans _ _ _ _ _ _ At(Yck head x Pre)))as Mx.
destruct(Yaz YA YR(dec_clock x))as(j&W).
destruct(Ym9(dec_clock x)y j(proj1 Mx)Run W)as[Step|(pc&u&b&n&Pc&Byte&Call&_&End&_)].
- exact(Yj5O input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll At Pre On Run Ony Time Bank Step Old).
- exact(Disp head x y At Pre On Run Ony Time Old Open Bank pc u b Pc Byte Call End).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import QQ FrameIterationWork QaF Qab Qay Qao Qaa Qa7 QJ QG QaH Qbp QcpE Qah QY Qcj Qac Qa3 Qbu.
Import QmM QCy Qad QeY Qaw QaQ QcpO QbcC QbcH QbJ Qgp QcpL Qcm QlP QcpP Qb7 QaI Qsu QtX Q1E QhK QfI Qas Qap QbL.
Import QcPj QWw Q54 BBCopy Qqi.
Import QaG QcpQ.
Open Scope N_scope.
Theorem undo_driver_after_reads input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj5d start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_from_dispatch input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(Yj5Z input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank pc u b site Pc Fetch Call End Mark Ext.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(reached_trans _ _ _ _ _ _ H(Qcj.Yck head x Pre))as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Yfo x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(Yaz YA YR(dec_clock x))as(j&W).
destruct(classic(YbS(dec_clock x)y j))as[Step|Go].
{ exact(Yj5O input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(Yk6 _ _(dec_clock x)y j pc(proj1 Mx)Iter Run W Go Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yas _ _ _ _(Qcj.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(Yj49 input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Live.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaC x ev rec tail)by exact(conj Ev(conj Cur Ch)).
destruct(classic(Yj5a b))as[Plain|Other].
- destruct(Yj5b input ctxt s0 k site u ev rec b D Mx Site Plain Fetch Fr Gap Ex Call)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
- destruct(N.eq_dec(w2n b)64)as[Hash|Other64].
2:{ pose proof(Y0o input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
destruct(Past x Pre On ltac:(lia))as(base&n& (G0&ev0&rec0&E&_&Al&_) &Cap).
assert(Pay:Y0u x).
{ split;[exists n;split;[exact G0|unfold YazO;lia]|].
intros child A;unfold YF in A,E;rewrite E in A;injection A as<-;exact Al. }
destruct(YEO _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiGX x site Pay eq_refl Ready)as(Copy&Store&_).
assert(Ts:cut<=clock site)by(change(cut<=clock x-1);lia).
exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64(Yvk start site cut M(Yaa _ _ _ D)U P Site Ts)Copy Store). }
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as((hp&old&fresh&warm&_&_&Max&B&T&F&Msg&EndHeap&Ptr&_) &_).
change(w2n Yy)with scratchStart in Max.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hash in Fetch.
destruct(Yj5c input ctxt s0 k site u ev rec bs D Mx Site Fetch Fr Gap Ex Ptr ltac:(lia)Call)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import QQ FrameIterationWork QaF Qab Qay Qao Qa7 QJ QG QaH Qbp QcpE Qah QY Qcj Qac Qa3 Qbu.
Import QmM QCy Qad QeY Qaw QaQ QcpO QbcC QbcH QbJ Qgp QcpL Qcm QlP QcpP Qb7 QaI Qsu QtX Q1E QhK QfI Qas Qap QbL.
Import QcpQ QfY Qbe4 QfW Qaa QaG QcPj QWw Q54 BBCopy Qqi QbD.
Import QcpR.
Open Scope N_scope.
Theorem undo_driver_after_memory input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj5i start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_reads input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store.
destruct(Yj5h site b Ext Other Other64 Copy Store)as[W|Test].
{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_&_&Buf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaC x ev rec tail)by exact(conj Ev(conj Cur Ch)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
destruct(Yj5f input ctxt s0 k site u ev rec b D Mx Site Test Fetch Fr Gap Ex Buf Arena Call)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import QQ FrameIterationWork QaF Qab Qay Qao Qa7 QJ QG QaH Qbp QcpE Qah QY Qcj Qac Qa3 Qbu.
Import QmM QCy Qad QeY Qaw QaQ QcpO QbcC QbcH QbJ Qgp QcpL Qcm QlP QcpP Qb7 QaI Qsu QtX Q1E QhK QfI Qas Qap QbL.
Import QcpQ QfY Qbe4 QfW Qaa QaG QcPj QWw Q54 BBCopy Qqi QbD.
Import QcpR QbTD Qbgu QdM Qco Qee QcpS.
Open Scope N_scope.
Theorem undo_driver_after_log input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->saved_log_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_memory input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W.
destruct(classic(160<=w2n b<=164))as[Hit|OtherLog].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& ((_&Full) &_) &_).
destruct(Full ev rec tail C)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l N eq_refl eq_refl X0)as X.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch.
assert(Buf:Yad site ev)by exact Bf.
destruct(Ywc site ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybx site ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdU site ev)as Al.
destruct(YgDJ start site u root stack ev rec tail l(w2n b)_ _ M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(Bank&_).
apply(YBs x y site u ev rec tail root stack C N eq_refl End Bank).
intros i Choice;refine(YgkE start site u root stack ev rec tail l(w2n b)_ _ _ M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(Yz5 ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import FrameIterationWork Qa7 QaH Qbp QcpE QY Qcj Qa3.
Import QmM QCy Qaw QaQ QcpO QbcC QbcH QbJ QcpL Qcm QlP QcpP Qb7 QaI Qsu QtX Q1E QhK QfI Qas QbL.
Import QcpQ QfY Qbe4 QfW QaG QcPj QWw Q54 BBCopy Qqi.
Import QcpR QbTD Qbgu Qco Qee QcpS.
Import QT Qaa QsI Qay Qab SiteTracker Qao Qkh.
Import Qgp QeY QdM QD2 QaF Qap QbD Qah Qzs Qfp QQ Qbu Qac QJ Qey Qmi QG Qad QcpT.
Open Scope N_scope.
Theorem undo_driver_after_transient input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj5n start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_log input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog.
destruct(N.eq_dec(w2n b)93)as[Hit|Other93].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as(Rt&_&Before&After&_&_&_&J&Cap).
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(Yj5m input ctxt s0 k site u ev rec bs pl rows n bo arr tx log _ msg fence first D Site Fetch Call Ex Fe Gap Rt Before After J Cap)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack C N eq_refl End Words Slots).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import QQ FrameIterationWork QaF Qab Qay Qao Qa7 QJ QG QaH Qbp QcpE Qah QY Qcj Qac Qa3 Qbu.
Import QmM QCy Qad QeY Qaw QaQ QcpO QbcC QbcH QbJ Qgp QcpL QlP QcpP Qb7 QaI Qsu Q1E QhK QfI Qas Qap QbL.
Import QcpQ QfY Qbe4 QfW Qaa QaG QcPj QWw Q54 BBCopy Qqi QbD.
Import QcpR QbTD Qbgu QdM Qco Qee QcpT QcpU QcpV QYd QrE Qdl QtX Qcm QcpW.
Open Scope N_scope.
Theorem undo_driver_after_self input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->saved_self_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_transient input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(Qcj.Yck head x Pre)))as Mx.
destruct(Yaz YA YR(dec_clock x))as(j&Work).
destruct(Yj5r(dec_clock x)y u pc j(proj1 Mx)Run Work Pc Call)as[Step|Ty].
{ exact(Yj5O input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
destruct(N.eq_dec(w2n b)71)as[Hit|Other71].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 ltac:(lia)). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yas _ _ _ _(Qcj.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Yj5q input ctxt s0 k(cut+1)head D U1 P1 Seeds Heads H ltac:(lia)Open(Y0o input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)x Pre On ltac:(lia)ev rec tail C)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&Ix&Target).
pose proof(Yfg x site _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yfh bs tx msg fence first x site ev eq_refl Target)as T.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YiBY input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Fetch Call ltac:(lia)Ex Bf Fe Gap Index T)as(Words&_).
apply(YBs x y site u ev rec tail root stack C N eq_refl End Words).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
exact(Yj5p input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Fetch Call ltac:(lia)Ex Fe Gap Index T addr Clear(proj2(Yz5 ev rec i Fe Gap Choice)) (YJ7 site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QJ QG QaF Qai Qbu Qbe4 QM7 Qfp QQ Qah Qac QY QaH Qbp QaP Qa3 FrameIterationWork Qcp9 Qsu Qab QmM QcpP BBCopy QaG QcpR QcpE QcJ Qjo QjG Qia QcpW QbJ Qk4 QdM Qzs Qey QbZ Qmi QbD QhV QcSI Qaa QbcC QeY.
Import QcpX.
Open Scope N_scope.
Theorem undo_driver_after_accounts input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj5u start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_self input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu.
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|NotAcc].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Ygt start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya0 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(YeY(Yj x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yj site)ev);rewrite Eq;exact Bf).
pose proof(Ygw site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct(YiMU input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YBs x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(Yz5 ev rec i Fe Gap Choice)as(Unt&Hand).
exact(Yj5t input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak addr D Acc Site U P ltac:(lia)Floor Order Nest(YcS site ev rec Ex) (conj X(conj C(fun _ _=>eq_refl)))Handles(proj2 L)Clear Hand Unt(proj1 Clear) (YJ7 site ev rec addr _ Clear(conj Ex eq_refl))Fetch Call).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QJ QG QaF Qai Qbu Qbe4 QM7 Qfp QQ Qah Qac QY QaH Qbp QaP Qa3 FrameIterationWork Qcp9 Qsu Qab QmM QcpP BBCopy QaG QcpR QcpE QcJ Qjo QjG Qia QcpW QbJ Qk4 QdM Qzs Qey QbZ Qmi QbD QhV QcSI Qaa QbcC QeY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy Qgp QeY QdM QaF Qaa QaG QbD Qah Qfp QQ Qbu Qac Qai QJ Qab Qey QG.
Import QcpX QcSL QcpZ.
Open Scope N_scope.
Theorem undo_driver_after_extcopy input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj60 start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_accounts input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc.
destruct(N.eq_dec(w2n b)60)as[Hit|Other60].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Ygt start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya0 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(YeY(Yj x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yj site)ev);rewrite Eq;exact Bf).
pose proof(Ygw site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YiMW input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YBs x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(Yz5 ev rec i Fe Gap Choice)as(Unt&Hand).
assert(Ne:forall j,j<=40 ->addr<>(ev+n2w j)%w).
{ intros j J EqA;apply(f_equal w2n)in EqA;pose proof(proj1(proj2 Fe))as Hi;change(w2n ev+280<=2965299200)in Hi.
destruct Clear as(_&Top&_).
rewrite Yq in EqA by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Yj5z input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia)addr(conj Clear(conj Unt(conj(proj1 Clear)(conj(Ne 32 ltac:(lia))(Ne 40 ltac:(lia))))))Hand(YJ7 site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaF Qmi QJ QT Qab SiteTracker QG Qap Qai QbD BBCopy QmM QQ Qah Qzs Qac Qbe4 Qaa QbcC QeY QY Qee Qzk QbhU QaH Qbp QaP Qa3 FrameIterationWork Qcp9 Qsu QcpP QaG QcpR QcpE QcJ Qjo QjG Qia QcpZ Qbu QbJ Qk4 QdM QfJ QcLN.
Import Qcpa.
Open Scope N_scope.
Theorem undo_driver_after_sload input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj62 start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_extcopy input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60.
destruct(N.eq_dec(w2n b)84)as[Hit|Other84].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Ygt start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(Storage x Hist On ltac:(lia)ev rec tail Chain)as Stored.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x site _ Eq Stored)as StorageSite.
destruct(Yi3R input ctxt s0 k site ev rec bs pl rows n bo arr tx log _ msg fence first aa ak D Site(proj2 L) (proj1 StorageSite))as(Head&_).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_load_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first aa ak D Site Fetch Call Ex Fe Gap(proj2 L)U P ltac:(lia)Head Bf Copy Arena)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qmi SiteTracker QG Qai QbD BBCopy Qah Qzs Qac Qbe4 QbcC QY Qee Qzk QbhU QaH Qbp QaP Qcp9 Qsu QcpP QcpR QcpE QcJ Qjo QjG Qia QcpZ Qk4 QdM QfJ QcLN.
Import Qcpa Q1F QdL QcpL QcpO QM7 QbZ Qbc7 Qgp QmM QeY QbJ QaG QaQ Qbu Qb4 Q8y Qcm QJ Qa3 QbSK QlP Qbe QT Qaa Qap QQ Qao Qay Qa7 Qum QbM QaF Qab.
Import FrameIterationWork.
Import Qcpb.
Open Scope N_scope.
Theorem undo_driver_after_short input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj65 start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_sload input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yaz YA YR(dec_clock x))as(j&Work).
destruct(classic(YbS(dec_clock x)y j))as[Step|Go].
{ exact(Yj5O input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(Yj64(dec_clock x)y u j pc(proj1 Ms)Run Work Go Pc Call)as Out.
destruct(classic(Ye6 site b))as[Price|No].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No(YBk(dec_clock x)y j pc b Pc Fetch No W)). }
destruct Price as[Paid|Short].
{ destruct(Yw5 _ W)as(J&Ji&_).
exfalso;exact(Yi1X b Ext J Ji(fun E=>Other(or_intror(or_introl E)))Paid). }
destruct Bank as(ev&rec&tail&root&stack&Live0&Nest&Spill&_).
pose proof(proj1 Live0)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(B:YdX site u ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfet site u ev rec b E Fetch Ms Fr Gap Live0 Call).
- change(YF site ev)in Ev;unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
exact(Yg2l site u ev rec b Ms Fr Gap Live0 Test Fetch Call). }
apply(YBs x y site u ev rec tail root stack Chain Nest eq_refl End B).
intros i I;destruct(Yz5 ev rec i Fr Gap I)as(A&C).
exact(proj2(Yfev site u ev rec b Short Fetch Ms Fr Gap(proj1 Live0)Call)_ A C).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qmi SiteTracker QG Qai QbD BBCopy Qah Qzs Qac Qbe4 QbcC QY Qee Qzk QbhU QaH Qbp QaP Qcp9 Qsu QcpP QcpR QcpE QcJ Qjo QjG Qia QcpZ Qk4 QdM QfJ QcLN.
Import Qcpa Q1F QdL QcpL QcpO QM7 QbZ Qbc7 Qgp QmM QeY QbJ QaG QaQ Qbu Qb4 Q8y Qcm QJ Qa3 QbSK QlP Qbe QT Qaa Qap QQ Qao Qay Qa7 Qum QbM QaF Qab.
Import FrameIterationWork.
Import Qcpb Qcpc Qr6 QoX QcpT Qgv Qcpd Qcpe.
Open Scope N_scope.
Theorem undo_driver_after_store input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->dispatch_ready 85(Yxx cut)start cut ->Yj6F start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Rest.
apply(undo_driver_after_short input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After.
destruct(N.eq_dec(w2n b)85)as[Hit|Other85].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85). }
destruct(Yw5 _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Writes head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Ygt start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yj6C input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first tail l aa ak D Site Fetch Call X Fe Gap(proj2 L)U P ltac:(lia) (Cells ev rec Ex Fe Gap)Bf)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Theorem undo_driver_from_launches input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->dispatch_ready 85(Yxx cut)start cut ->dispatch_ready 255 Yt9 start cut ->Yj6H start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Rest.
apply(undo_driver_after_store input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85.
destruct(N.eq_dec(w2n b)255)as[Hit|Other255].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _).
clear -W OtherLog Other93 Other71 NotAcc Other60 Other84 Other85 Other255.
unfold Yj5g in W;cbn[List.In]in W|-*;intuition lia. }
destruct(Yw5 _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Destroy head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yj6E input ctxt s0 k site u ev rec cut D U P Site Fetch Call ltac:(lia) (Cells ev rec Ex Fe Gap)Bf Fe Gap)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import SiteTracker QbD BBCopy Qzs Qbe4 QbcC Qee Qzk QbhU Qsu QcpP QcpR QcpZ Qk4 QdM QfJ QcLN.
Import Qcpa Q1F QdL QcpO QM7 QbZ Qbc7 Qgp QmM QeY QbJ QaG Qbu Qb4 Q8y Qcm QbSK QlP Qbe QT Qaa Qap Qa7 Qum QbM Qcpb Qcpc Qr6 QoX QcpT Qcpe Qo7 QcpD Qa2 QaQ Qim Qmi Qgv QaR.
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import QQ FrameIterationWork QaF Qab Qay Qao Qaa Qa7 QJ QG QaH Qbp QcpE Qah QY Qcj Qac Qa3 Qbu.
Import QmM QCy Qap Qad QeY Qaw QaQ QcpO QbcC QbcH QbJ Qgp QcpL Qcm QlP Qcpf.
Open Scope N_scope.
Theorem undo_driver_from_publications input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->dispatch_ready 85(Yxx cut)start cut ->dispatch_ready 255 Yt9 start cut ->Y1F start cut ->Yj6K start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Ready Rest.
apply(undo_driver_from_launches input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes Destroy).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&_).
destruct(Ready head bs pl rows n bo arr tx log buf msg fence first(fun z=>exists owns,Y7 z bs tx msg fence first owns/\Yjv head msg owns)H(fun _ A=>A))as(_&_&_&Route&_).
pose proof(proj2(Route x y j Pre On Run Ony ltac:(lia)Bank Work pc u b Pc Site Fetch Call Go Out No W Kind Arena ev rec tail root stack Chain Ex Nest Bf))as Result.
exact(Yj6J start cut x y site u ev rec tail root stack Chain Nest eq_refl End Result(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result)).
Qed.
End QeeX.
Module QeeY.
Import QT QJ QeeV.
Import Qcpi QcTS.
Import Qo7 QdL Qod QCY.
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
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qhx Qgr Qb6 QZg Qai QeW QJ QcJ QbL Qgs QG QmN Qga Qee Qqg Qeb Qd0I Qd0K Qd0M QpJ Qod Qpx QeeW QeeX.
Open Scope N_scope.
Lemma undo_driver_at_later_cut input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yob start(lower+1) ->YXO start lower ->Yqx start(lower+1) ->YA0 start(lower+1) ->YAe start(lower+1) ->YiCK start(lower+1) ->lower+1<=clock start ->undo_driver_heads start(lower+1).
Proof.
intros D start U P Hist(Warm&Roll&_)Light Paid Cr Memory.
intro In.
destruct(Ycd _ _ _ U P)as(Up&Pp).
destruct(proj2 Hist(lower+1)ltac:(lia)Up Pp)as(((_&_&Meter) &Sites) &_&NextRoll&_).
destruct(Sites In)as((Seeds&_) &_&_&Heads&_).
pose proof Light as(_&_&Destroy&_&_&Writes&Core).
pose proof(YiH9 input ctxt s0 k(lower+1)D U P Warm Core Paid Cr)as Launch.
pose proof(YiPZ input ctxt s0 k(lower+1)D U P Warm Light Paid Cr Memory)as Dispatch.
exact(undo_driver_from_publications input ctxt s0 k lower D U P Seeds Heads Meter Roll NextRoll Writes Destroy(YiVf input ctxt s0 k(lower+1)D U P Warm Paid Cr Launch Dispatch) (YjSp input ctxt s0 k(lower+1)D U P Seeds Heads Meter)).
Qed.
Lemma meter_history_undo_driver input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in meter_steps start ->YoL start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower+1<=clock start ->undo_driver_heads start(lower+1).
Proof.
intros D start Steps(T&Full).
pose proof(fun cut U P=>conj(proj1(proj1(Full cut U P)))(proj2(Full cut U P)))as Joint.
intros U P.
destruct(Steps lower U P)as((Core&Se&_) &Sender&Create&Self&Transient&Storage&_&Logs&Destruct&Writes).
pose proof(Y5F start(lower+1)(conj T Full))as HistL.
specialize(Core HistL);specialize(Sender HistL);specialize(Create HistL);specialize(Self HistL);specialize(Transient HistL);specialize(Storage HistL);specialize(Logs HistL);specialize(Destruct HistL);specialize(Writes HistL).
pose proof(conj Logs(conj Destruct Writes))as Other.
pose proof(proj1(proj1(Joint lower U P)))as StepsAt.
destruct(Ycd _ _ _ U P)as(Up&Pp).
assert(Paid:YA0 start(lower+1)).
{ exact(YjSr input ctxt s0 k lower D U P(proj1(proj2(Full lower U P)))Core Sender). }
exact(undo_driver_at_later_cut input ctxt s0 k lower D U P HistL(proj2(Full lower U P)) (conj Self(conj Logs(conj Destruct(conj Transient(conj Storage(conj Writes Core))))))Paid Create(proj1(proj2(proj1(Joint lower U P))))).
Qed.
Import QCY.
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
Import QG QAk Qgr Qai QeW QJ QcJ Qga Qhx Qpx QGN Qd1Q.
Import QsG Qd14 Qd11 QaP FrameIterationWork Qa3 QaH Qbp.
Import QdL Qgs Qcl Qej QcR Qsp Qaw QbL Qcy Qb6.
Theorem covered_undo_driver_heads:covered_starts(fun _ _ s0 k=>1<=k ->undo_driver_heads(set_clock k s0)1).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YkKa input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Sites&Steps&Later&Arrays&Merge).
assert(Metered:Qpx.meter_steps(set_clock k s0)).
{ intros lower U P;destruct(Steps lower U P)as(Core&Sender&Create&Self&Transient&Storage&Paid&Other).
refine((conj Core(conj Sender(conj Create(conj Self(conj Transient(conj Storage(conj _ Other)))))))).
intros Seeds Prior Meter Tr Au;destruct(Ycd _ _ _ U P)as(U1&P1).
apply(YjIy input ctxt s0 k(lower+1+1)D U1 P1).
refine(YjTM input ctxt s0 k D _ lower U P Seeds Prior Meter Tr Au).
intros cut Uc Pc;destruct(Steps cut Uc Pc)as(_&_&_&_&_&_&Pay&_).
exact Pay.
}
pose proof(YjTJ input ctxt s0 k D Metered)as History.
destruct(Ycn input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Sites0&_).
pose proof(Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock k s0)M Bs(Yfb _(proj1 M)Sites0))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
exact(meter_history_undo_driver input ctxt s0 k 0 D Metered History U1 P1).
Qed.
End QeeY.
Module QeeZ.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qaa Qap QaG Qa2 Qbjn QY Qby Qup Qmv Qwr Qad QJs Qab QZ QT QQ Qac QJ QcQb QcQa QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QcQa QN QG QaT.
Import words alignment.
Import QcQb Qac QZ QT Qcs Qaa Qap QaG QQ QJ QcQl QcQa QY QN QG Qby Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN Qai QN QT QJ QaM Qdc QQ QY QaX Qad Qah QG Qaa QhI QaI Qbw QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QaT QZ.
Import panSem.
Import Qas QT QQ QO5 Qac QJ Qab QN QaT Qad Qnu Qap QG Qai Qc7 Qa9 Qaa Qat QbaY QY Qah.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QZ QT Q7l Qcs Qaa Qap QbJ QaG QQ QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN QG Qa2 Qby Qad QY Qac QjJ Qia Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Import QeeQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 Qcp6 QbAp Q8e Qac QaQ Qap QQ QRk Q3y QF4 Qe0.
Import SiteTracker QtL QZ QT.
Import QaG Qab QJ.
Import QP2 QN QhD QAJ Qup Qad Qaa.
Import Qsu Qia QfH QdKv Qbu QjX Qcj Qa3 QaP QaH Qbp Qug Qua Qrm Qyz Qts Qgf QeY Qit Qai Qbw FrameIterationWork QbJ Qb7.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Import QdKz QdLh QdLe QcpK QbF QE1.
Import QdLi QeeW.
Theorem finish_undo input ctxt s0 k(fin:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start 1 ->undo_driver_heads start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykh5 start ->Ykh6 start ->reached QG.entry_call start Qcs.finish_body fin ->2<=clock fin ->quick_reached Qcs.finish_body fin.
Proof.
intros D start Heads Price(r&z&Top&Ztime)U P Live Stop Fin Fclk.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdDM start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Yfo pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yas _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiFH input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydyd _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(YdyO _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(Yl3 head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Y9W input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZc start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yl in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaK _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YF fin child)by(unfold YF;rewrite Ke;exact Ev).
destruct(YZc start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yl pre rec 16=panSem.Word kd).
{ unfold Yl in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yl pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg7e pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaC pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(exact_site _ _ Route)as(ep0& ->).
destruct(evaluate(Qcs.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya7 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact Ready.
Qed.
End QeeZ.
Module Qeea.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 Qby Qup Qmv Qwr QJs Qab QT QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQc QN QaT.
Import words alignment.
Import QcQb QT Qcs Qap QJ QN Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QaX Qaw QhI QaI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT.
Import panSem.
Import Qas QT QO5 QJ Qab QN QaT Qnu Qap Qc7 Qa9 Qat QbaY Qaw.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QJ Qab Q9o QN Qa2 Qby QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Import Qcp2 QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp.
Import QdKz Qcn QcR Qej Qfl Qsu QN QT QJ Qcj QbX Qcy Qaw QdKx Qb6 QeW QhQ QsG QbL SiteTracker FrameIterationWork.
Import QbF QeeY QeeZ QeeQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem undo_inside_finish:quick_inside Qcs.finish_body.
Proof.
refine(quick_inside_late 3 _ _).
refine(Ya8 _ _ _(Yab _ _ covered_undo_driver_heads(Yab _ _ Ye5(Yab _ _ Ykgi(Yab _ _ Ycn Yei))))).
intros input ctxt s0 k(Price&D&Open&Facts&Meter&_) (result&last&Top&_&Ztime)fin LF.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock k s0)M Bs(Yfb _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YM1 start(0+1))by(intros q Late R;exact(YGG input ctxt s0 k(0+1)D(YiC _ _ Setters) (proj1(Ym0 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YM1 start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj43 input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3u input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:Ykh5 start).
{ intros head pre Hd Px On Late Op.
pose proof(Yas _ _ _ _(Qcj.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykh6 start).
{ intros head pre Hd Px On Late Dn;exact(Yj41 input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(evaluate(Qcs.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(Yas _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
exact(finish_undo input ctxt s0 k fin D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))U1 P1 Lv St LF Late).
Qed.
End Qeea.
Module Qeeb.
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
Import SourceSemantics Parameters.
Import asm.
Import Qbh3 QbXh Qbh4 Qup Qas QT QU Qcs Qap QaG QnT QQ QJ Qab Q5F QcX2 QcR2 QcR6 QjJ QN Qa2.
Import Parameters.
Import SourceSemantics.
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
Import QbXg Qwa QA1 Qup Qas QT QU Qap QaG QnT QQ Qab QjJ QN.
Import QeeT SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc7 QT QiZ Qlc QQ QJ QN QG.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qas QQ QJ QN QG QcXB QcG QU QT.
Import SourceSemantics Parameters.
Import panProps.
Import Qcfo QcX8.
Import HostMemory.
Import Lia.
Import Qd11 Qcl4 Qcl7 Qcl5 Qap QJ Qab QQ QAv QaG Qam QazL QdME Qbp Qa3 Q49 QnT QkX QaH QaP QeeQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma unmodified_credit(s:T)w:mapped s ->Ya s(strlit "snap")w ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->quick_undo s.
Proof.
intros M Snap J;refine(quick_flat s 7 M _ _);[vm_compute;discriminate|intros r t k E N W].
pose proof(restore_work s t r k M E N W)as L.
assert(Zero:Yx0 s=0).
{ unfold Yx0,Ya in*;rewrite J,Snap;cbn[ValWord];lia. }
rewrite Zero,N.mul_0_r in L;lia.
Qed.
Lemma choose_epilogue(start head pre en y:T)flag w:YkjY start ->reached QG.entry_call start driver head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->2<=clock pre ->mapped en ->Yj en=Yj(dec_clock pre) ->Yj y=Yj en ->eval en(Ybc(strlit "ev")160)=Some(ValWord flag) ->flag<>n2w 0 ->eval en YeYR=Some(ValWord w) ->Ya y(strlit "snap")w ->quick_undo y.
Proof.
intros Dirty At Prefix On Late M Eq Entry Flag NZ Snap Hw.
assert(My:mapped y)by(change(mapped(Yj y));rewrite Entry;exact M).
destruct(classic(FLOOKUP(globals y)journal_key=Some(ValWord w)))as[Same|Diff].
{ exact(unmodified_credit y w My Hw Same). }
change(eval(Yj en)(Ybc(strlit "ev")160)=Some(ValWord flag))in Flag.
change(eval(Yj en)YeYR=Some(ValWord w))in Snap.
rewrite Eq in Flag,Snap.
assert(Child:exists child,YF(dec_clock pre)child).
{ unfold YF. change(eval pre(Ybc(strlit "ev")160)=Some(ValWord flag))in Flag.
unfold Ybc,YfP in Flag;cbn[eval extra.OPT_MMAP]in Flag.
change(globals(dec_clock pre))with(globals pre).
destruct(FLOOKUP(globals pre)(strlit "ev"))as[[[child]| |]|];try(exists child;reflexivity);try discriminate Flag.
}
destruct Child as(child&Ev).
assert(Need:~Y0V(dec_clock pre)).
{ intros[No|(v&SnapshotRead&J)].
- change(eval(Yj(dec_clock pre))(Ybc(strlit "ev")160)=Some(ValWord(n2w 0)))in No;rewrite Flag in No;injection No as H;exact(NZ H).
- change(eval(Yj(dec_clock pre))YeYR=Some(ValWord v))in SnapshotRead.
rewrite Snap in SnapshotRead;injection SnapshotRead as<-;apply Diff;rewrite(f_equal(@globals _ _)(eq_trans Entry Eq):globals y=globals(dec_clock pre));exact J. }
destruct(Dirty head pre child At Prefix On Late Ev Need)as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Geo&Live&_).
refine(live_entry_credit(dec_clock pre)y _ _(eq_trans Entry Eq)).
- change(mapped(Yj(dec_clock pre)));rewrite<-Eq;exact M.
- exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End Qeeb.
Module Qeec.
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
Import SourceSemantics Parameters.
Import asm.
Import Qbh3 QbXh Qbh4 Qup Qas QT Qcs Qap QQ QJ Qab Q5F QcX2 QcR2 QcR6 QjJ QN Qa2.
Import Parameters.
Import SourceSemantics.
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
Import QbXg Qwa QA1 Qup Qas QT Qap QQ Qab QjJ QN.
Import Qaq QeeT SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc7 QT Qav QiZ Qlc QQ QJ QN QG.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qas QQ QJ QN QG QcXB QcG QT.
Import SourceSemantics Parameters.
Import panProps.
Import Qcfo QcX8.
Import HostMemory.
Import Lia.
Import Qd11 Qcl4 Qcl7 Qcl5 QcT Qav Qap Qaq QJ Qab QQ Qcf QTR QAv Qcl6 QazL QdME Qbp Qa3 QaH QaP QeeQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Ql1 Qeeb.
Local Definition restore_body_mark(p:prog 64):=match p with|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n") |_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(Yrq restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(YaD(Yiw restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcf QTR QAv Qcl6.
Local Definition epi_members:=Eval vm_compute in grow_preparation 24(source_callees(Yh guestFn_frame_epilogue)).
Local Example epi_scope:List.forallb(YaD Yiuk(Ydz epi_members))(functions guestAst)=true/\ List.forallb(YaD(fun _=>false)(Ydz epi_members))(functions guestAst)=true/\ excludes_site(fun _=>false)(Ydz epi_members)(Yh guestFn_frame_epilogue)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem epilogue_restores(start head pre en:T):YkjY start ->reached QG.entry_call start driver head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->2<=clock pre ->mapped en ->Yj en=Yj(dec_clock pre) ->quick_reached(Yh guestFn_frame_epilogue)en.
Proof.
intros Dirty Begin Prefix On Late M Eq x r t k Path Mx.
destruct(Ygm _ _ _ unique_restore_decl restore_parents(Yh guestFn_frame_epilogue)en x _(proj1 M)ltac:(vm_compute;reflexivity)eq_refl Path eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&Fn&Here&Call& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:Yiuk p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct epi_scope as(A&C&B).
pose proof(YMt _ _ _ _ _ _ A C B(proj1 M)At Mark)as Lex.
destruct(YeYU en u p _ args Lex Here)as(-> &_& -> &flag&Ev&Nz).
destruct(YeYV en _ ls rt(proj1 M)Call)as(w&Snap&_&Hw&Entry).
exact(choose_epilogue start head pre en _ flag w Dirty Begin Prefix On Late M Eq Entry Ev Nz Snap Hw r t k).
Qed.
End Qeec.
Module Qeed.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 QY Qby Qup Qmv Qwr QJs Qab QT Qac QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQc QN QaT.
Import words alignment.
Import QcQb Qac QaI QdLz Qeea QT Qcs Qap QJ QY QN Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QY QaX QhI QaI Qbw QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QaT Qaf.
Import panSem.
Import Qas QT QO5 Qac QJ Qab QN QaT Qap Qc7 Qa9 Qat QbaY QY.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QJ Qab Q9o QN Qa2 Qby QY Qac QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Import Qcp2 QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp.
Import Qcn QcR Qfl QN QT QJ Qcj Qaf QY QbX QeW QsG SiteTracker FrameIterationWork.
Import QbF Qeec QdME QdMI QdMF Qbw Qac QeeQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem undo_inside_epi:quick_inside(Yh guestFn_frame_epilogue).
Proof.
refine(quick_inside_late 3 _ _).
refine(Ya8 _ _ _(Yab _ _ YkjZ Ycn)).
intros input ctxt s0 k(Dirty&Facts) (result&last&Top&_&Ztime)en Here.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
set(start:=set_clock k s0)in*.
pose proof(proj1 M:code start=Yi)as C.
destruct(Ykjd start en C Here)as(head&pre&site&Begin&Prefix&On&Follow&Edge&Eq).
pose proof(YdD _ _ _ _ _ Follow)as V.
assert(Ci:code(dec_clock pre)=Yi).
{ pose proof(YN _ _ C _ _ Begin)as Ch.
exact(YN _ _ Ch _ _(Qcj.Yck head pre Prefix)). }
pose proof(Ykjb _ _ Ci Follow)as Frame.
destruct(evaluate(Yh guestFn_frame_epilogue,en))as[rr zz]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ Here Top E)as End.
pose proof(Yas _ _ _ _ V)as Hi.
pose proof(YBG _ _ _ _ Edge)as Hi2.
assert(Late:2<=clock pre)by(pose proof(evaluate_clock _ _ _ _ E);cbn[dec_clock set_clock clock]in Hi;lia).
exact(epilogue_restores start head pre en Dirty Begin Prefix On Late(path_mapped _ _ _ _ M Here) (eq_trans Eq Frame)).
Qed.
Theorem undo_inside_rounds:quick_inside YR.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _ undo_inside_finish undo_inside_epi))).
intros input ctxt s0 k(Facts&F&E)s At en r t j Inside.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(YkjN s en(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(b&u& [-> | -> ] &Hit&Call).
- exact(F u(reached_trans _ _ _ _ _ _ At Hit)en r t j Call).
- exact(E u(reached_trans _ _ _ _ _ _ At Hit)en r t j Call).
Qed.
End Qeed.
Module Qeee.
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
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcn Qfl QaP QbM QY.
Import QJ QY.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qoq Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qay Qa7 Qum QbM Qab.
Import QrL QIN.
Import QVA Qds Qfo Qcg QF2 Qcn QDg QFL QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QQ QdH QFO QAv QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcn Qa2 QjS Qjq Qdx Qcg Qoq.
Import QrL QGP QeW QKA QFL QVA.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ.
Import QeaY.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QjS Qcn Qfl QQ Qjq Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QyD QeeM.
Import QeeS QeeR.
Import QFL Qeab.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk YbL low_opcodes.
  Lemma rate_pays:QdL2.YkhC<=lean_rate*16.
Proof. vm_compute;discriminate. Qed.
Lemma cut_merge_from {F} (s:state 64 F):List.Forall(YaW YR s)more_extras ->YaW YR s(List.last restore_given(strlit "state_restore",0)) ->YbZ YR s(Yh guestFn_htab_truncate)QeeR.thin_cut ->List.Forall(YaW YR s)cut_merge_given.
Proof.
intros Gm Un Ct;unfold cut_merge_given;apply List.Forall_app;split;[exact Gm|constructor;[exact Un|constructor;[|constructor]]].
refine(YdK _ _ "htab_truncate" _ _ _ Ct);vm_compute;reflexivity.
Qed.
  Lemma cut_inside:YmP YR(Yh guestFn_htab_truncate)QeeR.thin_cut.
Proof.
refine(Ya8 _ _ _ QeeR.thin_cut_covered);intros input ctxt s0 k H s At u r t j Re.
exact(H u r t j(reached_trans _ _ _ _ _ _ At Re)).
Qed.
Lemma union_code:FLOOKUP Yi(strlit "htab_union_into")=Some(match FLOOKUP Yi(strlit "htab_union_into")with Some(ps,_)=>ps|None=>[]end,(Yh guestFn_htab_union_into,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma union_row {F} (s:state 64 F):(forall x,reached YR s(Yh guestFn_htab_union_into)x ->mapped x ->has_heap x ->Ycl lean_rate x(Yh guestFn_htab_union_into)QeeE.YlvW) ->QlQ.Ybs lean_rate YR s cut_union_row.
Proof.
intros U ps body sh D x vs Re M H _ _ _;change(FLOOKUP Yi(strlit "htab_union_into")=Some(ps,(body,sh)))in D;rewrite union_code in D.
assert(E:body=Yh guestFn_htab_union_into)by congruence.
subst body;exact(U x Re M H).
Qed.
Lemma undo_row {F} (s:state 64 F):QeeQ.quick_reached YR s ->QlQ.Ybs lean_rate YR s cut_undo_row.
Proof.
intros Q ps body sh D x vs Re M H _ _ _.
assert(E:body=Yh guestFn_state_restore).
{ assert(K:match FLOOKUP Yi(strlit "state_restore")with Some(_,(b,_))=>b|None=>panLang.Skip end=Yh guestFn_state_restore)by(vm_compute;reflexivity).
change(FLOOKUP Yi(strlit "state_restore")=Some(ps,(body,sh)))in D;rewrite D in K;exact K. }
subst body;intros r t k E N W A.
exact(Q x r t k Re M E N W H A lean_rate ltac:(vm_compute;discriminate)).
Qed.
Section Premises.
Hypothesis Sm:YmP YR(Yh guestFn_destroy_storage)YiL.
Hypothesis Given:YkR Yfd.
End Premises.
End Qeee.
Module Qeef.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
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
Import QGY QaP Qzk Qfl QwT Qcc QuZ QqR QEy Qar Qa2 QFR QGU QHQ Qdx Qcz Qcg QHI QIO QsL QrP QsJ.
Import QrP QsJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnv QdUL QdUM QdUN QWw QdUO QdUQ QdUR QdUW QdUX QKb Qdxc Qdxe Qdxi.
Definition five_split root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] /\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
Theorem priced_rounds input ctxt s0 k rate cheap dear:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWS(set_clock(k+3)s0)1 ->Y0Q QG.entry_call start ->five_split QG.entry_call start rate cheap ->read_split QG.entry_call start rate(dear*5) ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->YLp QG.entry_call start rate(dear*32) -> (forall s t j,reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->j+rate*room t<=dear*32+rate*room s) ->Qdxc.ledger_rounds QG.entry_call start YYs cheap dear rate.
Proof.
intros D start Prem Pay Split Five Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Bound&Status& ->);pose proof(YHY s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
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
exists(m+64*N.of_nat l'+32);split;[exact(YGB _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(Yket 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbS(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(Ykfk 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YEO _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(YgL s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:YZ x).
{ destruct Drops as(_&U&P&_).
exact(Yme(set_clock(k+3)s0)x Yce(1+1)Mu(Qaw.Yaa _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock s))pc)Yar=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YLh;exact Pc|].
rewrite Dx;change(Ybp(YaZ(more 3(dec_clock s)))pc)with(more 3(Ybp(YaZ(dec_clock s))pc));rewrite YLh;exact Fetch. }
pose proof(Ykfg input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yoo 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',YYs t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YGB _ _ _ Pm(Back _(YjE _ x y l Bank Stay Fx)))|lia].
- pose proof(YCd x _ _ Fx Fa)as<-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YkP 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',YYs t p' /\((p'<=c+64*N.of_nat l+32/\j+rate*room t<=cheap+rate*room s) \/((p'+98<=c+64*N.of_nat l+32/\exists n',Yfx t n' /\n'+98<=c) \/ (p'+5<=c+64*N.of_nat l+32/\j+rate*room t<=dear*5+rate*room s)) \/(p'+32<=c+64*N.of_nat l+32/\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[| |contradiction].
{ destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 16]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=dear*5+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlmQ input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;right;split;[lia|exact Self]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlmS input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YkP 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yl4f input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YkP 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Yl4a(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _ Pm3(Back _(YjE _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YkP 3 t m3 Pm3)]|lia]]].
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yoo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YkP 3 t m3 Pm3)]|lia]]].
+pose proof(YCd x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YkP 3 t m3 Pm3) (Back _ Fb))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YkP 3 t m3 Pm3)]|lia]]].
+apply Cheap.
assert(Poor':YLl(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(YrJ x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yoo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+pose proof(YCd x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YkP 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End Qeef.
Module Qeeg.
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
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU QU3.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Lemma leaf_given {F} root(start:state 64 F):YaW root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YaW root start)trie_given).
{ constructor;[refine(YdK _ _ "trie_lookup" _ _ _(Ydr _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(YPk root start trie_given(YBM trie_given)(strlit "ws_account_leaf") (YMa root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(YaW root start)extras ->Yb2 lean_rate root start(strlit "ws_get_account_optional",([top],fast_price)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yhp root start fast_extras(fast_rows root start)) (YiE root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
End Qeeg.
Module Qeeh.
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
Import Qwb QJ.
Import QjS QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU QedK.
Definition quick_ranges:=Eval vm_compute in List.filter(fun r:rng=>negb((fst r=?32)||(fst r=?92)))live_ranges.
Import QdMN.
Definition rates:=known(YbL(mem_rows++fast))sharp_rows.
Definition with_topics(a:mlstring*list rng) :=match FLOOKUP Yi(fst a)with None=>local_rates|Some(ps,(p,_))=>match tier lean_rate rates Yea 200(List.combine(List.map fst ps) (snd a))p with None=>local_rates|Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::local_rates else local_rates end end.
Definition log_rates:=with_topics(strlit "op_log",[(0,4)]).
Eval vm_compute in List.map(fun x:YbJ=>snd(snd x)) (List.firstn 3 log_rates).
End Qeeh.
Module Qeei.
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
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import QJ.
Import QjS QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU.
Lemma checked_env {F} root(start:state 64 F)m P:Yhi root start(YaI m) ->List.forallb(YkXy(YaI m))P=true ->List.Forall(YaW root start)P.
Proof.
intros Env Test;apply List.Forall_forall;intros[f n]I ps p sh D.
pose proof(proj1(List.forallb_forall _ _)Test _ I)as Q;unfold YkXy in Q;cbn[fst snd]in Q.
destruct(YaI m f)as[l|]eqn:L;[|discriminate];apply N.eqb_eq in Q;subst l;exact(Env f ps p sh n D L).
Qed.
  End Qeei.
Module Qeej.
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
  Definition hash_split root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32;92] /\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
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
assert(Which:w2n b=92 \/w2n b=32 \/List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 20]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=middle+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]]]].
- specialize(Mid ltac:(rewrite Read;cbn[List.In];lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Hash _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qed8.load_round input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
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
End Qeej.
Module Qeek.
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
Import QEz QF2 QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qeeh.
Definition small_ranges:=List.app[(96,127); (128,143); (144,159)] (List.filter(fun r:rng=>negb(fst r=?96))Qeeh.quick_ranges).
End Qeek.
Module Qeel.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QaV QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QbQ QbP QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QHw QC1 QHr QJj Qaa Qap QaG QQ Qac Qw7 QJ Qab Qzi QY QN QG Qoj QD3 QFj QH8 Qag Qca QcK Qxd QCp Qaf Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QuF QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav QdI Qaf Qaq QJ QN.
Import QAM Qa2i Qaci Qbs QbN.
Local Opaque evaluate Yi guestAst.
Import QdbW QjF QaV Qaci.
Local Opaque evaluate Yi guestAst.
Import QdbX QbgU QbgV Qdl.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbsB QbfA Qbtu QbgV QbgU QZ QT Qag Qca QgH QdX Qh6 Qcu Qil Qaa QbQ Qap QaG QnN QbP QQ QbF Qac QmV QdI Qaf QJ Qab QY QN QG QbB4 Qk1 QA9 QfP.
Import QdbY Qdbd Qdkp QdbW QdbX SiteTracker QaM QaV Qa2 Qge QuF Qa2i.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdkq Qav Qbs QJC QAM.
  Definition start_mark(p:prog 64):bool:=match p with Seq _(Dec x _ _ _)=>bool_decide(x=strlit "msg") &&hasc(strlit "run_precompile")p|_=>false end.
Definition start_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "frame_prologue"].
Definition Ylvk f:=negb(in_list start_users f).
Example start_closed:forallb(YaD start_mark Ylvk)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_marked:start_mark prologue=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_inside:match prologue with Seq a b=>excludes_site start_mark Ylvk a&&excludes_site start_mark Ylvk b|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylvl(s e:S):code s=Yi ->reached prologue s prologue e ->e=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof prologue_inside as In;pose proof(YfE _ _ _ _ C Edge)as Cu.
destruct prologue eqn:Shape;try discriminate In;apply andb_true_iff in In as[I1 I2].
assert(Ex:excludes_site start_mark Ylvk q=true)by(inversion Edge;subst;assumption).
pose proof(YaR start_mark Ylvk start_closed _ _ _ _ Cu Ex Tail)as Bad;rewrite<-Shape,prologue_marked in Bad;discriminate Bad.
Qed.
Lemma Ylvm(s x y:S)c1 c2 a1 a2:lreach YfO s c1 x ->YJ c1(strlit "frame_prologue")a1 ->lreach YfO s c2 y ->YJ c2(strlit "frame_prologue")a2 ->x=y.
Proof.
assert(One:forall c z a,lreach YfO s c z ->YJ c(strlit "frame_prologue")a ->exists v w,eval s(Const(n2w 0))=Some v/\eval(set_var(strlit "err")v s)(Const(n2w 0))=Some w/\z=set_var(strlit "done")w(set_var(strlit "err")v s)).
{ intros c z a L Here;cbn[Yh guestFn_frame_start body]in L.
destruct(Ymr _ _ _ _ _ _ _ L)as[(-> &_)|(v&V&_&L1)];[contradiction Here|].
destruct(Ymr _ _ _ _ _ _ _ L1)as[(-> &_)|(v1&V1&_&L2)];[contradiction Here|].
destruct(YdW _ _ _ _ _ L2)as[(-> &_)|[In|(z0&_&Bad)]];[contradiction Here| |exfalso;exact(Yfj _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))].
destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(b&y0&Down&Later)].
- exists v,v1;exact(conj V(conj V1 eq_refl)).
- exfalso;inversion Down;subst;exact(Yfj _ _ _ _ _ _ Later Here ltac:(vm_compute;reflexivity)). }
intros L1 H1 L2 H2;destruct(One _ _ _ L1 H1)as(v&w&V&W& ->);destruct(One _ _ _ L2 H2)as(v' &w' &V' &W' & ->).
rewrite V in V';injection V' as<-;rewrite W in W';injection W' as<-;reflexivity.
Qed.
Lemma Ylvn(s p x:S)c args b ls rt:code s=Yi ->reached YfO s prologue p ->lreach YfO s c x ->YJ c(strlit "frame_prologue")args ->QJ.entry_call x(strlit "frame_prologue")args b ls rt ->p=set_locals ls(dec_clock x).
Proof.
intros C R L Here En.
destruct(Yh9 start_mark(named[strlit "frame_prologue"])Ylvk start_closed YfO s _ p C ltac:(vm_compute;reflexivity)R prologue_marked)as(f&c2&x2&args2&b2&ls2&rt2&N&L2&Here2&En2&In).
apply one_name in N;subst f.
pose proof(Ylvm _ _ _ _ _ _ _ L Here L2 Here2)as<-.
pose proof(YN _ _ C _ _(Y8 _ _ _ _ L))as Cx.
assert(b2=prologue)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En2);reflexivity).
rewrite(Ylvl _ _(Cx:code(set_locals ls2(dec_clock x))=Yi)In).
pose proof(proj2(prologue_walk _ _ _ _ L Here))as ->;pose proof(proj2(prologue_walk _ _ _ _ L2 Here2))as ->.
destruct En as(v1&A1&K1&_);destruct En2 as(v2&A2&K2&_);rewrite A1 in A2;injection A2 as<-;rewrite K1 in K2;injection K2 as _<- _;reflexivity.
Qed.
Theorem Ylvo input ctxt s0 k(s t:S)ev rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall en,reached YfO s prologue en ->Yj en=Yj s ->forall a,two_cells ev a ->transfer_keeps en a) ->checked YfO s ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->spendable t ev+45000<=spendable s ev.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Mode Check Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YW9 _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "ev")=Some(ValWord ev) /\ spendable before ev<=spendable z ev/\ forall a,Yfq ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));destruct(Bind _ B)as(Ez&Cz).
split;[exact B|split;[exact Logic.I|]].
unfold spendable,Ybw,Yl;rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact Cz|split;[exact Ez|split;[reflexivity|intros;reflexivity]]].
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ypr st u ev rec err rv[strlit "ev"]eq_refl Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v)).
split;[exact B|split;[reflexivity|]].
rewrite(f_equal globals Res:globals before=globals u).
split;[exact Cu|split;[rewrite(Keys _(or_introl eq_refl));exact V|split]].
+change(spendable(Yj before)ev<=spendable(Yj z)ev).
rewrite Res,<-Hst;exact(Yh6V st u ev rec err rv Mst Fr Gap V R Em Loc Hand).
+intros a Away;rewrite(f_equal memory Res:memory before=memory u),(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Eb&Debit&Kb).
destruct(YLE _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory before a).
{ intros a Safe;rewrite(f_equal memory End:memory t=memory last);destruct W as[Eq|(_&H)];[rewrite Eq;reflexivity|exact(H _ Safe)]. }
assert(Ee:YF en ev)by(unfold YF;now rewrite Glo).
assert(Keepc:spendable t ev<=spendable before ev).
{ assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
unfold spendable,Ybw,Yl;rewrite !Keep;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
destruct(YlUa[strlit "frame_prologue"]YfO s(proj1 Ms)ltac:(vm_compute;reflexivity)Check)as(f&c&x&args&b0&ls&rt&N&L&Here&En&In).
apply one_name in N;subst f.
pose proof(Y8 _ _ _ _ L)as Rx.
assert(b0=prologue)as ->by(rewrite(Qca.entry_body x _ _ _ _ _(proj1(path_mapped _ _ _ _ Ms Rx))En);reflexivity).
pose proof(Ylvn _ _ _ _ _ _ _ _(proj1 Ms)Site L Here En)as Same.
rewrite<-Same in In.
assert(Ea:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Glo;exact Ev).
pose proof(YlUd input ctxt s0 k en z ev rr D Ren Men Ea Fr(Mode en Site Entry)In B Flow)as Drop.
assert(Se:spendable en ev=spendable s ev)by(unfold spendable,Ybw,Yl;rewrite Mem;reflexivity).
lia.
Qed.
End Qeel.
Module Qeem.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QN QG QD3 QFj QH8 QcK Qxd QCp Qaf Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QuF QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaf Qaq QJ QN.
Import QAM Qa2i Qaci Qbs QbN.
Local Opaque evaluate Yi guestAst.
Import QdbW QjF Qaci.
Local Opaque evaluate Yi guestAst.
Import QdbX QbgU QbgV Qdl.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QT Qil Qap QnN QbF QmV Qaf QJ Qab QN QG.
Import QdbY Qdbd Qdkp QdbW QdbX SiteTracker QaM Qa2 QuF Qa2i.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdkq Qav Qbs QJC QAM Qkm.
  Fixpoint once f(p:prog 64):bool:=negb(hasc f p) ||match p with|Seq a b=>(negb(hasc f a) &&once f b) ||(once f a&&negb(hasc f b)) |If _ a b=>once f a&&once f b|Dec _ _ _ q=>once f q|panLang.Call None _ _|panLang.Call(Some(_,None))_ _=>true|panLang.Call(Some(_,Some(_,(_,h))))_ _=>negb(hasc f h) |DecCall _ _ g _ q=>if bool_decide(g=f)then negb(hasc f q)else once f q|_=>false end.
Theorem Ylvp f p:once f p=true ->forall {F}(s x y:state 64 F)c1 c2 a1 a2,lreach p s c1 x ->YJ c1 f a1 ->lreach p s c2 y ->YJ c2 f a2 ->c1=c2/\x=y.
Proof.
induction p;intros Ok F sa xa ya c1 c2 a1 a2 L1 H1 L2 H2; (cbn[once]in Ok;lazymatch type of L1 with lreach ?q _ _ _=>destruct(hasc f q)eqn:Has end;[cbn[negb orb]in Ok|exfalso;exact(Yfj _ _ _ _ _ _ L1 H1 Has)]);try discriminate Ok;destruct(lreach_first _ _ _ _ L1)as[(-> & ->)|(q1&u1&S1&I1)];destruct(lreach_first _ _ _ _ L2)as[(-> & ->)|(q2&u2&S2&I2)];try contradiction H1;try contradiction H2;try(split;reflexivity).
 
- inversion S1;subst;inversion S2;subst.
repeat match goal with A:eval ?s ?e=Some _,B:eval ?s ?e=Some _|- _=>rewrite A in B;injection B as<- end.
exact(IHp Ok _ _ _ _ _ _ _ _ I1 H1 I2 H2).
 
- apply orb_true_iff in Ok as[Ok|Ok];apply andb_true_iff in Ok as[O1 O2].
+apply negb_true_iff in O1;inversion S1;subst;[exfalso;exact(Yfj _ _ _ _ _ _ I1 H1 O1)|].
inversion S2;subst;[exfalso;exact(Yfj _ _ _ _ _ _ I2 H2 O1)|].
repeat match goal with A:evaluate ?a=(None,_),B:evaluate ?a=(None,_) |- _=>rewrite A in B;injection B as<- end.
exact(IHp2 O2 _ _ _ _ _ _ _ _ I1 H1 I2 H2).
+apply negb_true_iff in O2;inversion S1;subst;[|exfalso;exact(Yfj _ _ _ _ _ _ I1 H1 O2)].
inversion S2;subst;[|exfalso;exact(Yfj _ _ _ _ _ _ I2 H2 O2)].
exact(IHp1 O1 _ _ _ _ _ _ _ _ I1 H1 I2 H2).
 
- apply andb_true_iff in Ok as[O1 O2].
inversion S1 as[| | |g1 a1' b1 s1 w1 W1| | | |];subst;inversion S2 as[| | |g2 a2' b2 s2 w2 W2| | | |];subst.
rewrite W1 in W2;injection W2 as<-.
destruct(negb _);[exact(IHp1 O1 _ _ _ _ _ _ _ _ I1 H1 I2 H2)|exact(IHp2 O2 _ _ _ _ _ _ _ _ I1 H1 I2 H2)].
 
- exfalso;destruct o as[[dst[[tg[kh h]]|]]|];try discriminate Ok;inversion S2;subst;apply negb_true_iff in Ok;exact(Yfj _ _ _ _ _ _ I2 H2 Ok).
- exfalso;destruct o as[[dst[[tg[kh h]]|]]|];try discriminate Ok;inversion S1;subst;apply negb_true_iff in Ok;exact(Yfj _ _ _ _ _ _ I1 H1 Ok).
- exfalso;destruct o as[[dst[[tg[kh h]]|]]|];try discriminate Ok;inversion S1;subst;apply negb_true_iff in Ok;exact(Yfj _ _ _ _ _ _ I1 H1 Ok).
 
- exfalso;cbn[YJ]in H1;destruct H1 as[-> ->];rewrite(proj2(bool_decide_spec _)eq_refl)in Ok;apply negb_true_iff in Ok.
inversion S2;subst;exact(Yfj _ _ _ _ _ _ I2 H2 Ok).
- exfalso;cbn[YJ]in H2;destruct H2 as[-> ->];rewrite(proj2(bool_decide_spec _)eq_refl)in Ok;apply negb_true_iff in Ok.
inversion S1;subst;exact(Yfj _ _ _ _ _ _ I1 H1 Ok).
- destruct(bool_decide _)in Ok.
+exfalso;apply negb_true_iff in Ok;inversion S1;subst;exact(Yfj _ _ _ _ _ _ I1 H1 Ok).
+inversion S1;subst;inversion S2;subst.
repeat match goal with A:QJ.entry_call ?s ?f ?a _ _ _,B:QJ.entry_call ?s ?f ?a _ _ _|- _=>destruct A as(? & ?A1& ?K1&_);destruct B as(? & ?A2& ?K2&_)end.
repeat match goal with A:extra.OPT_MMAP ?a ?b=Some _,B:extra.OPT_MMAP ?a ?b=Some _|- _=>rewrite A in B;injection B as<- end.
repeat match goal with A:lookup_code ?a ?b ?c=Some _,B:lookup_code ?a ?b ?c=Some _|- _=>rewrite A in B;injection B as<- <- _ end.
repeat match goal with A:evaluate ?a=_,B:evaluate ?a=_|- _=>rewrite A in B;injection B as<- <- end.
exact(IHp Ok _ _ _ _ _ _ _ _ I1 H1 I2 H2).
Qed.
Section Entry.
Variable f:funname.
Variable body:prog 64.
Variable mark:prog 64 ->bool.
Variable out:funname ->bool.
Hypothesis closed:forallb(YaD mark out)(functions guestAst)=true.
Hypothesis marked:mark body=true.
Hypothesis inside:match body with Seq a b=>excludes_site mark out a&&excludes_site mark out b|Dec _ _ _ q=>excludes_site mark out q|_=>false end=true.
Hypothesis known:exists ps sh,FLOOKUP Yi f=Some(ps,(body,sh)).
Lemma Ylvq(s e:S):code s=Yi ->reached body s body e ->e=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof(YfE _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site mark out q=true)by(destruct body;try discriminate inside;[|apply andb_true_iff in inside as[I1 I2]];inversion Edge;subst;assumption).
pose proof(YaR mark out closed _ _ _ _ Cu Ex Tail)as Bad;rewrite marked in Bad;discriminate Bad.
Qed.
Theorem YRx root(s p x:S)c args b ls rt:once f root=true ->excludes_site mark(fun g=>named[f]g||out g)root=true ->code s=Yi ->reached root s body p ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->b=body/\p=set_locals ls(dec_clock x).
Proof.
intros One Ex C R L Here En.
destruct(Yh9 mark(named[f])out closed root s _ p C Ex R marked)as(g&c2&x2&args2&b2&ls2&rt2&N&L2&Here2&En2&In).
apply one_name in N;subst g.
destruct(Ylvp f root One _ _ _ _ _ _ _ L Here L2 Here2)as(<- & <-).
assert(args2=args)as ->by(destruct c;cbn[YJ]in Here,Here2;try contradiction;destruct Here as[_<-];destruct Here2 as[_<-];reflexivity).
pose proof(YN _ _ C _ _(Y8 _ _ _ _ L))as Cx.
destruct En as(v1&A1&K1&_);destruct En2 as(v2&A2&K2&T2);rewrite A1 in A2;injection A2 as<-;rewrite K1 in K2;injection K2 as<- <- <-.
assert(b=body)as ->.
{ destruct known as(ps&sh&Kn);unfold lookup_code in K1;rewrite Cx,Kn in K1;destruct(_&&_)%bool in K1;[injection K1 as<- _ _;reflexivity|discriminate K1]. }
split;[reflexivity|exact(Ylvq _ _(Cx:code(set_locals ls(dec_clock x))=Yi)In)].
Qed.
End Entry.
End Qeem.
Module Qeen.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QkF QiM Qat QGm QAL Qc8 Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QbP QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QU QHw QC1 QHr QJj Qaa Qap QaG QQ Qac Qw7 Qai QJ Qab Qzi QY QN QG Qoj QD3 QFj QJd QH8 QcK Qxd QCp Qhw QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi Qar QiX QbF.
Import QJu QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qav QJ QN.
Import QAM Qa2i Qaci.
Local Opaque evaluate Yi guestAst.
Import QdbW QjF Qaci.
Local Opaque evaluate Yi guestAst.
Import QdbX QbgU QbgV Qdl.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QZ QT QdX Qil Qaa Qap QaG QnN QbP QQ QbF Qac Qai QmV QJ Qab QY QN QG.
Import QdbY Qdbd Qdkp QdbW QdbX SiteTracker QaM Qa2 Qge Qa2i.
Import QGm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdkq Qav QAM Qkm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QO0 Qbte Qas QZ Qhw QT QU Qgp Qee Qap QaG QQ Qac Qai QiX QgV QJ Qab QY QN QG Qge Qar Qbtv QbgU Qbtw QbF.
Import Parameters.
Import SourceSemantics.
Import extra.
Import Qbty Qbu0 QbFQ Qc8 Qaa QbP QdX Qa2 QmV QdNg Qdkq Qeel Qeem.
  Definition child_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "err") &&hasc(strlit "frame_prologue")p|_=>false end.
Definition Ylvr:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "frame_start"].
Definition Ylvs f:=negb(in_list Ylvr f).
Example Yh9Z:forallb(YaD child_mark Ylvs)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example frame_start_row:FLOOKUP Yi(strlit "frame_start")=Some([],(YfO,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylvt(s:S)(m:word 64)i:mapped s ->scratchStart<=w2n m ->w2n m+176<=2965299200 ->i+8<=176 ->i mod 8=0 ->i<=168 ->aligned 3 m ->memaddrs s(m+n2w i)%w.
Proof.
intros[_ D]Low Hi Fit Mod _ Al;rewrite D.
change(2952790016<=w2n m)in Low.
apply aligned_iff in Al;change(w2n m mod 8=0)in Al.
pose proof(Yq m i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n m+i-sourceBase)/8);split.
- change((m+n2w i)%w=(n2w sourceBase+n2w((w2n m+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(m+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n m+i-2701131776)/8<3888119741);lia.
Qed.
Definition drained(s t:S)ev rec:Prop:=Yeu s t ev rec/\YdU t ev/\ exists child fresh kind msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\ YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\ kind<>n2w 0/\Yju t fresh ev rec kind msg/\YdU t child/\ spendable t ev+spendable t child+45000<=spendable s ev.
Theorem Ylvu input ctxt s0 k(s en fin:S)value ev rec m fp bank gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YH ev ->w2n rec+104<=w2n ev ->YZ en ->reached QG.entry_call start(Yh guestFn_start_child)en ->evaluate(Yh guestFn_start_child,en)=(Some(panSem.Return value),fin) ->Ya en(strlit "cm")m ->Ya en(strlit "kind")(n2w 1) ->Yiz en YfL ->YF en ev ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) ->FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n rec ->Yl en m 40=panSem.Word gas ->Yl en m 48=panSem.Word bank -> (YiP en m \/ (Ygio en m/\ exists lower,YC QG.entry_call start lower/\YB QG.entry_call start lower/\lower<=clock fin)) ->Yeu s en ev rec ->YdU en ev ->spendable en ev+w2n gas+2<=spendable s ev ->checked(Yh guestFn_start_child)en ->drained s fin ev rec.
Proof.
intros D start M Fr Gap Arena Reach Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank Mode Obs Len Credit Check.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D Reach ltac:(cbn;auto))as Empty.
destruct(YhA7(Yh guestFn_start_child)en en fin ev rec m fp gas bank value(reached_root _ _)Me Arena Empty Ev Cur Cm Kind Keys Fp Sp Fits Below Gas Bank Child)as(head&last&out&c&r&LocalSite&Mh&Em&Act&R&Fc&Base&Sep&EndC&Link&Msg&Zero&G&Spill&High&Frame&Run&End).
pose proof(reached_trans _ _ _ _ _ _ Reach LocalSite)as Site.
assert(Room:w2n m+176<=dimword 64)by(pose proof(w2n_lt rec);lia).
assert(Result:YF last c/\FLOOKUP(globals last)(strlit "cur_cont")=Some(ValWord r) /\ spendable last c<=spendable head c/\ (forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c<=w2n a) ->Yg4I c a ->Yfq c r a ->memory last a=memory head a)).
{ destruct Mode as[Quiet|(Rows&lower&U&P&Time)].
- assert(Q:YiP head m)by(exact(YfXs en head m Room(eq_trans(proj2 Mh)(eq_sym(proj2 Me)))High Quiet)).
destruct(YhAB input ctxt s0 k head last c r out m D M Site Em Act R Fc Sep Base Msg Q Room Run)as(Al&Cl&Paid&Protect).
refine(conj Al(conj Cl(conj Paid _)));intros a A _;apply Protect;lia.
- destruct Frame as((hp&Heap) &J&SO&Fresh).
assert(Q:Yz1 head c r m).
{ refine(conj _(conj SO Fresh));refine(YhA3 en head m hp Heap J _ _ Rows);unfold Yl;apply High;rewrite Yq by lia;lia. }
exact(YhA1 input ctxt s0 k lower head last c r out m D M Site Em Act R Fc Sep Base Msg Q U P(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ LocalSite Child Run))Run). }
assert(Drop:spendable last c+45000<=spendable head c).
{ destruct(YlUa[strlit "frame_start"](Yh guestFn_start_child)en(proj1 Me)ltac:(vm_compute;reflexivity)Check)as(f&c0&x&args&b0&ls&rt&N&L&Here&En&In).
apply one_name in N;subst f.
destruct(YRx(strlit "frame_start")YfO child_mark Ylvs Yh9Z eq_refl eq_refl(ex_intro _[](ex_intro _ One frame_start_row)) (Yh guestFn_start_child)en head x c0 args b0 ls rt ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)(proj1 Me)LocalSite L Here En)as(-> &Same).
rewrite<-Same in In.
refine(Ylvo input ctxt s0 k head last c r out D M Site Em Act R Fc Sep Base _ In Run).
intros p Rp Fq a Two.
assert(Pa:YF p c)by(change(YF(Yj p)c);rewrite Fq;exact Act).
assert(Mp:mapped p)by(change(mapped(Yj p));rewrite Fq;exact Mh).
assert(Hi:w2n c+280<=2965299200)by exact(proj1(proj2 Fc)).
assert(High2:w2n c<=w2n a)by(destruct Two as[->| ->];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct Mode as[Quiet|(Rows&lower&U&P&Time)].
- assert(Q:YiP head m)by(exact(YfXs en head m Room(eq_trans(proj2 Mh)(eq_sym(proj2 Me)))High Quiet)).
assert(Qp:YiP p m)by(apply(YfXs head p m Room);[exact(eq_trans(proj2 Mp)(eq_sym(proj2 Mh)))|intros a0 _;exact(f_equal(fun st=>memory st a0)Fq)|exact Q]).
assert(Pm:Yl p c 112=panSem.Word m)by(change(Yl(Yj p)c 112=panSem.Word m);rewrite Fq;exact Msg).
assert(Dc:memaddrs p(c+n2w 112)%w)by exact(Yg07 p c Mp Fc 112 ltac:(lia)ltac:(reflexivity)).
assert(Dm:memaddrs p(m+n2w 136)%w).
{ destruct Arena as(h0&f0&s1& (_&_&S1) &Ord);change(FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord s1))in S1;rewrite Sp in S1;injection S1 as<-.
refine(Ylvt p m 136 Mp ltac:(lia)_ ltac:(lia)eq_refl ltac:(lia)_);[|exact(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Ord)))))))].
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;lia. }
intros site f caller args1 b1 ls1 rt1 o t Name At1 Here1 _ _ _;exfalso;destruct Name as[->| ->].
+exact(Y6f p caller site args1 c m(proj1 Mp)Pa Dc Pm Dm Qp At1 Here1).
+exact(Yklk p caller site args1 c m(proj1 Mp)Pa Dc Pm Dm Qp At1 Here1).
- assert(Q:Yz1 head c r m).
{ destruct Frame as((hp&Heap) &J&SO&Fresh);refine(conj _(conj SO Fresh));refine(YhA3 en head m hp Heap J _ _ Rows);unfold Yl;apply High;rewrite Yq by lia;lia. }
refine(transfer_cells input ctxt s0 k lower head p r c m D U P Site _ Act Fc Msg Base Sep Q Rp Fq a High2).
intros r0 t0 E0;rewrite Run in E0;injection E0 as<- <-.
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ LocalSite Child Run)). }
destruct Result as(Al&Cl&Paid&Protect).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(Ext:forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c+280<=w2n a \/a=(c+n2w 32)%w) ->a<>(r+n2w 32)%w ->memory fin a=memory head a).
{ intros a A Place Apart;rewrite(f_equal fst End:memory fin=memory last).
apply Protect;[exact A| | |].
- destruct Place as[L|[H| ->]];[auto|right;lia|right;rewrite Yq by lia;lia].
- destruct Place as[L|[H|Eq]];[left;left;left;lia|left;left;auto|right;exists 32;auto].
- split;[|exact Apart].
intros i I Eq;assert(B:i<280/\i<>32)by(cbn in I;intuition lia).
destruct Place as[L|[H| ->]].
+rewrite Eq,Yq in L by lia;lia.
+rewrite Eq,Yq in H by lia;lia.
+apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Above:forall a,w2n m<=w2n a ->memory fin a=memory en a).
{ intros a B;rewrite Ext;[apply High;exact B|lia|right;left;lia|intros ->;rewrite Yq in B by lia;lia]. }
assert(Fields:forall i,i<280 ->Yl fin ev i=Yl en ev i).
{ intros i I;apply Above;rewrite Yq by lia;lia. }
split.
- intros a H;rewrite Above;[exact(Obs a H)|].
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Yq by lia;lia|lia].
- split;[apply(Yty en fin ev Len);exact(Fields 32 ltac:(lia))|].
exists c,r,(n2w 1),m.
unfold YF;rewrite(f_equal snd End:globals fin=globals last).
split;[exact Al|split;[exact Cl|split;[exact Fc|split;[exact Sep|split;[lia|split;[discriminate|]]]]]].
split.
+assert(K:forall i,i<104 ->i<>32 ->Yl fin r i=Yl head r i).
{ intros i I Ne;apply Ext;[rewrite Yq by lia;lia|left;rewrite Yq by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold Yju;rewrite !K by lia;rewrite Ext;[exact Link|lia|left;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
+split.
*apply YdH4;unfold Yl;rewrite Ext;[exact Zero|rewrite Yq by lia;lia|auto|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
*assert(Parent:spendable fin ev=spendable en ev)by(unfold spendable,Ybw;rewrite !Fields by lia;reflexivity).
assert(Same:spendable fin c=spendable last c)by(unfold spendable,Ybw,Yl;rewrite(f_equal fst End:memory fin=memory last);reflexivity).
assert(Total:spendable head c=w2n gas)by(unfold spendable,Ybw;rewrite G,Spill;change(w2n gas+0=w2n gas);lia).
lia.
Qed.
End Qeen.
Module Qeeo.
Import byte.
Import QE4 Qaj Qll QDe QpG Qqv QpI Qdx Qav QaV QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QN Qoj QD3 QFj QH8 Qca QcK Qxd QCp Qaf QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QJu QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaj Qaf QJ QN.
Import QAM Qa2i Qaci.
Local Opaque evaluate Yi guestAst.
Import QdbW QjF QaV Qaci Qaj.
Local Opaque evaluate Yi guestAst.
Import QdbX QbgU QbgV Qdl.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QT Qca Qil Qap QnN QbF QmV Qaf QJ Qab QN.
Import QdbY Qdbd Qdkp QdbW QdbX SiteTracker QaM QaV Qa2 Qa2i.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdkq Qav QAM Qkm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QO0 Qbte Qas QT Qgp Qee Qap QgV QJ Qab QN QbgU Qbtw QbF.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QbFQ Qa2 QmV Qdkq Qeel Qeem.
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
Import QT Qgp Qee Qap QJ Qab QN Qa2 Qlk Qa7.
Import alignment.
Import SourceSemantics Parameters.
Import QbtU QbtY QcYx QcYz Qi4 QcYy QcZ0 QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QbuT QRF QcZ1 QcZ2 QcZ6 Qlk QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql5 Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t Qf2 QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH QE7 QgZ Qzk Qee QaQ Qby QEx Qkz QPT Qj5 QR7 Qdx Qkh Qfp QwK Qa7 Qvj Qa2 Qaeg Qarr Qgr QmN Qgk QaH Qa3 QaP Qap.
Import FrameIterationWork.
Import Qbp Qcs Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qaf Qdc.
Import ProtectedGlobal Qav.
Import Qhy QaX QaT Qaj QhI QbY Qat QfS Qa9 Qbe Qgp QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QT QaV QaM Qbu QJ.
Import Qab QN SiteTracker QcLU.
Import QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR Qf2 Ql4 Qdkq Qeel Qeem Qdkp Qeen.
  Definition gen_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "csnap") &&hasc(strlit "frame_open")p|_=>false end.
Definition Ylvv:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "start_child"].
Definition Ylvw f:=negb(in_list Ylvv f).
Example gen_closed:forallb(YaD gen_mark Ylvw)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example start_child_row:exists ps sh,FLOOKUP Yi(strlit "start_child")=Some(ps,(Yh guestFn_start_child,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Theorem Ylvx(s t:S)ex:code s=Yi ->evaluate(YfO,s)=(Some(Exception(strlit "EvmErr")ex),t) ->False.
Proof.
intros C E.
assert(Calm:forall p(u v:S)e,evm_free YeU p=true ->code u=Yi ->evaluate(p,u)=(Some(Exception(strlit "EvmErr")e),v) ->False).
{ intros p u v e Free Cu Run;exact(YjH(p,u)Cu Free _ _ Run e eq_refl). }
destruct(Yd6l true _ _ _ _ _ _ ex E)as(v0&z0&V0&E0&_).
destruct(Yd6l true _ _ _ _ _ _ ex E0)as(v1&z1&V1&E1&_).
clear E E0;rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;rewrite fix_clock_evaluate in E1.
lazymatch type of E1 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in E1;assert(Cst:code st=Yi)by exact C;set(st0:=st)in*end.
cbn[evaluate_body extra.OPT_MMAP]in E1.
destruct(lookup_code(code st0)(strlit "frame_prologue")[])as[[pb[ls0 rt0]]|]eqn:Look in E1;[|discriminate E1].
destruct(clock _=?0)in E1;[discriminate E1|];rewrite fix_clock_evaluate in E1.
destruct(evaluate(pb,set_locals ls0(dec_clock st0)))as[r z]eqn:Run in E1.
assert(Cz:forall w:S,Yx w=Yx w ->code z=Yi)by(intros _ _;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cst)).
specialize(Cz s eq_refl).
destruct r as[[]|];repeat match type of E1 with context[match evaluate ?a with _=>_ end]=>fail 1|context[match FLOOKUP ?m ?k with _=>_ end]=>destruct(FLOOKUP m k)in E1 end;repeat match type of E1 with context[if ?b then _ else _]=>destruct b eqn:? in E1 end;try discriminate E1;lazymatch type of E1 with|evaluate(?p,?u)=_=>exact(Calm p u _ _ ltac:(vm_compute;reflexivity)Cz E1) |_=>idtac end.
2,3:lazymatch goal with H:bool_decide(?x= ?y) =false|- _=>assert(Tag:x=y)by(unfold YdZ in E1;congruence);apply(proj2(bool_decide_spec _))in Tag;congruence end.
lazymatch type of E1 with context[match evaluate(?p,?u)with _=>_ end]=>assert(Fp:evm_free YeU p=true)by(vm_compute;reflexivity);destruct(evaluate(p,u))as[[o|]w]eqn:Hand;assert(Cu:code u=Yi)by exact Cz; [injection E1 as ->_;exact(Calm p u _ _ Fp Cu Hand)|pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hand)Cu)as Cw]end.
lazymatch type of E1 with evaluate(?p,?u)=_=>assert(Ft:evm_free YeU p=true)by(vm_compute;reflexivity);exact(Calm p u _ _ Ft Cw E1)end.
Qed.
Lemma Ylvy(o:option(result 64)):Yah o ->raised o ->exists ex,o=Some(Exception(strlit "EvmErr")ex).
Proof. destruct o as[[| | | |v|tg v|ev]|];cbn;intros A B;try contradiction;subst;eexists;reflexivity. Qed.
Theorem Ylvz(s t:S)r:code s=Yi ->checked(Yh guestFn_start_child)s ->evaluate(Yh guestFn_start_child,s)=(r,t) ->Yah r ->~raised r.
Proof.
intros C Check Run Flow Bad.
destruct(YlUa[strlit "frame_start"](Yh guestFn_start_child)s C ltac:(vm_compute;reflexivity)Check)as(f&c0&x&args&b0&ls&rt&N&L&Here&En&In).
apply one_name in N;subst f.
pose proof(YN _ _ C _ _(Y8 _ _ _ _ L))as Cx.
assert(b0=YfO)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En);reflexivity).
destruct(evaluate(YfO,set_locals ls(dec_clock x)))as[o m]eqn:Body.
destruct(YlUZ(strlit "frame_start")(Yh guestFn_start_child)ltac:(vm_compute;reflexivity)s t x m c0 args YfO ls rt o r L Here En Body Run)as(Fo&_&Up).
{ destruct r;[exact Flow|exact Logic.I]. }
destruct(Ylvy o Fo(Up Bad))as(ex& ->);exact(Ylvx(set_locals ls(dec_clock x))m ex Cx Body).
Qed.
Example generic_ends:ends_with(strlit "start_child")Ybn=true.
Proof. vm_compute;reflexivity. Qed.
End Qeeo.
Module Qeep.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qaq SiteTracker QN QT.
Open Scope N_scope.
Import SiteTracker Qkm Qaq QJ.
Import Qdkp.
Local Opaque evaluate Yi.
  Fixpoint yields f(w:word 64)(p:prog 64):bool:=negb(hasc f p) ||match p with|Seq a b=>(negb(hasc f a) &&yields f w b) ||match a,b with panLang.Call(Some(None,None))_ _,panLang.Return(Const c)=>bool_decide(c=w)|_,_=>false end|If _ a b=>yields f w a&&yields f w b|Dec _ _ _ q=>yields f w q|DecCall _ _ g _ q=>negb(bool_decide(g=f)) &&yields f w q|_=>false end.
Lemma Ylw0 {F}g l(s t:state 64 F)v:evaluate(panLang.Call(Some(None,None))g l,s)=(Some(panSem.Return v),t) ->False.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with|context[match extra.OPT_MMAP ?a ?b with _=>_ end]=>destruct(extra.OPT_MMAP a b)in E;try discriminate E|context[match lookup_code ?a ?b ?c with _=>_ end]=>destruct(lookup_code a b c)as[[?[? ?]]|]in E;try discriminate E|context[if ?b then _ else _]=>destruct b in E;try discriminate E|context[match fix_clock ?a ?b with _=>_ end]=>rewrite fix_clock_evaluate in E|context[match evaluate ?a with _=>_ end]=>destruct(evaluate a)as[[[]|]?]in E;try discriminate E end.
Qed.
Theorem Ylw1 f w p:yields f w p=true ->forall {F}(s t x:state 64 F)c args v,lreach p s c x ->YJ c f args ->evaluate(p,s)=(Some(panSem.Return v),t) ->v=ValWord w.
Proof.
induction p;intros Ok F sa ta xa ca aa rv L Here E; (cbn[yields]in Ok;lazymatch type of L with lreach ?q _ _ _=>destruct(hasc f q)eqn:Has end;[cbn[negb orb]in Ok|exfalso;exact(Yfj _ _ _ _ _ _ L Here Has)]);try discriminate Ok;destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(q&u&Step&In)];try contradiction Here.
- inversion Step;subst;clear Step.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
lazymatch goal with V:eval ?z _=Some ?v|- _=>rewrite V in E end.
rewrite(proj2(bool_decide_spec _))in E by(symmetry;reflexivity||reflexivity).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as -> <-.
exact(IHp Ok _ _ _ _ _ _ _ In Here Run).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
apply orb_true_iff in Ok as[Ok|Ok].
+apply andb_true_iff in Ok as[O1 O2];apply negb_true_iff in O1;inversion Step;subst;[no_such|].
lazymatch goal with V:evaluate(_,_)=(None,_) |- _=>rewrite V in E end.
exact(IHp2 O2 _ _ _ _ _ _ _ In Here E).
+destruct p1;try discriminate Ok.
lazymatch type of Ok with context[match ?o with _=>_ end]=>destruct o as[[[?|][?|]]|];try discriminate Ok end.
destruct p2;try discriminate Ok.
lazymatch type of Ok with context[match ?o with _=>_ end]=>destruct o;try discriminate Ok end.
apply bool_decide_spec in Ok;subst.
lazymatch type of E with context[evaluate(panLang.Call ?c ?g ?l,?z)]=>destruct(evaluate(panLang.Call c g l,z))as[[r1|]t1]eqn:Run end.
*injection E as -> <-;exfalso;exact(Ylw0 _ _ _ _ _ Run).
*rewrite evaluate_eqn in E;cbn in E;repeat(destruct(_<=? _)in E;try discriminate E);injection E as<- _;reflexivity.
- apply andb_true_iff in Ok as[O1 O2].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
inversion Step;subst;lazymatch goal with V:eval ?s1 _=Some _|- _=>rewrite V in E end.
cbv beta iota delta[ValWord]in E;destruct(negb _);[exact(IHp1 O1 _ _ _ _ _ _ _ In Here E)|exact(IHp2 O2 _ _ _ _ _ _ _ In Here E)].
- cbn[YJ]in Here;destruct Here as[-> ->];rewrite(proj2(bool_decide_spec _)eq_refl)in Ok;discriminate Ok.
- apply andb_true_iff in Ok as[_ Ok];inversion Step;subst;clear Step.
lazymatch goal with B1:evaluate(_,_)=(Some(panSem.Return ?v),_),En1:entry_call _ ?g _ _ _ _|- _=>destruct En1 as(vs&Args&Look&Tick);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look in E;rewrite ?fix_clock_evaluate in E;rewrite(proj2(N.eqb_neq _ _)Tick)in E;rewrite B1 in E end.
cbn in E;rewrite ?(proj2(bool_decide_spec _)eq_refl)in E.
repeat(destruct(bool_decide _)in E;[|discriminate E]).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as -> <-.
exact(IHp Ok _ _ _ _ _ _ _ In Here Run).
Qed.
End Qeep.
Module Qeeq.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QaV QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QU QHw QC1 QHr QJj Qb1 Qap Qah QQ Qac Qw7 Qai QJ Qab Qzi QY QN QG QD3 QFj QH8 Qca QcK Qxd QCp Qaf QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi Qar QbF.
Import QJu QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qaf QJ QN.
Import QAM Qa2i Qaci.
Local Opaque evaluate Yi guestAst.
Import QdbW QjF QaV Qaci.
Local Opaque evaluate Yi guestAst.
Import QdbX QbgU QbgV Qdl.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QT Qca Qil Qap QnN QQ QbF Qac Qai QmV Qaf QJ Qab QY QN QG.
Import QdbY Qdbd Qdkp QdbW QdbX SiteTracker QaM QaV Qa2 Qge Qa2i.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdkq QAM Qkm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QNA Q9A QO0 Qbte Qbth Qas QT QU Qgp Qb1 Qee Qap Qah QQ Qac Qai QgV QJ Qab QY QN QG Qge Qar QbgU Qbtw QbF.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QbFQ Qa2 QmV Qdkq Qeel Qeem.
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
Import QT QU Qgp Qb1 Qee Qap Qq8 QJ Qab QN Qa2 Qge Qlk Qar Qa7 QIw.
Import alignment.
Import SourceSemantics Parameters.
Import QNA QbtU QbtY QcYx QcYz Qi4 QcYy QcZ0 Qq8 QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbti Qbu1 Qbtw QbgS Qbth QcOJ QgV QcZ7 QbuT QRF QcZ1 QcZ2 QcZ6 Qlk QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql5 Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH QE7 QgZ Qzk Qee QaQ Qby QEx Qkz QPT Qj5 QR7 Qvr Qdx Qkh Qfp QwK Qa7 Qvj Qb1 Qa2 Qaeg Qarr Qgr QmN Qgk QaH Qa3 QaP Qap.
Import FrameIterationWork.
Import Qbp Qcs Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qaf Qdc.
Import ProtectedGlobal.
Import Qhy QaX QaT QU QhI Qar QbY Qat QfS Qa9 Qbe Qgp Qge QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QT QaV QaM QQ Qbu Qac Qai QJ.
Import Qab QY QN SiteTracker QcLU.
Import Qah QG QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR Qdkq Qeel Qeem Qdkp Qeen Qeeo Qeep.
  Theorem Ylw2(g t:S)r:code g=Yi ->checked Ybn g ->evaluate(Ybn,g)=(r,t) ->Yah r ->r=Some(panSem.Return(ValWord(n2w 1))).
Proof.
intros Cg Check Run Flow.
destruct(YlUa[strlit "start_child"]Ybn g Cg ltac:(vm_compute;reflexivity)Check)as(f&c0&x&args&b0&ls&rt&N&L&Here&En&In).
apply one_name in N;subst f.
pose proof(YN _ _ Cg _ _(Y8 _ _ _ _ L))as Cx.
assert(b0=Yh guestFn_start_child)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En);reflexivity).
destruct(evaluate(Yh guestFn_start_child,set_locals ls(dec_clock x)))as[o m1]eqn:Body.
destruct(YlUZ(strlit "start_child")Ybn generic_ends g t x m1 c0 args _ ls rt o r L Here En Body Run)as(Fo&_&Up).
{ destruct r;[exact Flow|exact Logic.I]. }
assert(Ci:checked(Yh guestFn_start_child)(set_locals ls(dec_clock x)))by exact In.
assert(Calm:~raised r)by(intros Bad;exact(Ylvz(set_locals ls(dec_clock x))m1 o Cx Ci Body Fo(Up Bad))).
destruct r as[[| | | |v|tg v|ev0]|];cbn in Flow,Calm;try contradiction.
rewrite(Ylw1(strlit "start_child")(n2w 1)Ybn ltac:(vm_compute;reflexivity)g t x c0 args v L Here Run);reflexivity.
Qed.
Theorem Ylw3 input ctxt s0 k lower(a g t:S)ev rec gas r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn g ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->YaE g ev rec ->Yeu a g ev rec ->YdU g ev ->Ya g(strlit "gas")gas ->spendable g ev+w2n gas+2<=spendable a ev -> (Ymc g \/forall u0 m,transfer_arguments g u0 m ->reached Ybn g(Yh guestFn_start_child)u0 ->globals u0=globals g|+ (strlit "scratch_ptr",ValWord m) ->(forall q,w2n q<scratchStart ->memory u0 q=memory g q) ->Ygio u0 m) ->checked Ybn g ->evaluate(Ybn,g)=(r,t) ->Yah r ->r=Some(panSem.Return(ValWord(n2w 1))) /\drained a t ev rec.
Proof.
intros D start U P Site Time Fr Gap Stack Obs Align Arg Credit Mode Check Run Flow.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ga:YZ g).
{ refine(YwF input ctxt s0 k lower g D U P Site _);pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(YlUa[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)Check)as(f&c0&x&args&b0&ls&rt&N&L&Here&En&In).
apply one_name in N;subst f.
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(YN _ _(proj1 M)_ _ Rx)as Cx.
assert(b0=Yh guestFn_start_child)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En);reflexivity).
destruct(evaluate(Yh guestFn_start_child,set_locals ls(dec_clock x)))as[o m1]eqn:Body.
destruct(YlUZ(strlit "start_child")Ybn generic_ends g t x m1 c0 args _ ls rt o r L Here En Body Run)as(Fo&_&Up).
{ destruct r;[exact Flow|exact Logic.I]. }
pose proof(Ylw2 g t r(proj1 M)Check Run Flow)as One.
split;[exact One|subst r].
destruct(Yh9X a g t ev rec gas(proj1 M)Fr Gap Ga Stack Obs Align Arg Credit Run)as(u0&fin&value&m&fp&bank&At&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor0&Fits&Below&Gas&Bank&Quiet&Transfer&Globals&Old&Seen&Al&Paid).
destruct(YRx(strlit "start_child")(Yh guestFn_start_child)gen_mark Ylvw gen_closed eq_refl eq_refl start_child_row Ybn g u0 x c0 args _ ls rt ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)(proj1 M)At L Here En)as(_&Eq).
rewrite<-Eq in In.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Reach.
assert(EndTime:lower<=clock fin)by exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At Run Child)).
pose proof(evaluate_clock _ _ _ _ Child)as Tick.
pose proof(Yh9a input ctxt s0 k lower u0 D U P Reach ltac:(lia))as G0.
change(drained a(Yj t)ev rec);rewrite Same.
refine(Ylvu input ctxt s0 k a u0 fin value ev rec m fp bank gas D M0 Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank _ Seen Al Paid In).
destruct Mode as[Q|Rows];[left;exact(Quiet Q)|right].
split;[exact(Rows u0 m Transfer At Globals Old)|exists lower;exact(conj U(conj P EndTime))].
Qed.
End Qeeq.
Module Qeer.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaV QJ Qaq SiteTracker QN QT.
Open Scope N_scope.
Import SiteTracker Qkm QaV Qaq QJ.
Import Qdkp.
Local Opaque evaluate Yi.
Import QaM Qab QU QGj.
    Fixpoint cut_at(mark:prog 64->bool)f(p:prog 64):option(prog 64):=if mark p then Some p else match p with|Dec _ _ _ q=>cut_at mark f q|Seq a b=>if hasc f a then None else cut_at mark f b|DecCall _ _ g _ q=>if bool_decide(g=f)then None else cut_at mark f q|_=>None end.
Theorem Ylw4 mark f p T:cut_at mark f p=Some T ->forall {F}(s x:state 64 F)c args,lreach p s c x ->YJ c f args ->exists u,caller_path mark T u p s/\lreach T u c x.
Proof.
induction p;intros Cut F sa xa ca aa L Here;cbn[cut_at]in Cut;match type of Cut with context[mark ?q]=>destruct(mark q)eqn:Mk end;try(injection Cut as<-;exists sa;split;[exact(at_mark _ _ _ Mk)|exact L]);try discriminate Cut;destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(q&u&Step&In)];try contradiction Here.
- inversion Step;subst;destruct(IHp Cut _ _ _ _ _ In Here)as(w&P&W);exists w;split;[|exact W].
eapply after_dec;eauto.
- destruct(hasc f p1)eqn:H1;[discriminate Cut|];inversion Step;subst;[no_such|].
destruct(IHp2 Cut _ _ _ _ _ In Here)as(w&P&W);exists w;split;[|exact W].
eapply Yxi;eauto.
- cbn[YJ]in Here;destruct Here as[-> ->];rewrite(proj2(bool_decide_spec _)eq_refl)in Cut;discriminate Cut.
- destruct(bool_decide _)in Cut;[discriminate Cut|];inversion Step;subst.
destruct(IHp Cut _ _ _ _ _ In Here)as(w&P&W);exists w;split;[|exact W].
eapply after_bind;eauto.
Qed.
  Fixpoint quits f(p:prog 64):bool:=match p with|DecCall _ _ g _ q=>negb(bool_decide(g=f)) &&quits f q|panLang.Call(Some(Some _,None))_ _=>true|_=>false end.
Theorem Ylw5 f p:quits f p=true ->forall {F}(s t x m:state 64 F)c args b ls rt v r,lreach p s c x ->YJ c f args ->entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),m) ->evaluate(p,s)=(r,t) ->r=None \/r=Some Error.
Proof.
induction p;intros Ok F sa ta xa ma ca aa b0 ls0 rt0 rv ro L Here En Body E;cbn[quits]in Ok;try discriminate Ok.
- match goal with|-_=>idtac end.
destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(q&u&Step&In)].
2:{ lazymatch type of Ok with context[match ?o with _=>_ end]=>destruct o as[[[?|][?|]]|];try discriminate Ok end;inversion Step. }
lazymatch type of Ok with context[match ?o with _=>_ end]=>destruct o as[[[?|][?|]]|];try discriminate Ok end.
cbn[YJ]in Here;destruct Here as[-> ->].
destruct En as(vs&Args&Look&Tick);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look in E;rewrite ?fix_clock_evaluate in E.
rewrite(proj2(N.eqb_neq _ _)Tick),Body in E.
repeat match type of E with context[if ?b then _ else _]=>destruct b in E|context[match ?b with pair _ _=>_ end]=>destruct b in E end;injection E as<- _;auto.
- apply andb_true_iff in Ok as[Ne Ok];destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(q&u&Step&In)].
{ cbn[YJ]in Here;destruct Here as[-> ->];rewrite(proj2(bool_decide_spec _)eq_refl)in Ne;discriminate Ne. }
inversion Step;subst;clear Step.
lazymatch goal with B1:evaluate(_,_)=(Some(panSem.Return ?v),_),En1:entry_call sa ?g _ _ _ _|- _=>destruct En1 as(vs&Args&Look&Tick);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look in E;rewrite ?fix_clock_evaluate in E;rewrite(proj2(N.eqb_neq _ _)Tick)in E;rewrite B1 in E end.
cbn in E;rewrite ?(proj2(bool_decide_spec _)eq_refl)in E.
repeat(destruct(bool_decide _)in E;[|injection E as<- _;auto]).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- _.
exact(IHp Ok _ _ _ _ _ _ _ _ _ _ _ _ In Here En Body Run).
Qed.
Lemma Ylw6 {F}(s t:state 64 F)r:Ya s(strlit "started")(n2w 1) ->evaluate(after_started,s)=(r,t) ->Yj t=Yj s/\exists v,r=Some(panSem.Return v).
Proof.
intros W E;unfold after_started in E;unfold Ya in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(If ?g ?a ?b,s)]=>assert(G:eval s g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite W;reflexivity);rewrite(evaluate_eqn(If g a b))in E;cbn[evaluate_body]in E;rewrite G in E end.
cbv beta iota delta[ValWord]in E;rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn in E;repeat(destruct(_<=? _)in E);injection E as<- <-;split;try reflexivity;eexists;reflexivity.
Qed.
Theorem Ylw7 {F}k sh f args q(s t m:state 64 F)b ls rt r o:entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(o,m) ->evaluate(DecCall k sh f args q,s)=(r,t) ->Yah r ->Yah o/\ forall v,o=Some(panSem.Return v) ->exists u,evaluate(q,set_var k v(set_locals(locals s)m))=(r,u) /\Yj t=Yj u.
Proof.
intros(vs&Args&Look&Tick)Body E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look in E;rewrite ?fix_clock_evaluate in E.
rewrite(proj2(N.eqb_neq _ _)Tick),Body in E.
destruct o as[[| | | |v|tg v|ev]|];try(injection E as<- _;contradiction Flow).
- split;[exact Logic.I|intros v' Eq;injection Eq as<-].
cbn in E;rewrite ?(proj2(bool_decide_spec _)eq_refl)in E.
repeat(destruct(bool_decide _)in E;[|injection E as<- _;contradiction Flow]).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- <-;exists t1;split;reflexivity.
- injection E as<- _;split;[exact Flow|discriminate].
Qed.
Theorem Ylw8 f p:quits f p=true ->forall {F}(s t x m:state 64 F)c args b ls rt o r,lreach p s c x ->YJ c f args ->entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,m) ->evaluate(p,s)=(r,t) ->r=None \/Yah r ->Yah o.
Proof.
induction p;intros Ok F sa ta xa ma ca aa b0 ls0 rt0 oo ro L Here En Body E Flow;cbn[quits]in Ok;try discriminate Ok.
- destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(q&u&Step&In)].
2:{ lazymatch type of Ok with context[match ?o with _=>_ end]=>destruct o as[[[?|][?|]]|];try discriminate Ok end;inversion Step. }
lazymatch type of Ok with context[match ?o with _=>_ end]=>destruct o as[[[?|][?|]]|];try discriminate Ok end.
cbn[YJ]in Here;destruct Here as[-> ->].
destruct En as(vs&Args&Look&Tick);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look in E;rewrite ?fix_clock_evaluate in E.
rewrite(proj2(N.eqb_neq _ _)Tick),Body in E.
destruct oo as[[| | | |v|tg v|ev]|];try exact Logic.I;injection E as<- _;destruct Flow as[Bad|Flow];try discriminate Bad;try exact Flow.
- apply andb_true_iff in Ok as[Ne Ok];destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(q&u&Step&In)].
{ cbn[YJ]in Here;destruct Here as[-> ->];rewrite(proj2(bool_decide_spec _)eq_refl)in Ne;discriminate Ne. }
inversion Step;subst;clear Step.
lazymatch goal with B1:evaluate(_,_)=(Some(panSem.Return ?v),_),En1:entry_call sa ?g _ _ _ _|- _=>destruct En1 as(vs&Args&Look&Tick);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look in E;rewrite ?fix_clock_evaluate in E;rewrite(proj2(N.eqb_neq _ _)Tick)in E;rewrite B1 in E end.
cbn in E;rewrite ?(proj2(bool_decide_spec _)eq_refl)in E.
repeat(destruct(bool_decide _)in E;[|injection E as<- _;destruct Flow as[Bad|Flow];[discriminate Bad|contradiction Flow]]).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- _.
exact(IHp Ok _ _ _ _ _ _ _ _ _ _ _ _ In Here En Body Run Flow).
Qed.
End Qeer.
Module Qees.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbtI QbtE QbtQ QbtS QbtB QbtT QZ QT QU Qgp Qb1 Qee Qap Qft Qxa QUX QaY QaM QQ Qbc Qac QbeT Qq8 QJ QlI Qa54 QY QN QG Qa2 Qge QH3 Qlk QTd.
Open Scope N_scope.
Import ListNotations.
Import QbtU QbtY QcYx QcYz QH3 Qbs9 QoL Qi4 QcYy QcZ0 QEt QGj QjM Qq8 QlI QrQ QbgK QkC QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QbtB QbuT Qji QcZ1 QcZ2 QcZ6 Qlk QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq Ql5 QfY QoP Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QbtI QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qft QE7 QgZ Qzk Qee QaQ Qby QEx Qkz QPT Qj5 QR7 Qvr Qdx Qkh Qfp QwK Qa7 Qvj Qb1 Qa2 Qaeg Qarr Qgr QmN Qgk QaH Qa3 QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qdc.
Import ProtectedGlobal Qav QaY.
Import QgW Qhy QaX QaT QU QhI Qar QbY Qat QfS Qa9 Qbe Qgp Qge QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QZ QT QaF QbD QaV QaM QQ Qbu Qac Qai Qaq QJ.
Import Qab QY QN SiteTracker QcLU.
Import Qah QG QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR.
Import Qkm QdbW QJu Qf1 QhE Qab QaM SiteTracker QGj Qdkq Qeel Qeem Qdkp Qeen Qeeo Qeeq Qeer.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem Ylw9(start a h site:S)op ev rec gas:let body:=Yh(Yax op)in(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev -> (forall x,caller_path Yu8(request_site(YQW body))x body h ->Ynn a ev rec x/\spendable x ev+2<=spendable a ev) ->caller_path YgI(Y8U body)site body h ->eval site YJO=Some(ValWord gas) ->YaE site ev rec/\Yeu a site ev rec/\YdU site ev/\ spendable site ev+w2n gas+2<=spendable a ev.
Proof.
intros body Kind M At Fr Gap Before Path Field.
assert(Cut:prefix_target(fun p=>YgI p||Yu8 p) []body=Some(request_site(YQW body)))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ Path Cut eq_refl)as(x&Early&After).
destruct(Before x Early)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Visit))as Mx.
destruct(Yh96 _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Same).
pose proof(reached_trans _ _ _ _ _ _ Visit Step)as Local.
pose proof(reached_trans _ _ _ _ _ _ At Local)as All.
pose proof(YKh a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(Yh99 u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Field)as(rest&More&R&Vr&Debit).
assert(Shape:YPn body=Seq(discard "extend_memory"[Y6g])(Ygdn op))by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y42 _ _ _ _ _ _ More eq_refl)as(z&Call&Tail).
destruct(Yh93 start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))Fr Gap Vr Call)as(Mz&Vz&Drop).
destruct(Yh94 op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack&Obs) &_) &Len) &Final).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybw,Yl;now rewrite(f_equal fst Same:memory u=memory x)).
refine(conj Stack(conj Obs(conj Len _)));lia.
Qed.
Lemma Ykkf op:op=244 \/op=250 ->let body:=Yh(Yax op)in excludes_site pair_mark(fun f=>named[strlit "generic_call"]f||apart f)body=true/\ cut_at YgI(strlit "generic_call")body=Some(Y8U body) /\ Y8U body=DecCall(strlit "started")One(strlit "generic_call")(fst(Yls body))after_started.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Theorem YlwA input ctxt s0 k sys lower(s h:S)op t r ev rec:let f0:=Yax op in let body:=Yh f0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(body,h)=(r,t) ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidd h f0 ev rec ->YdU s ev ->Qdkq.checked body h ->Yah r ->drained s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Op H Run Buf Arena Mx Fr Gap St W Len Check Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Fees:forall x,caller_path Yu8(request_site(YQW body))x body h ->Ynn s ev rec x/\spendable x ev+2<=spendable s ev).
{ intros x Path;destruct(Yidh s h op ev rec x Op H Buf Arena Mx Fr Gap St W Len Path)as(V&Q);split;[exact V|lia]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Top.
pose proof(proj1(path_mapped _ _ _ _ M Top))as Ch.
destruct(Ykkf op Op)as(Ex&Cut&Sh).
change(cut_at YgI(strlit "generic_call")body=Some(Y8U body))in Cut.
change(Y8U body=DecCall(strlit "started")One(strlit "generic_call")(fst(Yls body))after_started)in Sh.
destruct(YlUa[strlit "generic_call"]body h Ch Ex Check)as(f&c0&x&args&b0&ls&rt&N&L&Here&En&In).
apply one_name in N;subst f.
destruct(Ylw4 _ _ _ _ Cut h x c0 args L Here)as(site&Path&Walk).
assert(At:c0=Y8U body/\x=site).
{ destruct(lreach_first _ _ _ _ Walk)as[(-> & ->)|(q&u&Step&Rest)];[split;reflexivity|exfalso].
rewrite Sh in Step;inversion Step;subst;refine(Yfj _ _ _ _ _ _ Rest Here _);vm_compute;reflexivity. }
destruct At as(-> & ->).
pose proof(Y8 _ _ _ _ L)as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Top Site))as Ms.
assert(b0=Ybn)as ->by(rewrite(Qca.entry_body site _ _ _ _ _(proj1 Ms)En);reflexivity).
assert(args=fst(Yls body))as ->by(rewrite Sh in Here;cbn[YJ]in Here;destruct Here as[_ E];congruence).
destruct(evaluate(Y8U body,site))as[r1 last]eqn:Bind.
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<- <-.
rewrite Sh in Bind.
set(en:=set_locals ls(dec_clock site))in*.
destruct(evaluate(Ybn,en))as[o mid]eqn:Gen.
destruct(Ylw7 _ _ _ _ _ _ _ _ _ _ _ _ _ En Gen Bind Flow)as(Fo&Next).
assert(Hen:reached body h Ybn en)by(pose proof Site as Q0;rewrite Sh in Q0;eapply reached_child;[exact Q0|eapply bound_run;exact En]).
pose proof(reached_trans _ _ _ _ _ _ Hit Hen)as A1.
pose proof(reached_trans _ _ _ _ _ _ Sys A1)as A2.
pose proof(Ylw2 en mid o(proj1(path_mapped _ _ _ _ M A2))In Gen Fo)as One.
destruct(Next _ One)as(w&Rest&Frame).
lazymatch type of Rest with evaluate(_,?z)=_=>assert(Wz:Ya z(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(Ylw6 _ _ _ Wz Rest)as(Still&_).
pose proof En as(vs&Args&Look&_);rewrite(proj1 Ms)in Look.
assert(First:List.nth_error(fst(Yls body))0=Some YJO)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
destruct(Yh8O site _ _ _ _ _ First Args Look)as(gas&Arg&Gas).
destruct(Ylw9 start s h site op ev rec gas Op M Top Fr Gap Fees Path Arg)as(Stack&Obs&Al&Credit).
assert(Q:Ymc en).
{ assert(Actual:fst(Yls body)=fst(Yls(YpE op)))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
rewrite Actual in Args;pose proof(YdEI op site vs _ ls rt Op Args Look)as T;destruct T as(tr&addr&a0&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c,d,e;auto 6. }
assert(EndTime:lower<=clock mid).
{ destruct(evaluate(main,sys))as[ret fin]eqn:Whole;cbn[snd]in Time.
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ A1 Whole Gen)). }
destruct(Ylw3 input ctxt s0 k lower s en mid ev rec gas o D U P A2 EndTime Fr Gap(YeG site en ev rec eq_refl Stack)Obs Al Gas Credit(or_introl Q)In Gen Fo)as(_&Out).
change(drained s(Yj t)ev rec).
assert(End:Yj t=Yj mid)by(rewrite Exit,Frame,Still;reflexivity).
rewrite End;exact Out.
Qed.
End Qees.
Module Qeet.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QaV QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QHw QC1 QHr QJj Qb1 QaF Qap Qah QQ Qac Qw7 Qai QJ Qab Qzi QY QN QG Qoj QD3 QFj QH8 Qca QcK Qxd QCp Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi Qar QbF.
Import QJu Qf1 QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN QAM Qa2i QdbW QjF QaV Qaci QdbX QbgU QbgV Qdl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QZ QT Qca Qil Qap QnN QQ QbF Qac Qai QmV QJ Qab QY QN QG.
Import QdbY Qdbd Qdko Qdkp QdbW QdbX SiteTracker QaM QaV Qa2 Qge Qa2i.
Import Qdkq Qav QAM Qkm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QO0 Qbte Qas QZ QT Qgp Qb1 Qee Qap Qft QbD Qah QQ Qac Qai QgV QJ Qab QY QN QG Qge Qar QbgU Qbtw QbF.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QbFQ Qa2 QmV Qdkq Qeel Qeem.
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
Import QZ QT Qgp Qb1 Qee Qap QJ Qab QN Qa2 Qge Qlk Qar Qa7.
Import alignment.
Import SourceSemantics Parameters.
Import QbtU QbtY QcYx QcYz Qi4 QcYy QcZ0 QGj QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QuM QbuT QzG Qji QFJ QCM QcZ1 QcZ2 QcZ6 Qlk QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql5 QoP Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QbtI QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QCw QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qft QE7 QgZ Qzk Qee QaQ Qby QEx Qkz QPT Qj5 QR7 Qdx Qkh Qfp QwK Qa7 Qvj Qb1 Qa2 Qaeg Qarr Qgr QmN Qgk QaH Qa3 QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qdc.
Import ProtectedGlobal Qav.
Import QgW Qhy QaX QaT QhI QcA Qar QbY Qat QfS Qa9 Qbe Qgp Qge QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QZ QT QaF QbD QaV QaM QQ Qbu Qac Qai Qaq QJ.
Import Qab QY QN SiteTracker QcLU.
Import Qah QG QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR Qdkq Qeel Qeem Qdkp Qeen Qeeo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbtI QbtS QbtT QZ QT Qgp Qb1 Qee Qap Qft QaM QQ Qbc Qac QJ QY QN QG Qa2 Qge Qlk.
Open Scope N_scope.
Import ListNotations.
Import QbtU QbtY QcYx QcYz Qi4 QcYy QcZ0 QGj QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QuM QbuT QzG Qji QFJ QCM QcZ1 QcZ2 QcZ6 Qlk QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql5 QoP Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QbtI QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QCw QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qft QE7 QgZ Qzk Qee QaQ Qby QEx Qkz QPT Qj5 QR7 Qdx Qkh Qfp QwK Qa7 Qvj Qb1 Qa2 Qaeg Qarr Qgr QmN Qgk QaH Qa3 QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qdc.
Import ProtectedGlobal Qav.
Import QgW Qhy QaX QaT QhI QcA Qar QbY Qat QfS Qa9 Qbe Qgp Qge QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QZ QT QaF QbD QaV QaM QQ Qbu Qac Qai Qaq QJ.
Import Qab QY QN SiteTracker QcLU.
Import Qah QG QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR.
Import Qkm QdbW QJu Qf1 QhE Qab QaM SiteTracker QGj Qdkq Qeel Qeem Qdkp Qeen Qeeo Qeeq Qeer.
Import QbuS Qees.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "empty") &&hasc(strlit "start_child")p&&negb(hasc(strlit "account_deployable")p)|_=>false end.
Definition YlwB:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "generic_call"].
Definition call_apart f:=negb(in_list YlwB f).
Example call_closed:forallb(YaD call_mark call_apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example generic_row:exists ps sh,FLOOKUP Yi(strlit "generic_call")=Some(ps,(Yh guestFn_generic_call,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YlwC op:op=241 \/op=242 ->let body:=Yh(Yax op)in excludes_site pair_mark(fun f=>named[strlit "generic_call"]f||apart f)body=true/\ (once(strlit "generic_call")body=true/\excludes_site call_mark(fun g=>named[strlit "generic_call"]g||call_apart g)body=true) /\ exists reject pay,cut_at Yb8(strlit "generic_call")body=Some(Seq(If Yy0 reject pay)after_started) /\ (pay=cc_pay \/pay=Yvi) /\hasc(strlit "generic_call")reject=false/\quits(strlit "generic_call")pay=true.
Proof.
intros[->| ->];(split;[vm_compute;reflexivity|split;[split;vm_compute;reflexivity|]]).
- exists YCZ,Yvi;split;[vm_compute;reflexivity|split;[now right|split;vm_compute;reflexivity]].
- exists YAh,cc_pay;split;[vm_compute;reflexivity|split;[now left|split;vm_compute;reflexivity]].
Qed.
Theorem YlwD input ctxt s0 k sys lower(s h:S)op ev rec t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) -> (op=241 \/op=242) ->Yj h=Yj s ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidm h f0 ev rec -> (forall x node args,YJ node(strlit "get_account")args ->YiVW(YeM op)h x ev rec node(strlit "get_account")args) ->QcOJ.paid_ready h f0 ->YdU s ev ->let body:=Yh f0 in evaluate(body,h)=(r,t) ->Qdkq.checked body h ->Yah r ->drained s t ev rec.
Proof.
intros D start main f0 Sys Hit U P Time Op H Buffer Arena Fr Gap Stack Writers Getter Ready Len body Run Check Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Top.
pose proof(path_mapped _ _ _ _ M Top)as Mh.
destruct(YlwC op Op)as(Ex& (Once&Apart) &reject&pay&Cut&Pay&NoR&Quits).
set(target:=Seq(If Yy0 reject pay)after_started)in*.
change(cut_at Yb8(strlit "generic_call")body=Some target)in Cut.
destruct(YlUa[strlit "generic_call"]body h(proj1 Mh)Ex Check)as(f&c0&x&args&b0&ls&rt&N&L&Here&En&In).
apply one_name in N;subst f.
destruct(Ylw4 _ _ _ _ Cut h x c0 args L Here)as(u&Path&Walk).
pose proof(Y8 _ _ _ _ L)as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Top Site))as Ms.
assert(b0=Ybn)as ->by(rewrite(Qca.entry_body x _ _ _ _ _(proj1 Ms)En);reflexivity).
destruct(evaluate(target,u))as[r1 last]eqn:Bind.
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<- <-.
pose proof(Y8 _ _ _ _(YlUT _ _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mh Ru)as Mu.
  assert(Branch:exists w,eval u Yy0=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=false/\lreach pay u c0 x).
{ destruct(lreach_first _ _ _ _ Walk)as[(-> & ->)|(q&v&Step&Rest)];[contradiction Here|].
inversion Step;subst;[|exfalso;refine(Yfj _ _ _ _ _ _ Rest Here _);vm_compute;reflexivity].
destruct(lreach_first _ _ _ _ Rest)as[(-> & ->)|(q' &v' &Step' &Rest')];[contradiction Here|].
inversion Step';subst;eexists;split;[eassumption|].
destruct(negb _);[exfalso;exact(Yfj _ _ _ _ _ _ Rest' Here NoR)|split;[reflexivity|exact Rest']]. }
destruct Branch as(w&Guard&Zero&In2).
pose proof(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))as Rt.
pose proof(reached_child _ _ _ _ _ _ Rt(branch_run _ _ _ _ _ Guard))as Rp;rewrite Zero in Rp.
set(en:=set_locals ls(dec_clock x))in*.
destruct(evaluate(Ybn,en))as[o mid]eqn:Gen.
destruct(evaluate(pay,u))as[rp m]eqn:Paid.
assert(Test:evaluate(If Yy0 reject pay,u)=(rp,m)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbv beta iota delta[ValWord];rewrite Zero;exact Paid. }
assert(Shape:(rp=None/\evaluate(after_started,m)=(r,last)) \/(rp=r/\m=last)).
{ destruct(seq_split _ _ _ _ _ Bind)as[(m1&T1&T2)|(Ne&T1)];rewrite Test in T1;injection T1 as -> ->;auto. }
assert(Fo:Yah o).
{ refine(Ylw8 _ _ Quits u m x mid c0 args _ ls rt o rp In2 Here En Gen Paid _);destruct Shape as[(-> &_)|(-> &_)];auto. }
assert(Hen:reached body h Ybn en).
{ pose proof(Y8 _ _ _ _ L)as Q0;destruct c0;try contradiction Here;cbn[YJ]in Here;destruct Here as[-> ->];(eapply reached_child;[exact Q0|first[eapply called_run;exact En|eapply bound_run;exact En]]). }
pose proof(reached_trans _ _ _ _ _ _ Hit Hen)as A1.
pose proof(reached_trans _ _ _ _ _ _ Sys A1)as A2.
pose proof(Ylw2 en mid o(proj1(path_mapped _ _ _ _ M A2))In Gen Fo)as One;subst o.
destruct Shape as[(-> &Rest)|(-> & ->)].
2:{ exfalso;destruct(Ylw5 _ _ Quits u last x mid c0 args _ ls rt _ r In2 Here En Gen Paid)as[->| ->];exact Flow. }
destruct(Yidv s h start op ev rec u target Op H Buffer Arena M Top Fr Gap Stack Writers Getter Len Path)as(View&a&b&c&d&gas&Val&Field&Budget).
destruct(YhBL gas pay body h u m Field Pay(proj1 Mu)Rp Paid)as(en0&flag&mid0&R0&Data&Gen0&End0&Flag&Addr&Arg).
destruct(YRx(strlit "generic_call")(Yh guestFn_generic_call)call_mark call_apart call_closed eq_refl eq_refl generic_row body h en0 x c0 args _ ls rt Once Apart(proj1 Mh)R0 L Here En)as(_&Eq).
change(en0=en)in Eq;subst en0;change(Yh guestFn_generic_call)with Ybn in Gen0;rewrite Gen in Gen0;injection Gen0 as<- <-.
destruct(Ylw6 m last r Flag Rest)as(Still&_).
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Mg).
pose proof(Y3o _ _ _ _ _ _ Exec Hen Mg(eq_trans Data(eq_sym Mg))Addr(Ready pre u target Exec Path Mg))as Rows.
pose proof(YKh s u en ev rec Data View)as(((StackEn&Obs) &_&Ga) &Align).
assert(Eqs:spendable en ev=spendable u ev)by(unfold spendable,Ybw,Yl;rewrite(f_equal fst Data:memory en=memory u);reflexivity).
assert(EndTime:lower<=clock mid).
{ destruct(evaluate(main,sys))as[ret fin]eqn:Whole;cbn[snd]in Time.
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ A1 Whole Gen)). }
destruct(Ylw3 input ctxt s0 k lower s en mid ev rec gas _ D U P A2 EndTime Fr Gap StackEn Obs Align Arg ltac:(lia) (or_intror(fun u0 m0 Tr At Gl Old=>YhA2 en u0 m0 Ga At Tr Gl Old Rows))In Gen Fo)as(_&Out).
change(drained s(Yj t)ev rec).
assert(End:Yj t=Yj mid)by(rewrite Exit,Still,End0;reflexivity).
rewrite End;exact Out.
Qed.
End Qeet.
Module Qeeu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q3c QAQ Qji QT QU Q0m QFJ QCM QaM QJ Qab QN QoD.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QaV QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QU QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QN QD3 QFj QH8 Qca QcK Qxd QCp Qaf Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QJC QJu QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qaf Qaq QJ QN QAM Qa2i QdbW QjF QaV Qaci QdbX QbgU QbgV Qdl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QT Qca Qil Qap QnN QbF QmV Qaf QJ Qab QN.
Import QdbY Qdbd Qdko Qdkp QdbW QdbX SiteTracker QaM QaV Qa2 Qa2i.
Import Qdkq QJC QAM Qkm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QO0 Qbte Qas QT QU Qgp Qee Qap Qft QgV QJ Qab QN QbgU Qbtw QbF.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QbFQ Qa2 QmV Qdkq Qeel Qeem.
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
Import QT QU Qgp Qee Qap QJ Qab QN Qa2 Qlk Qa7.
Import alignment.
Import SourceSemantics Parameters.
Import QbtU QbtY QcYx QcYz Qi4 QcYy QcZ0 QAQ QGj QlI QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 Q3c QbuT QzG Qji QFJ QCM QcZ1 QcZ2 QcZ6 Qlk QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql5 QoP Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QCw QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qft QE7 QgZ Qzk Qee QaQ Qby QEx Qkz QPT Qj5 QR7 Qdx Qkh Qfp QwK Qa7 Qvj Qa2 Qaeg Qarr Qgr QmN Qgk QaH Qa3 QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qaf Qdc.
Import ProtectedGlobal.
Import Qhy QaX QaT QU QhI QbY Qat QfS Qa9 Qbe Qgp QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QT QaV QaM Qbu Qaq QJ.
Import Qab QN SiteTracker QcLU.
Import QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR Qdkq Qeel Qeem Qdkp Qeen Qeeo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbtS QbtT QT QU Qgp Qee Qap Qft QaM Qbc QJ QlI QN Qa2 Qlk.
Open Scope N_scope.
Import ListNotations.
Import QbtU QbtY QcYx QcYz Qi4 QcYy QcZ0 QAQ QGj QlI QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 Q3c QbuT QzG Qji QFJ QCM QcZ1 QcZ2 QcZ6 Qlk QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql5 QoP Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QCw QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qft QE7 QgZ Qzk Qee QaQ Qby QEx Qkz QPT Qj5 QR7 Qdx Qkh Qfp QwK Qa7 Qvj Qa2 Qaeg Qarr Qgr QmN Qgk QaH Qa3 QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qaf Qdc.
Import ProtectedGlobal.
Import Qhy QaX QaT QU QhI QbY Qat QfS Qa9 Qbe Qgp QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QT QaV QaM Qbu Qaq QJ.
Import Qab QN SiteTracker QcLU.
Import QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR.
Import Qkm QdbW QJC QJu QhE Qab QaM SiteTracker QGj Qdkq Qeel Qeem Qdkp Qeen Qeeo Qeeq Qeer.
Import Qees Qeet.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YlwE {F} pay(start:state 64 F)root(u m:state 64 F): (pay=cc_pay \/pay=Yvi) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\FLOOKUP(locals m)(strlit "started")=Some flag.
Proof.
intros Pay C R Run.
assert(Sh:Yfz1 pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(Yfz0 _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& -> &Slots1).
rewrite E2 in R1,Run1;destruct(Yfz0 _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& -> &Slots2).
rewrite E3 in R2,Run2;destruct(Yfz0 _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& -> &Slots3).
rewrite E4 in R3,Run3;destruct(Yfz0 _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& -> &Slots4).
rewrite E5 in R4,Run4.
destruct(YdhJ _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply Yap8 in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[exact Body|].
rewrite !YfY3 by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
Lemma YlwF op(h t:S)r:(op=244 \/op=250) ->let body:=Yh(Yax op)in code h=Yi ->Qdkq.checked body h ->evaluate(body,h)=(r,t) ->Yah r ->exists v,r=Some(panSem.Return v).
Proof.
intros Op body Ch Check Run Flow.
destruct(Ykkf op Op)as(Ex&Cut&Sh).
change(cut_at YgI(strlit "generic_call")body=Some(Y8U body))in Cut.
change(Y8U body=DecCall(strlit "started")One(strlit "generic_call")(fst(Yls body))after_started)in Sh.
destruct(YlUa[strlit "generic_call"]body h Ch Ex Check)as(f&c0&x&args&b0&ls&rt&N&L&Here&En&In).
apply one_name in N;subst f.
destruct(Ylw4 _ _ _ _ Cut h x c0 args L Here)as(site&Path&Walk).
assert(At:c0=Y8U body/\x=site).
{ destruct(lreach_first _ _ _ _ Walk)as[(-> & ->)|(q&u&Step&Rest)];[split;reflexivity|exfalso].
rewrite Sh in Step;inversion Step;subst;refine(Yfj _ _ _ _ _ _ Rest Here _);vm_compute;reflexivity. }
destruct At as(-> & ->).
pose proof(Y8 _ _ _ _ L)as Site.
pose proof(YN _ _ Ch _ _ Site)as Cs.
assert(b0=Ybn)as ->by(rewrite(Qca.entry_body site _ _ _ _ _ Cs En);reflexivity).
assert(args=fst(Yls body))as ->by(rewrite Sh in Here;cbn[YJ]in Here;destruct Here as[_ E];congruence).
destruct(evaluate(Y8U body,site))as[r1 last]eqn:Bind.
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<- <-.
rewrite Sh in Bind.
set(en:=set_locals ls(dec_clock site))in*.
destruct(evaluate(Ybn,en))as[o mid]eqn:Gen.
destruct(Ylw7 _ _ _ _ _ _ _ _ _ _ _ _ _ En Gen Bind Flow)as(Fo&Next).
assert(Hen:reached body h Ybn en)by(pose proof Site as Q0;rewrite Sh in Q0;eapply reached_child;[exact Q0|eapply bound_run;exact En]).
pose proof(Ylw2 en mid o(YN _ _ Ch _ _ Hen)In Gen Fo)as One.
destruct(Next _ One)as(w&Rest&Frame).
lazymatch type of Rest with evaluate(_,?z)=_=>assert(Wz:Ya z(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(Ylw6 _ _ _ Wz Rest)as(_&Out).
exact Out.
Qed.
Lemma YlwG op(h t:S)r:(op=241 \/op=242) ->let body:=Yh(Yax op)in code h=Yi ->Qdkq.checked body h ->evaluate(body,h)=(r,t) ->Yah r ->exists v,r=Some(panSem.Return v).
Proof.
intros Op body Ch Check Run Flow.
destruct(YlwC op Op)as(Ex& (Once&Apart) &reject&pay&Cut&Pay&NoR&Quits).
set(target:=Seq(If Yy0 reject pay)after_started)in*.
change(cut_at Yb8(strlit "generic_call")body=Some target)in Cut.
destruct(YlUa[strlit "generic_call"]body h Ch Ex Check)as(f&c0&x&args&b0&ls&rt&N&L&Here&En&In).
apply one_name in N;subst f.
destruct(Ylw4 _ _ _ _ Cut h x c0 args L Here)as(u&Path&Walk).
pose proof(Y8 _ _ _ _ L)as Site.
pose proof(YN _ _ Ch _ _ Site)as Cs.
assert(b0=Ybn)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cs En);reflexivity).
destruct(evaluate(target,u))as[r1 last]eqn:Bind.
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<- <-.
pose proof(Y8 _ _ _ _(YlUT _ _ _ _ _ Path))as Ru.
pose proof(YN _ _ Ch _ _ Ru)as Cu.
  assert(Branch:exists w,eval u Yy0=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=false/\lreach pay u c0 x).
{ destruct(lreach_first _ _ _ _ Walk)as[(-> & ->)|(q&v&Step&Rest)];[contradiction Here|].
inversion Step;subst;[|exfalso;refine(Yfj _ _ _ _ _ _ Rest Here _);vm_compute;reflexivity].
destruct(lreach_first _ _ _ _ Rest)as[(-> & ->)|(q' &v' &Step' &Rest')];[contradiction Here|].
inversion Step';subst;eexists;split;[eassumption|].
destruct(negb _);[exfalso;exact(Yfj _ _ _ _ _ _ Rest' Here NoR)|split;[reflexivity|exact Rest']]. }
destruct Branch as(w&Guard&Zero&In2).
pose proof(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))as Rt.
pose proof(reached_child _ _ _ _ _ _ Rt(branch_run _ _ _ _ _ Guard))as Rp;rewrite Zero in Rp.
set(en:=set_locals ls(dec_clock x))in*.
destruct(evaluate(Ybn,en))as[o mid]eqn:Gen.
destruct(evaluate(pay,u))as[rp m]eqn:Paid.
assert(Test:evaluate(If Yy0 reject pay,u)=(rp,m)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbv beta iota delta[ValWord];rewrite Zero;exact Paid. }
assert(Shape:(rp=None/\evaluate(after_started,m)=(r,last)) \/(rp=r/\m=last)).
{ destruct(seq_split _ _ _ _ _ Bind)as[(m1&T1&T2)|(Ne&T1)];rewrite Test in T1;injection T1 as -> ->;auto. }
assert(Fo:Yah o).
{ refine(Ylw8 _ _ Quits u m x mid c0 args _ ls rt o rp In2 Here En Gen Paid _);destruct Shape as[(-> &_)|(-> &_)];auto. }
assert(Hen:reached body h Ybn en).
{ pose proof(Y8 _ _ _ _ L)as Q0;destruct c0;try contradiction Here;cbn[YJ]in Here;destruct Here as[-> ->];(eapply reached_child;[exact Q0|first[eapply called_run;exact En|eapply bound_run;exact En]]). }
pose proof(Ylw2 en mid o(YN _ _ Ch _ _ Hen)In Gen Fo)as One;subst o.
destruct Shape as[(-> &Rest)|(-> & ->)].
2:{ exfalso;destruct(Ylw5 _ _ Quits u last x mid c0 args _ ls rt _ r In2 Here En Gen Paid)as[->| ->];exact Flow. }
destruct(YlwE pay h body u m Pay Cu Rp Paid)as(en0&flag&mid0&R0&Gen0&Flag).
destruct(YRx(strlit "generic_call")(Yh guestFn_generic_call)call_mark call_apart call_closed eq_refl eq_refl generic_row body h en0 x c0 args _ ls rt Once Apart Ch R0 L Here En)as(_&Eq).
change(en0=en)in Eq;subst en0;change(Yh guestFn_generic_call)with Ybn in Gen0;rewrite Gen in Gen0;injection Gen0 as<- <-.
exact(proj2(Ylw6 m last r Flag Rest)).
Qed.
End Qeeu.
Module Qeev.
Import QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QaF FrameIterationWork Qa3 QaP QaH QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp QT QnK Qoi QoJ Qq6 QiV QhO.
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
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qbc.
Import Qa3 Qiq Qkh QaF QfW Qfp Ql5 QfY Qa2 QoP Qbp Qcm QaP QbS Qam Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QaV QbF QaH Qay QmV QjF Qna Qaf QJ Qab QY Qao Qng Qpd QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK QkQ.
Import QaF FrameIterationWork QbS.
Import Qu0 QvX QvT QhE.
Import Qee Qa2 Qft Quv QuX SiteTracker QAM Qf1 QRW QtY IRBackCapBuilderShift.
Import QdaG QdbW QdNA Qdbc Qdbf Qdbk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Q0m QaM QJ Qab Qaj QN.
Import byte.
Import QE4 Qaj Qll QDe QpG Qqv QpI Qdx Qav QaV QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj QaF Qap Qw7 QJ Qab Qzi QY QN QG Qoj QD3 QFj QH8 Qca QcK Qxd QCp Qaf Qaq QjJ Qkm Qam.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QJu Qf1 QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaf Qaq QJ QN QAM Qa2i QdbW QjF QaV Qaci Qaj QdbX QbgU QbgV Qdl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QT Qca Qil Qap QnN QbF QmV Qaf QJ Qab QY QN QG.
Import QdbY Qdbd Qdkp QdbW QdbX SiteTracker QaM QaV Qa2 Qa2i.
Import Qdkq Qav QAM Qkm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QO0 Qbte Qas QT Qgp Qee Qap Qft QgV QJ Qab QY QN QG QbgU Qbtw QbF.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QbFQ Qa2 QmV Qdkq Qeel Qeem.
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
Import QT Qgp Qee Qap QJ Qab QN Qa2 Qa7.
Import alignment.
Import SourceSemantics Parameters.
Import QbtU QbtY QcYx QcYz Qbs9 QoL Qi4 QcYy QcZ0 QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QbuT QcZ1 QcZ2 QcZ6 QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq Ql5 QfY QoP Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qft QE7 QgZ Qzk Qee QlP QaQ Qby Qcm QEx Qkz QPT Qj5 QR7 Qvr Qdx Qkh Qfp QwK Qa7 Qvj Qa2 Qaeg Qarr Qgr QmN Qgk QaH Qa3 Qao Qay QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs QbS Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qaf Qdc QbB.
Import ProtectedGlobal Qav.
Import Qhy QaX QaT Qam Qaj QhI QbY Qat QfS Qa9 Qbe Qgp QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QT QaF QaV QaM Qbu Qaq QJ.
Import Qab QY QN SiteTracker QcLU.
Import QG QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR Qdkq Qeel Qeem Qdkp Qeen Qeeo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbtS QbtT QT Qgp Qee Qap Qft QaM Qbc QJ QY QN QG Qa2.
Open Scope N_scope.
Import ListNotations.
Import QbtU QbtY QcYx QcYz Qbs9 QoL Qi4 QcYy QcZ0 QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QbuT QcZ1 QcZ2 QcZ6 QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq Ql5 QfY QoP Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qft QE7 QgZ Qzk Qee QlP QaQ Qby Qcm QEx Qkz QPT Qj5 QR7 Qvr Qdx Qkh Qfp QwK Qa7 Qvj Qa2 Qaeg Qarr Qgr QmN Qgk QaH Qa3 Qao Qay QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs QbS Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qaf Qdc QbB.
Import ProtectedGlobal Qav.
Import Qhy QaX QaT Qam Qaj QhI QbY Qat QfS Qa9 Qbe Qgp QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QT QaF QaV QaM Qbu Qaq QJ.
Import Qab QY QN SiteTracker QcLU.
Import QG QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR.
Import Qkm QdbW QJu Qf1 QhE Qab QaM SiteTracker Qdkq Qeel Qeem Qdkp Qeen Qeeo Qeeq.
Import Qees Qeet Qeeu.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition route_mark(p:prog 64):bool:=hasc(strlit "op_call")p&&hasc(strlit "op_add")p.
Definition YlwH:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "op_dispatch"].
Definition YlwI f:=negb(in_list YlwH f).
Example route_closed:forallb(YaD route_mark YlwI)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example route_row:exists ps sh,FLOOKUP Yi(strlit "op_dispatch")=Some(ps,(dispatcher,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Example route_root:once(strlit "op_dispatch")YR=true/\excludes_site route_mark(fun g=>named[strlit "op_dispatch"]g||YlwI g)YR=true/\ excludes_site pair_mark(fun f=>named[strlit "op_dispatch"]f||apart f)YR=true/\ excludes_site pair_mark(fun f=>named(List.map fst launch_codes)f||apart f)dispatcher=true/\ forallb(fun c=>ends_with(fst c)dispatcher&&round_check(fst c)(snd c))launch_codes=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma YlwJ {F}(s:state 64 F)w:code s=Yi ->clock s<>0 ->eval s Yar=Some(ValWord w) ->exists rt,QJ.entry_call s(strlit "op_dispatch")[Yar]dispatcher(FEMPTY|+ (strlit "op",ValWord w))rt.
Proof.
intros C T E.
assert(Row:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
exists One,[ValWord w];split;[cbn[extra.OPT_MMAP];rewrite E;reflexivity|split;[|exact T]].
unfold lookup_code;rewrite C,Row;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma YlwK {F}(s t:state 64 F):evaluate(Yz,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;unfold Yz in E;cbn[evaluate_body extra.OPT_MMAP]in E.
repeat match type of E with|context[match(match eval ?a ?c with _=>_ end)with _=>_ end]=>destruct(eval a c)in E|context[option.OPTION_BIND(eval ?a ?c)]=>destruct(eval a c)in E;cbn[option.OPTION_BIND]in E;try discriminate E|context[match lookup_code ?a ?b ?c with _=>_ end]=>destruct(lookup_code a b c)as[[?[? ?]]|]in E;[|discriminate E]end.
all:rewrite Z in E;discriminate E.
Qed.
Theorem YlwL(h t:S)j pc(b:word 8):code h=Yi ->evaluate(YR,h)=(None,t) ->source_work YA YR h=Some j ->~YbS h t j ->eval h(Ybc(strlit "ev")0)=Some pc ->let s:=Ybp(YaZ h)pc in eval s Yar=Some(ValWord(w2w b)) ->forall c1 x1 args1 b1 ls1 rt1,lreach YR h c1 x1 ->YJ c1(strlit "op_dispatch")args1 ->QJ.entry_call x1(strlit "op_dispatch")args1 b1 ls1 rt1 ->b1=dispatcher/\set_locals ls1(dec_clock x1)=Ya2 s(w2w b).
Proof.
intros C Run W NC Pc s Fetch c1 x1 args1 b1 ls1 rt1 L Here En.
pose proof(Yk6 YR h h t j pc C(reached_root _ _)Run W NC Pc)as Site;fold s in Site.
destruct route_root as(Once&Apart&_).
assert(Cs:code s=Yi)by exact C.
assert(Ts:clock s<>0).
{ intro Z.
destruct(Ym9 h t j C Run W)as[Clean|(pc' &u&b' &j' &P&_&Call&_)];[contradiction|].
rewrite Pc in P;injection P as<-;exact(YlwK s u Call Z). }
destruct(YlwJ s(w2w b)Cs Ts Fetch)as(rt&Entry).
destruct(YRx(strlit "op_dispatch")dispatcher route_mark YlwI route_closed eq_refl eq_refl route_row YR h _ x1 c1 args1 _ ls1 rt1 Once Apart C(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))L Here En)as(-> &Eq).
split;[reflexivity|exact(eq_sym Eq)].
Qed.
Lemma YlwM f:named(List.map fst launch_codes)f=true ->exists k,List.In(f,k)launch_codes.
Proof.
intro N;unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I.
Qed.
Lemma launch_body f k:List.In(f,k)launch_codes ->bodyof f=Yh(Yax k) /\k<256.
Proof. intro I;cbn[launch_codes List.In]in I;repeat(destruct I as[I|I];[injection I as<- <-;split;[vm_compute;reflexivity|lia]|]);contradiction I. Qed.
Definition calling k:Prop:=(k=241 \/k=242) \/(k=244 \/k=250).
Theorem round_body(h t:S)j pc(b:word 8):code h=Yi ->evaluate(YR,h)=(None,t) ->source_work YA YR h=Some j ->~YbS h t j ->eval h(Ybc(strlit "ev")0)=Some pc ->let s:=Ybp(YaZ h)pc in eval s Yar=Some(ValWord(w2w b)) ->calling(w2n b) ->Qdkq.checked YR h ->let body:=Yh(Yax(w2n b))in exists h0 v z rv z1,reached Yz s body h0/\Yj h0=Yj s/\ evaluate(body,h0)=(Some(panSem.Return v),z) /\Qdkq.checked body h0/\Yx t=Yx z/\ evaluate(dispatcher,Ya2 s(w2w b))=(Some(panSem.Return rv),z1).
Proof.
intros C Run W NC Pc s Fetch Which Check body.
destruct route_root as(Once&Apart&P1&P2&Codes).
destruct(YlUa[strlit "op_dispatch"]YR h C P1 Check)as(f1&c1&x1&args1&b1&ls1&rt1&N1&L1&Here1&En1&In1).
apply one_name in N1;subst f1.
destruct(YlwL h t j pc b C Run W NC Pc Fetch c1 x1 args1 b1 ls1 rt1 L1 Here1 En1)as(-> &Ed);fold s in Ed.
rewrite Ed in In1.
pose proof(Y8 _ _ _ _ L1)as R1.
assert(Rd:reached YR h dispatcher(Ya2 s(w2w b)))by(rewrite<-Ed;exact(Ybz _ _ _ _ _ _ _ _ _ R1 Here1 En1)).
pose proof(YN _ _ C _ _ Rd)as Cdisp.
destruct(YlUa(List.map fst launch_codes)dispatcher _ Cdisp P2 In1)as(f2&c2&x2&args2&b2&ls2&rt2&N2&L2&Here2&En2&In2).
destruct(YlwM f2 N2)as(k&I).
pose proof(Y8 _ _ _ _ L2)as R2.
pose proof(YN _ _ Cdisp _ _ R2)as Cx.
pose proof(Qca.entry_body x2 _ _ _ _ _ Cx En2)as Eb.
destruct(launch_body f2 k I)as(Bk&Small);rewrite Bk in Eb;subst b2.
pose proof(proj1(List.forallb_forall _ _)Codes(f2,k)I)as Ck;cbn[fst snd]in Ck;apply andb_true_iff in Ck as[Ends Ck].
  destruct(Ykkh f2 k h x2 t c2 args2 _ ls2 rt2 Run Ck C(reached_trans _ _ _ _ _ _ Rd R2)Here2 En2)as(pc' &Site' &Whole&_&Fetch' &_&Eq).
assert(Ek:w2n b=k).
{ set(s':=Ybp(YaZ h)pc')in*.
assert(T':clock s'<>0).
{ destruct(evaluate(Yz,s'))as[o u']eqn:E';cbn[fst]in Whole;rewrite Whole in E';exact(YlwK s' u' E'). }
destruct(YlwJ s'(n2w k)C T' Fetch')as(rt' &Entry').
destruct(YRx(strlit "op_dispatch")dispatcher route_mark YlwI route_closed eq_refl eq_refl route_row YR h _ x1 c1 args1 _ ls1 rt1 Once Apart C(reached_child _ _ _ _ _ _ Site'(called_run _ _ _ _ _ _ _ Entry'))L1 Here1 En1)as(_&Same).
rewrite Ed in Same;pose proof(f_equal(fun z=>FLOOKUP(locals z)(strlit "op"))Same)as Op.
unfold Ya2 in Op;cbn[set_locals locals]in Op;rewrite !FLOOKUP_UPDATE in Op.
destruct(decide _)as[_|Ne]in Op;[|contradiction Ne;reflexivity].
assert(Wk:n2w k=(w2w b:word 64)).
{ first[exact(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(panSem.Word q))=>q|_=>n2w 0 end)Op) |exact(eq_sym(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(panSem.Word q))=>q|_=>n2w 0 end)Op))]. }
pose proof(f_equal w2n Wk)as Num;unfold w2w in Num.
rewrite !w2n_n2w in Num;pose proof(w2n_lt b)as Lb;change(dimword 8)with 256 in Lb;change(dimword 64)with 18446744073709551616 in Num.
rewrite !N.mod_small in Num by lia;auto. }
subst k;set(h0:=set_locals ls2(dec_clock x2))in*;fold body in L2,In2,En2,Eq,Bk.
destruct(evaluate(body,h0))as[r z]eqn:Body.
destruct(Ym9 h t j C Run W)as[Clean|(pc2&u&b' &j' &P&_&Call&W' &End&_)];[contradiction|].
rewrite Pc in P;injection P as<-;fold s in Call,W'.
destruct(YhL s u(w2w b)j' C Fetch Call W')as(z1&j1&_&Out).
assert(Kind:exists r1,evaluate(dispatcher,Ya2 s(w2w b))=(r1,z1) /\Yah r1).
{ destruct Out as[(rv&E1&_)|(exn&i&E1&_)];rewrite E1;eexists;split;[reflexivity|exact Logic.I|reflexivity|reflexivity]. }
destruct Kind as(r1&E1&F1).
destruct(YlUZ f2 dispatcher Ends _ z1 x2 z c2 args2 _ ls2 rt2 r r1 L2 Here2 En2 Body E1)as(Fr&Mem&Up).
{ destruct r1;[exact F1|exact Logic.I]. }
assert(Back:exists v,r=Some(panSem.Return v)).
{ assert(C0:code h0=Yi)by exact Cx.
destruct Which as[Op|Op];[exact(YlwG _ h0 z r Op C0 In2 Body Fr)|exact(YlwF _ h0 z r Op C0 In2 Body Fr)]. }
destruct Back as(v& ->).
destruct Out as[(rv&E2&Eu&_)|(exn&i&E2&_)];rewrite E1 in E2;injection E2 as ->.
2:{ exfalso;exact(Up Logic.I). }
exists h0,v,z,rv,z1.
assert(Hit:reached Yz s body h0).
{ pose proof(YlwK s u Call)as Ts.
destruct(YlwJ s(w2w b)C Ts Fetch)as(rt0&Entry).
refine(Ybz _ _ _ _ _ _ _ _ _ _ Here2 En2);refine(reached_trans _ _ _ _ _ _ _ R2).
eapply reached_child;[exact(reached_root _ _)|exact(called_run _ _ _ _ _ _ _ Entry)]. }
split;[exact Hit|split;[exact Eq|split;[exact Body|split;[exact In2|split;[|exact E1]]]]].
pose proof(f_equal(@Yx HostMemory.HostMemory)End)as A1;change(Yx t=Yx u)in A1.
rewrite A1,Eu;exact Mem.
Qed.
End Qeev.
Module Qeew.
Import QrG Qoo Qlp Qol.
Import Qq1 QoF QqG Qoz Qby QEx Qvj QwK QPT QoT QPW QTa QAJ Qpy Qa9 QMs Qft QKr QCO Qgk QPP QQh Qow QCu QtL QVW QF7 QmN Qsx Qhj QbY Qem QSF Qww QAw Qf0 Qj5 QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields QIY QG2 QHj.
Import Qbe Qa7 Qum QbM QiZ Q8y QR7 Qsm QiV QoX QgQ QgY Qat QbF QhV QaI Qas Qbc QbD QmW QgA Qb1 Qkh Qfp Ql5.
Import BBCopy QgZ QeJ BBPc Q5Q.
Import QmT Qfw QUa QXY Q4T QhD Qgp Qcs QzL Qap QaG Qcj QaX Qbp QaH Qbu Qab QHs QY Qjc.
Import SiteTracker Qr6.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import extra.
Import ffi.
Import Base.
Import GasLimit.
Import Submission.
Import panSem.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import Classical.
Import SourceAllocation.
Import Ast.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import list rich_list.
Import Qgd Qjv QBv Qwa QfY Qiq QcE QT Qkz Qvr QaF QeG.
Import Qcm FrameIterationWork Qa3 QbS Qam Qah QaQ QAa QaV.
Import QoL QaP QQ QdH QFO QFT QHl QHm QGW QFK QFP QHn QG8 QGn QFQ QAv QAZ QfW Qac Qai Qay Qb4 QJ QdL QyS QN Qgs Qf4 QG Qao Qa2 Qar Qee QGh QEG QDn QE7 QFR QGU.
Import QGh QEG QDn QE7 QFR QGU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeJ QcE Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai Qb4 QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX QdL Qo7 Qn4 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 Qcj QiV QhO.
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
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import Qas.
Import FrameIterationWork.
Import Qbc.
Import Qa3 Qar Qcj Qiq QmW QgA Qkh QaF QfW Qfp Ql5 QfY QeJ Qa2 Qb4 Qbp Qcm QaP QbS Qam Qf4 Qjv QgZ.
Import QT Qil QiK QaG QbD QnN QmD Qn2 QaV QbF QaH Qac Qay QmV QjF Qna QJ Qab QY Qao Qng Qgd QcE Qb1 Qah Qpd QQ Qai QN Qgs QG QmT Qfw QpS.
Import QdL BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz QcK QkQ Qah QQ.
Import QaF FrameIterationWork QbS.
Import Qu0 QvX QvT QhE.
Import Qee Qa2 Qft Quv QuX SiteTracker QAM QRW IRBackCapBuilderShift.
Import QdaG QdbW QdNA Qdbc Qdbf Qdbk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Q0m QaM QJ Qab QN.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QaV QkF QiM Qat QlS QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf QfZ Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj Qb1 QaF Qap QaG Qah QQ Qac Qw7 Qai QJ Qab Qzi QY QN QG QD3 QFj QH8 QcK Qxd QCp QjJ Qkm Qam.
Import SiteTracker QoQ Qsv Qzv QCi Qar QbF.
Import QJu QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN QAM Qa2i QdbW QjF QaV Qaci QdbX QbgU QbgV Qdl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QT Qil Qap QaG QnN QQ QbF Qac Qai QmV QJ Qab QY QN QG.
Import QdbY Qdbd Qdkp QdbW QdbX SiteTracker QaM QaV Qa2 Qa2i.
Import Qdkq QAM Qkm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QO0 Qbte Qas QT Qgp Qb1 Qee Qap QaG Qft QbD Qah QQ Qac Qai QgV QJ Qab QY QN QG Qar QbgU Qbtw QbF.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QbFQ Qa2 QmV Qdkq Qeel Qeem.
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
Import QT Qgp Qb1 Qee Qap QaG QJ Qab QN Qa2 Qar Qa7.
Import alignment.
Import SourceSemantics Parameters.
Import QbtU QbtY QcYx QcYz Qbs9 QoL Qi4 QcYy QcZ0 Qq7 QrQ QbgK QkC QTa QSU QWj QrH QcZ8 QcZ9 Qgs QkK QpS Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QbuT QcZ1 QcZ2 QcZ6 QnK QhK QcJ QbSb Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QgY.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq QmW QgA Ql5 QfY Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc Qr6 QmT Qfw QdL.
Import Qgd QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QfZ QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qft QE7 QeJ Qb4 Qf4 QgZ Qzk QcE Qee QaQ Qby Qcm QEx Qkz QPT Qj5 Qcj QR7 Qvr Qdx Qkh Qfp QwK Qa7 Qvj Qb1 Qa2 Qarr Qgr QmN Qgk QaH Qa3 Qao Qay QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs QbS Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qdc.
Import ProtectedGlobal.
Import Qhy QaX QaT Qam QhI QaI Qar QbY Qat QfS Qa9 Qbe Qgp QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QT QaF QaG QbD QaV QaM QQ Qbu Qac Qai QJ.
Import Qab QY QN SiteTracker QcLU.
Import Qah QG Q4T QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR Qdkq Qeel Qeem Qdkp Qeen Qeeo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbtS QbtT QT Qgp Qb1 Qee Qap Qft QaM QQ Qbc Qac QJ QY QN QG Qa2 QTd.
Open Scope N_scope.
Import ListNotations.
Import QbtU QbtY QcYx QcYz Qbs9 QoL Qi4 QcYy QcZ0 Qq7 QrQ QbgK QkC QTa QSU QWj QrH QcZ8 QcZ9 Qgs QkK QpS Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QbuT QcZ1 QcZ2 QcZ6 QnK QhK QcJ QbSb Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QgY.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq QmW QgA Ql5 QfY Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc Qr6 QmT Qfw QdL.
Import Qgd QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QfZ QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qft QE7 QeJ Qb4 Qf4 QgZ Qzk QcE Qee QaQ Qby Qcm QEx Qkz QPT Qj5 Qcj QR7 Qvr Qdx Qkh Qfp QwK Qa7 Qvj Qb1 Qa2 Qarr Qgr QmN Qgk QaH Qa3 Qao Qay QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs QbS Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qdc.
Import ProtectedGlobal.
Import Qhy QaX QaT Qam QhI QaI Qar QbY Qat QfS Qa9 Qbe Qgp QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QT QaF QaG QbD QaV QaM QQ Qbu Qac Qai QJ.
Import Qab QY QN SiteTracker QcLU.
Import Qah QG Q4T QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR.
Import Qkm QdbW QJu QhE Qab QaM SiteTracker Qdkq Qeel Qeem Qdkp Qeen Qeeo Qeeq.
Import Qees Qeet Qeeu Qeev.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YlwN lower byte(a:S)ev rec:Prop:=forall u,evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yad a ev ->YZ a ->YdU a ev ->forall h z r,reached Yz a(Yh(Yax byte))h ->Yj h=Yj a ->evaluate(Yh(Yax byte),h)=(r,z) ->Qdkq.checked(Yh(Yax byte))h ->Yah r ->drained a z ev rec.
Theorem YlwO input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yqx start lower ->YA0 start lower ->forall byte,(byte=241 \/byte=242) ->dispatch_ready byte(YlwN lower byte)start lower.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS byte Lop0 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap u' Body' Low' Pb Arena Align h1 z1 r1 Hit1 H1 Eval1 Check Flow.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q);subst u'.
subst byte;pose proof Lop0 as Lop.
pose proof(YiBt _ _(YiBv _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower<=clock u)in Cut;lia).
assert(High:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi8i a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcA bs tx msg fence first a ev)by exact(Yfh bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj(Ya2 a(n2w(w2n op))) ->paid_ready h(Yax(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(Y0B h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YLy 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit1))as Mhit.
refine(YlwD input ctxt s0 k a lower a h1(w2n op)ev rec z1 r1 D Site Hit1 U P ltac:(rewrite Body;exact Low)Lop H1 Pb Arena Fr Gap Ex _ _(Ready h1 Hit1 H1)Align Eval1 Check Flow).
- exact(Yidy input ctxt s0 k lower a u h1(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit1 Body Low Lop Mhit H1 Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(YiVc o input ctxt s0 k lower a u h1(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")args D U P Site Hit1 Body Low Lop Mhit H1 Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here).
Qed.
Theorem YlwP input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YVE[60;59]start lower ->forall byte,(byte=244 \/byte=250) ->forall head x y j pc(b:word 8),reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Yb4 start x ->YZ x ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->w2n b=byte ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in eval en Yar=Some(ValWord(w2w b)) ->~Ytg(dec_clock x)b ->~Ys1(dec_clock x)b ->reached QG.entry_call start Yz en ->forall ev rec,YaE x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YlwN lower byte en ev rec.
Proof.
intros D start U P Warm Core byte Which head x y j pc b At Past On Run Next Time Bank Arena W NC Byte Pc en Fetch NE NS Caller ev rec Live Fr Gap u Call TimeU Buf Ga0 Aligned h1 z1 r1 Hit1 H1 Eval Check Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
assert(Writer:List.In byte Yf2)by(unfold Yf2;destruct Which as[->| ->];cbn[List.In];auto 24).
assert(Kind:w2n b=244 \/w2n b=250)by(rewrite Byte;exact Which).
assert(Frame:Yj en=Yj x)by reflexivity.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M Caller);pose proof Fetch as Fe.
pose proof(YWc input ctxt s0 k lower byte _ D Writer(Yj16 start lower byte Core Which)head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as CoreA;cbv beta in CoreA.
assert(CoreE:YkS en).
{ exact(Ykf(Ybp(YaZ(dec_clock x))pc)en Frame CoreA). }
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs pl rows n bo arr tx log builder msg fence first head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yoz bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame AW)as(child&cur&aa&ak&_&_&_&St&L).
pose proof(proj1 L)as T.
pose proof(Ygw _ _ _ _ _ _ _ _ _ _ _ _ _ T CoreE)as Ix.
assert(Ex:YaE en ev rec)by(change(YaE(Yj en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YyV en fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(Yi2 input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D Caller Ix)as Layout.
assert(Ga:YZ en)by(change(YZ(Yj en));now rewrite Frame).
unfold w2w in Fe.
assert(Kinds:List.In(w2n b)[240;241;242;244;245;250])by(destruct Kind as[->| ->];cbn[List.In];auto 10).
assert(Writes:forall h,reached Yz en(Yh(Yax(w2n b)))h ->Yj h=Yj en ->Yidd h(Yax(w2n b))ev rec).
{ intros h Hit H;exact(Yidg input ctxt s0 k lower en u(w2n b)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Caller Call ltac:(lia)Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H). }
subst byte.
exact(YlwA input ctxt s0 k en lower en h1(w2n b)z1 r1 ev rec D Caller Hit1 U P ltac:(rewrite Call;exact TimeU)Kind H1 Eval Buf Ga Men Fr Gap Ex(Writes h1 Hit1 H1)Aligned Check Flow).
Qed.
End Qeew.
Module Qeex.
Import QrG Qoo Qlp Qol.
Import Qq1 QoF QqG Qoz Qby QEx Qvj QwK QPT QoT QPW QAJ Qpy Qa9 QMs QKr QCO Qgk QWw QPP QQh Qow QCu QtL QVW QF7 QmN Qsx Qhj QbY Qem QSF Qww QAw Qf0 Qj5 QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields QIY QG2 QHj.
Import Qbe Qa7 Qum QbM QiZ Q8y QR7 Qsm QiV QoX QgQ QdU Qaj Qat QbF QhV Qas Qbc Qkh Qfp Ql5.
Import BBCopy QgZ QlL QeJ BBPc Q5Q QlP.
Import QUa QXY Q4T QhD QZ Qgp Qhh Qcs QzL Qc8 Qaa Qap QbJ QaG QaX Qbp QaH Qbu Qb7 Qo2 Qab QtW QHs Qjc.
Import SiteTracker QjK Qge Qih.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import extra.
Import ffi.
Import Base.
Import GasLimit.
Import Submission.
Import panSem.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import Classical.
Import SourceAllocation.
Import Ast.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import list rich_list.
Import Qjv QBv Qwa QfY Qeb Qiq QcE QT Qkz Qvr QaF QeG.
Import Qcm FrameIterationWork Qa3 QbS Qus Qam Qah QaQ QAa.
Import QoL QaP QQ QdH QFO QFT QHl QHm QGW QFK QFP QHn QG8 QGn QFQ QAv QAZ QfW Qac Qay Qb4 QqR QJ QyS QN Qgs Qf4 QG Qao Qa2 Qar Qee QGh QEG QDn QE7 QFR QGU.
Import QGh QEG QDn QE7 QFR QGU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeJ QcE Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qb7 Qb4 QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qeb Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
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
Import Qbu QbJ QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qbc.
Import Qa3 Qar Qiq Qkh QaF QfW Qfp Ql5 QfY QeJ Qa2 Qb4 Qbp Qb7 Qcm QaP QbS Qam Qf4 Qjv QgZ Qeb.
Import QZ QT Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac Qay QmV QjF Qna QJ Qab Qao QdU Qng QcE Qah Qpd QQ QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QlL.
Import panSem.
Import QtX QsG QeW Qmz QcK QkQ Qah QQ.
Import QaF FrameIterationWork QbS Qb7.
Import Qu0 QvX QvT QhE.
Import Qeb Qee Qge Qa2 Quv SiteTracker QAM QRW IRBackCapBuilderShift.
Import QdaG QdbW QdNA Qdbc Qdbf Qdbk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT Q0m QaM QJ Qab Qaj QN.
Import byte.
Import QE4 Qaj Qll QDe QpG Qqv QpI Qdx QkF QiM Qat QAL Qc8 Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QHw QC1 QHr QJj QaF Qaa Qap QaG Qah QQ Qac Qw7 QJ Qab Qzi QN QG QD3 QFj QH8 QcK Qxd QCp QjJ Qkm Qam.
Import SiteTracker QoQ Qsv Qzv QCi Qar QbF.
Import QJu QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN QAM Qa2i QdbW QjF Qaci Qaj QdbX QbgU QbgV Qdl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QZ QT Qil Qaa Qap QaG QnN QQ QbF Qac QmV QJ Qab QN QG.
Import QdbY Qdbd Qdkp QdbW QdbX SiteTracker QaM Qa2 Qge Qa2i.
Import Qdkq QAM Qkm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QO0 Qbte Qas QZ QT Qgp Qee Qap QaG Qah QQ Qac QgV QJ Qab QN QG Qge Qar QbgU Qbtw QbF.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QbFQ Qc8 Qaa Qa2 QmV Qdkq Qeel Qeem.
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
Import QZ QT Qgp Qee Qaa Qap QaG QJ Qab QN Qa2 Qge Qar Qa7.
Import alignment.
Import SourceSemantics Parameters.
Import QbtU QbtY QcYx QcYz Qbs9 QoL Qi4 QcYy QcZ0 QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QbuT QcZ1 QcZ2 QcZ6 QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq Ql5 QfY Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qc8 QbJ Qo2 QjK Qih QE7 QeJ Qb4 Qf4 QbSw QlL QgZ Qeb Qzk QcE Qee QlP QWw QaQ Qby Qcm QEx Qkz QPT Qj5 QR7 Qvr Qdx Qkh Qfp QwK Qa7 Qhh Qvj Qa2 Qarr Qgr QmN Qot Qgk QaH Qa3 Qb7 Qao Qay QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp QqR Qcs QbS Qef Q1E QbCq QbCu QbCt QbCW QbCl QdU QbD0 Qqb QBh Qdc.
Import ProtectedGlobal.
Import Qhy QaX QaT Qam Qaj QhI Qar QbY Qat QfS Qa9 Qbe Qgp Qge QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QZ QT QaF QaG QaM QQ Qbu Qac QJ.
Import Qab QN SiteTracker QcLU.
Import Qah QG Qaa QA8 Q4T QeG QbTZ Qus QfW Q5Q Qd0R QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR Qdkq Qeel Qeem Qdkp Qeen Qeeo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbtS QbtT QZ QT Qgp Qee Qap QaM QQ Qbc Qac QJ QN QG Qa2 Qge.
Open Scope N_scope.
Import ListNotations.
Import QbtU QbtY QcYx QcYz Qbs9 QoL Qi4 QcYy QcZ0 QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QbuT QcZ1 QcZ2 QcZ6 QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq Ql5 QfY Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qc8 QbJ Qo2 QjK Qih QE7 QeJ Qb4 Qf4 QbSw QlL QgZ Qeb Qzk QcE Qee QlP QWw QaQ Qby Qcm QEx Qkz QPT Qj5 QR7 Qvr Qdx Qkh Qfp QwK Qa7 Qhh Qvj Qa2 Qarr Qgr QmN Qot Qgk QaH Qa3 Qb7 Qao Qay QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp QqR Qcs QbS Qef Q1E QbCq QbCu QbCt QbCW QbCl QdU QbD0 Qqb QBh Qdc.
Import ProtectedGlobal.
Import Qhy QaX QaT Qam Qaj QhI Qar QbY Qat QfS Qa9 Qbe Qgp Qge QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QZ QT QaF QaG QaM QQ Qbu Qac QJ.
Import Qab QN SiteTracker QcLU.
Import Qah QG Qaa QA8 Q4T QeG QbTZ Qus QfW Q5Q Qd0R QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR.
Import Qkm QdbW QJu QhE Qab QaM SiteTracker Qdkq Qeel Qeem Qdkp Qeen Qeeo Qeeq.
Import Qees Qeet Qeeu Qeev Qeew.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YlwQ {F}(s t:state 64 F)ev rec tail origin stack base n child fresh kind msg:nested_frames origin stack((ev,rec)::tail) ->YaC s ev rec tail ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->YH child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->kind<>n2w 0 ->Yju t fresh ev rec kind msg ->YdU t ev ->YdU t child ->Yeu s t ev rec ->YgL s ev rec=1 ->spendable t ev+spendable t child+45000<=spendable s ev ->YEA s base n ->YDk t base/\(exists next,Yfx t next/\next+44998<=n) /\exists l,QGU.frames s l/\QGU.frames t(Datatypes.S l).
Proof.
intros Nest(Es&Rs&Spill)Et Rt Frame Room Below NZ Link Parent Child Obs On Drop(Input&e&r&A&C&Al&Ch&Kind).
unfold YF in A;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Es.
rewrite Es in A;injection A as<-;rewrite Rs in C;injection C as<-.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
split.
- destruct(YgC1 s t base ev rec Gap Ch Kind Obs)as(Old&Root).
exists child,fresh;refine(conj Et(conj Rt(conj Child(conj _ Root)))).
refine(al_link t base fresh child ev rec Room Frame Below Gap Fr _(proj1(proj2 Link))Parent Old).
unfold Yl;rewrite(proj1 WORD_ADD_0);exact(proj1 Link).
- assert(High:YYy tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaK _ _ _ Old)as(G&_);exact(YbUa parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yhk t tail=Yhk s tail).
{ apply(Y83 s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YqU s t ev rec _ _ Spill(proj1(Yra _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yhk s((ev,rec)::tail)).
{ apply(YHY s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(New:spill_chain t child fresh((child,fresh)::(ev,rec)::tail)).
{ exact(spill_child t child fresh ev rec kind msg _ NZ Link End). }
split.
+exists(Yhk t((child,fresh)::(ev,rec)::tail));split;[exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8|].
rewrite N.
change(spendable t child+1+YgL t child fresh+ (spendable t ev+1+YgL t ev rec+Yhk t tail)+44998<=spendable s ev+1+YgL s ev rec+Yhk s tail).
assert(Bit:forall f q,YgL t f q<=1)by(intros;unfold YgL;destruct(_&&_)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
+exists(List.length((ev,rec)::tail));split.
*exists ev,rec,((ev,rec)::tail);auto 8.
*exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
Qed.
Lemma YlwR v:v=241 \/v=242 ->List.In v Yf2.
Proof. intros V;unfold Yf2;destruct V as[->| ->];cbn[List.In];auto 24. Qed.
Lemma YlwS v:(v=241 \/v=242) \/(v=244 \/v=250) ->List.In v Yg4w.
Proof. intros Which;rewrite funded_residual_bytes_checked;cbn[List.In];destruct Which as[[->| ->]|[->| ->]];auto 40. Qed.
Lemma YlwT(a z y:S)ev rec:Yx y=Yx z ->drained a z ev rec ->drained a y ev rec.
Proof.
intros Data(Obs&Len&child&fresh&kind&msg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay).
pose proof(f_equal fst Data:memory y=memory z)as Em;pose proof(f_equal snd Data:globals y=globals z)as Eg.
assert(Cell:forall e i,Yl y e i=Yl z e i)by(intros;unfold Yl;rewrite Em;reflexivity).
assert(Sp:forall e,spendable y e=spendable z e)by(intros;unfold spendable,Ybw;rewrite !Cell;reflexivity).
split;[intros p I;rewrite Em;exact(Obs p I)|].
split;[unfold YdU in Len|-*;rewrite ?Cell;exact Len|].
exists child,fresh,kind,msg;unfold YF in Et|-*;rewrite Eg,!Sp.
refine(conj Et(conj Rt(conj FrC(conj Room(conj Below(conj NZ(conj _(conj _ Pay)))))))).
- unfold Yju in Link|-*;rewrite ?Cell,?Em;exact Link.
- unfold YdU in LenC|-*;rewrite ?Cell;exact LenC.
Qed.
Theorem YlwU input ctxt s0 k cut(x y:S)n pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWC start cut ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<clock y ->Yb4 start x ->YZ x ->YlF x ->Yfx x n ->forall j,source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j -> ((w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)) ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->Qdkq.checked YR(dec_clock x) ->exists m l,QGU.frames x l/\QGU.frames y(Datatypes.S l) /\Yfx y m/\m+44998<=n.
Proof.
intros D start(Layout&U&P&Warm&Light&Paid&Made&Clean&Wide&Above&Flags)At On Run Next Time Bank Arena Meter Pot j W NC Which Pc Fetch Check.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
assert(C:panSem.code(dec_clock x)=Yi)by exact(proj1(path_mapped _ _ _ _ M At)).
destruct(YPY start x(proj1 M)At)as(head&Top&Past).
pose proof(YlwS(w2n b)Which)as In.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
destruct(round_body(dec_clock x)y j pc b C Run W NC Pc Fetch Which Check)as(h0&v&z&rv&z1&Hit&H&Eval&Inner&Data&Disp).
fold en in Hit,H,Disp.
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Long:~(Ytg(dec_clock x)b \/Ys1(dec_clock x)b)).
{ intro Short;exact(YjUc en z1 ev rec b rv In Short Mx Fr(proj1 Live)Disp). }
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(Yk6 _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site;fold en in Site.
destruct(Ym9(dec_clock x)y j(proj1 Mx)Run W)as[Cl|(p&u&b2&j' &P0&B0&Call&W' &End&Cost)];[exfalso;exact(NC Cl)|].
clear W' End Cost B0.
rewrite Pc in P0;assert(Ep:p=pc)by congruence;clear P0;subst p;change(evaluate(Yz,en)=(None,u))in Call.
pose proof(Ya7 _ _ _ _ _ _ _ _(Yk6 _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)Run Call)as TimeU.
pose proof(proj1 Live)as(E&Rr&_).
assert(Aligned:YdU en ev).
{ destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
assert(Ready:YlwN(cut+1)(w2n b)en ev rec).
{ assert(NE:~Ytg(dec_clock x)b)by exact(fun q=>Long(or_introl q)).
assert(NS:~Ys1(dec_clock x)b)by exact(fun q=>Long(or_intror q)).
destruct Which as[V|Q].
- pose proof(YlwO input ctxt s0 k(cut+1)D U P Warm Light Paid(w2n b)V)as Dv.
pose proof(YlwR(w2n b)V)as Pw.
pose proof(N.lt_le_incl _ _ Time)as Tl.
pose proof(YWc input ctxt s0 k(cut+1)(w2n b)(YlwN(cut+1)(w2n b))D Pw Dv head x y j pc b Top Past On Run Next Tl Bank W NC eq_refl Pc Fetch NE NS ev rec Live Fr Gap)as Rv.
exact Rv.
- destruct Light as(_&_&_&_&_&_&Look).
pose proof(YlwP input ctxt s0 k(cut+1)D U P Warm Look(w2n b)Q head x y j pc b Top Past On Run Next Time Bank Arena W NC eq_refl Pc Fetch NE NS)as Rq.
exact(Rq Site ev rec Live Fr Gap). }
pose proof(Ready u Call ltac:(lia)(Yem x en ev eq_refl Buf)Arena Aligned h0 z _ Hit H Eval Inner Logic.I)as Out.
assert(Oy:drained en y ev rec).
{ exact(YlwT en z y ev rec Data Out). }
destruct Oy as(Obs&Len&child&fresh&kind&msg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay).
destruct Meter as(base&c&Mt&_).
assert(c=n)as ->by(exact(YHY x c n(proj1 Mt)Pot)).
destruct(YEO(dec_clock x)y j Run W)as[Finish|Runs];[exfalso;exact(NC Finish)|].
destruct(proj2(YlwQ x y ev rec tail origin stack base n child fresh kind msg Nest(conj E(conj Rr Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Runs ev rec E Rr)Pay Mt))as((m&Pm&Le) &n0&Fx&Fy).
exists m,n0;exact(conj Fx(conj Fy(conj Pm Le))).
Qed.
End Qeex.
Module Qeey.
Import QrG Qoo Qlp Qol.
Import Qq1 QoF QqG Qoz Qby QEx Qvj QwK QPT QoT QPW QAJ Qpy Qa9 QMs QKr QCO Qgk QPP QQh Qow QCu QtL QVW QF7 QmN Qsx Qhj QbY Qem QSF Qww QAw Qf0 Qj5 QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields QIY QG2 QHj.
Import Qbe Qa7 Qum QbM QiZ Q8y QR7 Qsm QiV QoX QgQ Qat QbF QhV Qas Qbc Qkh Qfp Ql5.
Import BBCopy QgZ BBPc Q5Q.
Import QUa QXY QhD Qgp Qcs QzL Qap QaX Qbp QaH Qbu Qab QHs Qjc.
Import SiteTracker.
Import QEy.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import extra.
Import ffi.
Import Base.
Import GasLimit.
Import Submission.
Import panSem.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import Classical.
Import SourceAllocation.
Import Ast.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import list rich_list.
Import Qjv QBv Qwa QfY Qeb Qiq QcE QT Qkz QaF QeG.
Import Qcm FrameIterationWork Qa3 QbS Qam QaQ.
Import QoL QaP QdH QFO QFT QHl QHm QGW QFK QFP QHn QG8 QGn QFQ QAv QAZ QEy QfW Qay QJ QN Qgs QG Qao Qa2 Qar Qee QGh QEG QDn QE7 QFR QGU.
Import QGh QEG QDn QE7 QFR QGU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcE Qas QaF FrameIterationWork Qa3 QaP QaH QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qeb Qbp QT QnK Qoi QoJ Qq6 QiV QhO.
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
Import Qbc.
Import Qa3 Qar Qiq Qkh QaF QfW Qfp Ql5 QfY Qa2 Qbp Qcm QaP QbS Qam Qjv QgZ Qeb.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qay QmV QjF Qna QJ Qab Qao Qng QcE Qpd QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz QcK QkQ.
Import QaF FrameIterationWork QbS.
Import Qu0 QvX QvT QhE.
Import Qeb Qee Qa2 Quv SiteTracker QAM QRW IRBackCapBuilderShift.
Import QdaG QdbW QdNA Qdbc Qdbf Qdbk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Q0m QaM QJ Qab QN.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj QaF Qap Qw7 QJ Qab Qzi QN QG QD3 QFj QH8 QcK Qxd QCp QjJ Qkm Qam.
Import SiteTracker QoQ Qsv Qzv QCi Qar QbF.
Import QJu QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN QAM Qa2i QdbW QjF Qaci QdbX QbgU QbgV Qdl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QT Qil Qap QnN QbF QmV QJ Qab QN QG.
Import QdbY Qdbd Qdkp QdbW QdbX SiteTracker QaM Qa2 Qa2i.
Import Qdkq QAM Qkm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QO0 Qbte Qas QT Qgp Qee Qap QgV QJ Qab QN QG Qar QbgU Qbtw QbF.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QbFQ Qa2 QmV Qdkq Qeel Qeem.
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
Import QT Qgp Qee Qap QJ Qab QN Qa2 Qar Qa7.
Import alignment.
Import SourceSemantics Parameters.
Import QbtU QbtY QcYx QcYz Qbs9 QoL Qi4 QcYy QcZ0 QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QbuT QcZ1 QcZ2 QcZ6 QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq Ql5 QfY Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH QE7 QgZ Qeb Qzk QcE Qee QaQ Qby Qcm QEx Qkz QPT Qj5 QR7 Qdx Qkh Qfp QwK Qa7 Qvj Qa2 Qarr Qgr QmN Qgk QaH Qa3 Qao Qay QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs QbS Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qdc.
Import ProtectedGlobal.
Import Qhy QaX QaT Qam QhI Qar QbY Qat QfS Qa9 Qbe Qgp QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QT QaF QaM Qbu QJ.
Import Qab QN SiteTracker QcLU.
Import QG QA8 QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR Qdkq Qeel Qeem Qdkp Qeen Qeeo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbtS QbtT QT Qgp Qee Qap QaM Qbc QJ QN QG Qa2.
Open Scope N_scope.
Import ListNotations.
Import QbtU QbtY QcYx QcYz Qbs9 QoL Qi4 QcYy QcZ0 QrQ QbgK QSU QWj QcZ8 QcZ9 Qgs Qbu1 Qbtw QbgS QcOJ QgV QcZ7 QbuT QcZ1 QcZ2 QcZ6 QnK QhK QcJ Qsm QiV QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq Ql5 QfY Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc.
Import QUa QXY QcoD QBv QXZ Qbuh QbvA QcMG QcMP QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf QSI QFY QcM1 QcNQ QcNZ QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH QE7 QgZ Qeb Qzk QcE Qee QaQ Qby Qcm QEx Qkz QPT Qj5 QR7 Qdx Qkh Qfp QwK Qa7 Qvj Qa2 Qarr Qgr QmN Qgk QaH Qa3 Qao Qay QaP Qap.
Import FrameIterationWork Qbc.
Import Qbp Qcs QbS Qef Q1E QbCq QbCu QbCt QbCW QbCl QbD0 Qqb QBh Qdc.
Import ProtectedGlobal.
Import Qhy QaX QaT Qam QhI Qar QbY Qat QfS Qa9 Qbe Qgp QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QT QaF QaM Qbu QJ.
Import Qab QN SiteTracker QcLU.
Import QG QA8 QeG QbTZ QfW Q5Q QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR.
Import Qkm QdbW QJu QhE Qab QaM SiteTracker Qdkq Qeel Qeem Qdkp Qeen Qeeo Qeeq.
Import Qees Qeet Qeeu Qeev Qeew Qeex.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
      Theorem YlwV input ctxt s0 k cut(s t:S)n pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock(k+3)s0 in let x:=more 3 s in let y:=more 3 t in clock s<>0 ->YjWC start cut ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<clock y ->Yb4 start x ->YZ x ->YlF x ->Yfx x n ->forall j,source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j -> ((w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)) ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->Qdkq.checked YR(more 3(dec_clock s)) ->exists m l,QGU.frames x l/\QGU.frames y(Datatypes.S l) /\Yfx y m/\m+44998<=n.
Proof.
intros D start x y Tick Prem At On Run Next Time Bank Arena Meter Pot j W NC Which Pc Fetch Check.
refine(YlwU input ctxt s0(k+3)cut x y n pc b D Prem At On Run Next Time Bank Arena Meter Pot j W NC Which Pc Fetch _).
unfold x;rewrite(YjTV 3 s Tick);exact Check.
Qed.
End Qeey.
Module Qeez.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QU QaF QQ QbF QJ Qab QlZ QoQ Qnu QY QN QG Qu0.
Import Qaq QdLM Quv QbS FrameIterationWork Qa2.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Import Base Classical.
Import QAL QFj QhE.
Import SiteTracker Qaq QaV QQ QN Qcs QU Qab.
Import QdLM QdLN.
Import QaF FrameIterationWork QbS.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
Import QdNA Qca Qbc QfQ Qvx Qx8 Qay Qao.
Open Scope hol_string_scope.
Open Scope N_scope.
Theorem YlwW {F} f k(h x t:state 64 F)c args b ls rt:evaluate(YR,h)=(None,t) ->round_check f k=true ->code h=Yi ->reached YR h c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->exists pc,let s:=Ybp(YaZ h)pc in reached YR h Yz s/\fst(evaluate(Yz,s))=None/\eval h stop_test=Some(ValWord(n2w 0)) /\ eval s Yar=Some(ValWord(n2w k)) /\reached Yz s b(set_locals ls(dec_clock x)) /\ x=Ya2 s(n2w k).
Proof.
intros Run Check C R Here En;unfold round_check in Check;apply andb_true_iff in Check as[Check Nd];apply andb_true_iff in Check as[Check Han];apply andb_true_iff in Check as[Check Fin];apply andb_true_iff in Check as[T Gate].
pose proof(call_marked _ _ _ Here)as Q.
destruct(down_dec(invokes f)_ _ _ _ h c x eq_refl Q R)as(v0&V0&R0&F0&P0).
injection V0 as<-.
pose proof(down_left(invokes f)_ T _ _ _ c x R0 C eq_refl Q Fin)as R1.
pose proof(reached_child _ _ _ _ _ _ P0(seq_left_run _ _ _))as P1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q R1)as(w1&G1&I1&F1&P2).
destruct(bool_decide(w1=n2w 0))eqn:Z1;cbn[negb]in I1,F1,P2;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I1);[exact C|reflexivity]].
apply bool_decide_spec in Z1;subst w1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I1)as(w2&_&I2&F2&P3).
destruct(bool_decide(w2=n2w 0))eqn:Z2;cbn[negb]in I2,F2,P3;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I2);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I2)as(pc&Pc&I3&F3&P4).
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I3)as(w3&_&I4&F4&P5).
destruct(bool_decide(w3=n2w 0))eqn:Z3;cbn[negb]in I4,F4,P5;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I4);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I4)as(er&Er&I5&F5&P6).
injection Er as<-.
exists pc;cbv zeta.
change(reached Yz(Ybp(YaZ h)pc)c x)in I5.
set(s:=Ybp(YaZ h)pc)in*.
assert(Cs:code s=Yi)by exact C.
pose proof(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2(reached_trans _ _ _ _ _ _ P3(reached_trans _ _ _ _ _ _ P4(reached_trans _ _ _ _ _ _ P5 P6)))))as Site.
assert(Whole:fst(evaluate(Yz,s))=None).
{ change(fst(evaluate(Yz,s)))with(fst(evaluate(Yz,Ybp(YaZ h)pc)));refine(eq_trans(eq_sym F5)_);refine(eq_trans(eq_sym F4)_);refine(eq_trans(eq_sym F3)_);refine(eq_trans(eq_sym F2)_);refine(eq_trans(eq_sym F1)_).
refine(Ykkg _ _ _ _);refine(eq_trans(eq_sym F0)_).
exact(f_equal fst Run). }
split;[exact Site|split;[exact Whole|split;[exact G1|]]].
assert(Nm:invokes f Yz=false).
{ change(bool_decide(strlit "op_dispatch"=f)=false);destruct(bool_decide(strlit "op_dispatch"=f))eqn:Z;[|reflexivity].
apply bool_decide_spec in Z;subst f;rewrite(proj2(bool_decide_spec _)eq_refl)in Nd;discriminate Nd. }
destruct(down_handled(invokes f)_ T _ _ _ _ _ _ s c x I5 Cs Nm Q Han)as(b0&l0&r0&E0&Hit&P7).
pose proof(Qca.entry_body _ _ _ _ _ _ Cs E0)as Bd.
assert(b0=dispatcher)as ->by(first[exact Bd|exact(eq_sym Bd)]).
destruct E0 as(vs&Args&Look&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s Yar)as[val|]eqn:Fetch;[|discriminate Args];injection Args as<-.
destruct(byte_word _ _ _ Fetch)as(w& ->).
assert(Op:Ya(set_locals l0(dec_clock s))(strlit "op")w).
{ assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(gated_sound(invokes f)_ T k dispatcher(set_locals l0(dec_clock s))c x w Gate Cs)as G9;destruct(G9 Op Q Hit)as(Wk&Xk);clear G9;subst w x.
split;[reflexivity|split;[exact(reached_trans _ _ _ _ _ _ P7(Ybz _ _ _ _ _ _ _ _ _ Hit Here En))|]].
assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity.
Qed.
Lemma YlwX {F}(s t:state 64 F)op f p: (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(p,One)) ->mapped s ->eval s Yar=Some(ValWord op) ->evaluate(Yz,s)=(None,t) ->Yah(fst(evaluate(p,set_locals FEMPTY(dec_clock(Ya2 s op))))).
Proof.
intros R Fn M Fetch Call.
set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Yah(fst(evaluate(p,set_locals FEMPTY(dec_clock en))))).
{ intros z r Run Good.
refine(YAT en z op f p(fun _=>Yah(fst(evaluate(p,set_locals FEMPTY(dec_clock en)))))r R(Yx4 _ _ Fn)eq_refl M _ _ Run Good).
- auto.
- intros y o E H;rewrite E;exact H. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run&_)|(exn&h&Run&_)]).
- exact(Action z _ Run Logic.I).
- exact(Action z _ Run eq_refl).
Qed.
End Qeez.
Module Qef0.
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
Import QbT QaP QeQ Qay QbM Qao QT QN Qds QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Import Qbo.
Section Rules.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Definition work s(p:prog 64)n:=forall r t k,evaluate(p,s)=(r,t) ->YaX r ->source_work YA p s=Some k ->k<=n.
Lemma weaken s p a b:work s p a ->a<=b ->work s p b.
Proof. intros H L r t k E F1 W;exact(N.le_trans _ _ _(H r t k E F1 W)L). Qed.
Lemma ordinary s p n:QbT.Ybq s p n ->work s p n.
Proof. intros H r t k E F1 W;refine(H r t k E _ W);intros ->;contradiction. Qed.
Lemma flat_seq s p q a b:work s p a ->(forall u,evaluate(p,s)=(None,u) ->work u q b) ->work s(Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(Ps _ _ _ L Nt J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L Logic.I J).
pose proof(Q u eq_refl _ _ _ E Nt Hw).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma flat_bind s key sh f args q a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->QbT.Ybq(set_locals ls(dec_clock s))body a) -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->work(set_var key v(set_locals(locals s)z))q b) ->work s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
destruct(andb _ _)eqn:Sh;[|injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;pose proof(Q _ _ _ _ _ En B o2 y h Qe good Hw)as X2 end.
injection W as<-;lazymatch goal with|-?m+_<=_=>change(m+(j+h)<=m+(a+b))end;lia.
Qed.
Lemma flat_call s f args a: (forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) ->work s(panLang.Call(Some(None,None))f args) (YA(panLang.Call(Some(None,None))f args)+a).
Proof.
intros P r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:YaX o).
{ destruct o as[res|];[destruct res|];try exact I;injection E as<- _;exact good. }
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ B Good J)as X.
destruct o as[res|];try destruct res;cbn beta iota in W;injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+a)end;lia.
Qed.
End Rules.
End Qef0.
Module Qef1.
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
Import QU.
Import Ast.
Import string.
Import panProps.
Import QT QN.
Local Opaque Yi guestAst.
Import QAY.
Local Opaque evaluate.
Import QaP Qkn Qay Qao.
Import Parameters.
Import QdS Qre QbM.
Definition YlwY:N:=101637611.
Lemma YlwZ {F}(s:state 64 F)size k:size<=scratchEnd-scratchStart ->Ya s(strlit "n") (n2w size) ->source_work YA(Yh guestFn_memzero)s=Some k ->k<=YlwY.
Proof.
intros Bound Nn W.
change(size<=12509184)in Bound.
pose proof(YaE8 YA _ _ _ s k(proj2 memory_loop_prices)W).
pose proof(Ya0g _ s size(proj2 actual_scans)ltac:(change(size+32<18446744073709551616);lia)Nn)as T.
rewrite Ya0h in T.
unfold YlwY;lia.
Qed.
Lemma Ylwa {F}(s t:state 64 F)dst len base size k:code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->size<=scratchEnd-scratchStart ->evaluate(YHF dst len,s)=(None,t) ->source_work YA(YHF dst len)s=Some k ->k<=YA(YHF dst len)+YlwY.
Proof.
intros C D N Fit E W.
rewrite YaO in W;rewrite evaluate_eqn in E.
cbn[YHF evaluate_body extra.OPT_MMAP]in E;cbn[YHF work_layer]in W;unfold YgK in W;cbn[extra.OPT_MMAP]in W;rewrite D,N in E,W.
cbn[option.OPTION_BIND Basics.compose]in E,W;unfold lookup_code in E,W;rewrite C,Y0m in E,W;destruct(_&&_)%bool in E,W;[|discriminate E].
destruct(clock s=?0)in E,W;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E,W end.
destruct(evaluate(Yh guestFn_memzero,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(Yaz YA(Yh guestFn_memzero)entry)as[j J].
rewrite J in W;change(Some(YA(YHF dst len)+(j+0))=Some k)in W.
injection W as<-;rewrite N.add_0_r;apply N.add_le_mono_l;exact(YlwZ entry size j Fit eq_refl J).
Qed.
Import Qam QaB QaeJ.
Lemma zero_tail {F}(s t:state 64 F)dst len base size k rv:code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->size<=scratchEnd-scratchStart ->evaluate(YdFq dst len,s)=(Some(panSem.Return rv),t) ->source_work YA(YdFq dst len)s=Some k ->k<=YA(YHF dst len)+YlwY+32.
Proof.
intros C D N Fit E W.
destruct(YaG(YHF dst len)_ _ _ _ eq_refl E)as(u&Clear&Rest).
destruct(YaG(panLang.Store(YfP(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
destruct(Yaz YA(YHF dst len)s)as[j J].
pose proof(Ylwa s u dst len base size j C D N Fit Clear J)as H.
rewrite YaO in W,J;unfold YdFq in W;cbn[work_layer]in W;rewrite Clear,Store,J in W.
change(Some(1+(j+(1+(YA(panLang.Store(YfP(strlit "ev")32) (Var Local(strlit "nlen")))+YA(panLang.Return(panLang.Const(n2w 0)))))))=Some k)in W.
assert(Eq:1+(j+(1+(YA(panLang.Store(YfP(strlit "ev")32) (Var Local(strlit "nlen")))+YA(panLang.Return(panLang.Const(n2w 0))))))=k)by congruence.
assert(Cost:YA(panLang.Store(YfP(strlit "ev")32) (Var Local(strlit "nlen")))+YA(panLang.Return(panLang.Const(n2w 0)))<=30)by(vm_compute;discriminate).
lia.
Qed.
End Qef1.
Module Qef2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre QQ Qap Qar Qao.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT QZ Qbr Qc9 Qjf.
Local Opaque evaluate.
Import QakI QaZ Qre QakK QaG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre QQ Qap Qar Qao.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT QZ Qbr Qc9 Qjf QakI QaZ Qre QakK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre QQ Qap Qar Qao.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT QZ Qbr Qc9 Qjf QaG.
Import Qef1 Qay QbM QBT.
Lemma Ylwb {F} p q(s u:state 64 F)j l k:evaluate(p,s)=(None,u) ->source_work YA p s=Some j ->source_work YA q u=Some l ->source_work YA(Seq p q)s=Some k ->k=1+(j+l).
Proof.
intros P J L K;rewrite YaO in J,L,K;cbn[work_layer]in K;rewrite P,J,L in K.
change(Some(1+(j+l))=Some k)in K;congruence.
Qed.
Lemma Ylwc {F}(s t:state 64 F)ev(fp sp base cap nc:word 64):mapped s ->YH ev ->YF s ev ->YZ s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->forall k,source_work YA reserve_and_clear s=Some k ->k<=YlwY+2048.
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
destruct(Ya5 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya5 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Yddc s u _ fp sp(nc-cap)%w(proj1 M)Arena Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Active).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YI _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Yhb 24)=Some(ValWord base)).
{ apply(Yfl u ev);[exact Ev|apply(Ycr u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yl;rewrite Mu;exact Base]. }
unfold slack_start;remember(Yhb 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
intros k W.
destruct(Yaz YA(Yddb capacity_delta)s)as(a&A).
destruct(Yaz YA(Seq(YHF slack_start capacity_delta)install_capacity)u)as(b&B).
destruct(Yaz YA(YHF slack_start capacity_delta)u)as(c&C).
destruct(Yaz YA install_capacity v)as(d&J).
pose proof(Ylwb _ _ _ _ _ _ _ Alloc A B W)as X.
pose proof(Ylwb _ _ _ _ _ _ _ Clear C J B)as Y.
pose proof(Ylwa u v slack_start capacity_delta(base+cap)%w amount c(proj1 Mapped)D Count ltac:(change scratchEnd with 2965299200;lia)Clear C)as Z.
assert(AA:a<=1920).
{ pose proof(YMb YA 4(Yddb capacity_delta)_ ltac:(vm_compute;reflexivity)s a(proj1 M)A)as R;eapply N.le_trans;[exact R|vm_compute;discriminate]. }
assert(JJ:d<=24).
{ pose proof(YMb YA 0 install_capacity _ ltac:(vm_compute;reflexivity)v d(proj1(YI _ _ _ _ Clear Mapped))J)as R;eapply N.le_trans;[exact R|vm_compute;discriminate]. }
assert(G:YA(YHF slack_start capacity_delta)<=38)by(vm_compute;discriminate).
lia.
Qed.
End Qef2.
Module Qef3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qap Qar Qao Qaj.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT Qbg QZ.
Local Opaque evaluate.
Import Q4R QaZ QakK QakN QaG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qap Qar Qao Qaj.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qbg QZ Q4R QaZ QakK QaC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qap Qar Qao Qaj.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qbg QZ Q4R QakN QaG Qef1 Qef2 Qay QbM.
Definition Ylwd {F}(s:state 64 F)p n:=forall k,source_work YA p s=Some k->k<=n.
Lemma Ylwe {F}(s:state 64 F)x e p(v:word 64)n m:eval s e=Some(ValWord v) ->YA(Dec x One e p)+m<=n ->Ylwd(set_var x(ValWord v)s)p m ->Ylwd s(Dec x One e p)n.
Proof.
intros D C H k W;destruct(Yaz YA p(set_var x(ValWord v)s))as(j&J).
specialize(H j J);rewrite YaO in W,J;cbn[work_layer]in W;rewrite D in W.
unfold set_var in J;rewrite J in W.
destruct(bool_decide _)eqn:E in W;[|assert(One=shape_of(ValWord v))as Eq by reflexivity;rewrite(proj2(bool_decide_spec _)Eq)in E;discriminate].
change(Some(YA(Dec x One e p)+j)=Some k)in W.
assert(YA(Dec x One e p)+j=k)by congruence;lia.
Qed.
Lemma seq_here {F}(s u:state 64 F)p q a b n:evaluate(p,s)=(None,u) ->1+(a+b)<=n ->Ylwd s p a ->Ylwd u q b ->Ylwd s(Seq p q)n.
Proof.
intros E L P Q k W;destruct(Yaz YA p s)as(j&J);destruct(Yaz YA q u)as(l&K).
rewrite(Ylwb _ _ _ _ _ _ _ E J K W);specialize(P j J);specialize(Q l K);lia.
Qed.
Theorem Ylwf {F}(s t:state 64 F)ev(fp sp base cap newlen:word 64):mapped s ->YH ev ->YF s ev ->YZ s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->Ylwd s growth_arm(YlwY+2304).
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya5 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
assert(Aa:YZ after)by(unfold after,choice_state;destruct(_<? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yl after ev 24=Word base)by(unfold Yl;rewrite(f_equal fst Same:memory after=memory s);exact Base).
change(Ylwd s(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear)) (YlwY+2304)).
refine(Ylwe s cap_name initial_capacity(Seq growth_choice reserve_and_clear)d(YlwY+2304) (YlwY+2200) (doubled_capacity s cap Cap)ltac:(vm_compute;discriminate)_).
refine(seq_here en after growth_choice reserve_and_clear 128(YlwY+2048) (YlwY+2200)Choose ltac:(vm_compute;discriminate)_ _).
- intros j J.
change(source_work YA(If(Cmp Lower(Var Local cap_name)(Var Local(strlit "nlen"))) (Assign Local cap_name(Op Add[Var Local(strlit "nlen");panLang.Const(n2w 1024)]))panLang.Skip)en=Some j)in J.
rewrite YaO in J;cbn[work_layer]in J.
destruct(eval en _)as[x|]in J;try destruct x in J;repeat match type of J with context[match ?y with Word _=>_|_=>_ end]=>destruct y in J end;try destruct(negb _)in J;vm_compute in J;injection J as<-;vm_compute;discriminate.
- exact(Ylwc after u ev fp sp base cap nc Ma Fr ltac:(unfold YF;rewrite Gl;exact Active)Aa ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest).
Qed.
End Qef3.
Module Qef4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qap Qar Qao QaB.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT Qa1 Qbg QZ Qbr Qc9 Qjf QmU QaBF Qi9.
Local Opaque evaluate.
Import Q4R QaG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qap Qar Qao QaB.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qa1 Qbg QZ Qbr Qc9 Qjf QmU QaBF Qi9 Q4R.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qap Qar Qao QaB.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qa1 Qbg QZ Qbr Qc9 Qjf QmU QaBF Qi9 Q4R QaG Qef1 Qay QbM Qarg Qef3.
Theorem Ylwg {F}(s t:state 64 F)ev(base len cap size:N)rv:mapped s ->YH ev ->YF s ev ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->Ylwd s Ydm 203280000.
Proof.
intros M Fr Ev Base Len Cap Size NZ Floor Enough Limit Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split.
eapply seq_here with(u:=s)(a:=64)(b:=203279900).
- rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity.
- vm_compute;discriminate.
- intros j J;rewrite YaO in J;cbn[work_layer]in J;rewrite Guard in J;vm_compute in J;injection J as<-;vm_compute;discriminate.
- unfold expansion_decls.
eapply Ylwe with(v:=n2w len)(m:=203279850);[exact(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)|vm_compute;discriminate|].
eapply Ylwe with(v:=n2w cap)(m:=203279800);[exact(Yfl s ev 40 _ Ev(Ycr s ev 40 M Fr ltac:(lia)eq_refl)Cap)|vm_compute;discriminate|].
rewrite expansion_split,YbZd in Run by(rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Yhb 40)=Some v2)in R2.
rewrite(Yfl s ev 40 _ Ev(Ycr s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y9n "len" "expand_by")=Some v3)in R3.
rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
eapply Ylwe with(v:=n2w(len+size))(m:=203279750).
{ change(eval cstate(Y9n "len" "expand_by")=Some(ValWord(n2w(len+size))));rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w;reflexivity. }
{ vm_compute;discriminate. }
change(Ylwd entry capacity_body 203279750);unfold capacity_body.
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbZd in B3 by(rewrite YYX by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Yfl entry ev 24 _ Ev(Ycr s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Yhb 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(proj1(proj2 Fr))as Roof.
change(w2n ev+280<=2965299200)in Roof.
eapply seq_here with(u:=entry)(a:=101640000)(b:=101638000).
{ rewrite YYX by exact Test;rewrite evaluate_eqn;reflexivity. }
{ vm_compute;discriminate. }
{
intros j J;rewrite YaO in J;cbn[work_layer]in J;rewrite Test in J.
vm_compute in J;injection J as<-;vm_compute;discriminate.
}
intros j J.
pose proof(zero_tail entry u3 clear_address expand_quantity(n2w(base+len))size j rv(proj1 M)A Sz ltac:(change scratchEnd with 2965299200;lia)B3 J)as T.
eapply N.le_trans;[exact T|vm_compute;discriminate].
Qed.
Theorem Ylwh {F}(s t:state 64 F)ev(base len cap size:N)(fp sp:word 64)rv:mapped s ->YH ev ->YF s ev ->YZ s ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->cap<len+size ->len+size+1024<dimword 64 ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->Ylwd s Ydm 203280000.
Proof.
intros M Fr Ev Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split.
eapply seq_here with(u:=s)(a:=64)(b:=203279900).
- rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity.
- vm_compute;discriminate.
- intros j J;rewrite YaO in J;cbn[work_layer]in J;rewrite Guard in J;vm_compute in J;injection J as<-;vm_compute;discriminate.
- unfold expansion_decls.
eapply Ylwe with(v:=n2w len)(m:=203279850);[exact(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)|vm_compute;discriminate|].
eapply Ylwe with(v:=n2w cap)(m:=203279800);[exact(Yfl s ev 40 _ Ev(Ycr s ev 40 M Fr ltac:(lia)eq_refl)Cap)|vm_compute;discriminate|].
rewrite expansion_split,YbZd in Run by(rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Yhb 40)=Some v2)in R2.
rewrite(Yfl s ev 40 _ Ev(Ycr s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y9n "len" "expand_by")=Some v3)in R3.
rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
eapply Ylwe with(v:=n2w(len+size))(m:=203279750).
{ change(eval cstate(Y9n "len" "expand_by")=Some(ValWord(n2w(len+size))));rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w;reflexivity. }
{ vm_compute;discriminate. }
change(Ylwd entry capacity_body 203279750);unfold capacity_body.
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaG(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
pose proof Branch as Br. rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
destruct(Ye2O entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev Arena Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as(Pm&ActiveM&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Yfl mid ev 24 _ ActiveM(Ycr mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Yhb 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(proj1(proj2 Fr))as Roof.
change(w2n ev+280<=2965299200)in Roof.
eapply seq_here with(u:=mid)(a:=101640000)(b:=101638000).
{ exact Br. }
{ vm_compute;discriminate. }
{ pose proof(Ylwf entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev Arena Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as Growth.
intros j J;rewrite YaO in J;cbn[work_layer]in J;rewrite Test in J.
destruct(Yaz YA growth_arm entry)as(l&Lw).
specialize(Growth l Lw);rewrite YaO in Lw;(change(Yix(YA(If expansion_cond growth_arm panLang.Skip))(work_layer YA(source_work YA)growth_arm entry)=Some j)in J;rewrite Lw in J).
assert(YA(If expansion_cond growth_arm panLang.Skip)+l=j)by exact(f_equal(fun v=>match v with Some x=>x|None=>0 end)J).
assert(YA(If expansion_cond growth_arm panLang.Skip)<=64)by(vm_compute;discriminate);unfold YlwY in Growth;lia.
}
intros j J.
pose proof(zero_tail mid u3 clear_address expand_quantity(n2w(base+len))size j rv(proj1 Mm)A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)ltac:(change scratchEnd with 2965299200;lia)Tail J)as T.
eapply N.le_trans;[exact T|vm_compute;discriminate].
Qed.
End Qef4.
Module Qef5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qay Qbe Qa7.
Import SourceSemantics.
Import FrameIterationWork.
Import Qdx Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qar Qa3 QR7 Qfp Qkh.
Import Ast.
Import QT QN QU QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby Qay.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU QZ Qap QQ QbD Qbv Qar Qa7 Qgp Qvj Qb1 Qbe Qa2 Qarr QJ Qco.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QT QN QQ QZ Qgk QaH QJ Qa3 Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QQ QbCq QbCu Qi9 QbD QbCt Qar Qbv QbCW QbCl.
Import QbD0 ProtectedGlobal.
Import QfW Qqb Q4R Qef3 Qef4 Qay QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ylwi {F}(u z:state 64 F)ev rec amount rv:mapped u ->YH ev ->w2n rec+104<=w2n ev ->YZ u ->Yad u ev ->YaE u ev rec ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->Ylwd u Ydm 203280000.
Proof.
intros M Fr Gap Arena Buf Sx Arg Small Run.
pose proof Sx as(St&Bx&Rx).
pose proof St as(V&Cur&Empty& (b0&h0&cap&fp&top&_&_&_&_&_&_&_&Sp&Fp&_&Order&Before)).
pose proof Buf as(fp' &Fp' &Floor&Length&Cap);rewrite Fp in Fp';injection Fp' as<-.
pose proof Bx as(bb&cc&top' &Bb&Cc&T&Tr&Side);rewrite Sp in T;injection T as<-.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
destruct(classic(amount=n2w 0))as[Z|NZ].
- subst amount;intros j J.
assert(Guard:eval u(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[expand_quantity eval];rewrite Arg;reflexivity. }
rewrite expansion_split,YaO in J;cbn[work_layer]in J;rewrite Guard in J.
rewrite(evaluate_eqn(If _ _ _))in J;cbn[evaluate_body]in J;rewrite Guard in J.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in J;cbn iota in J.
rewrite evaluate_eqn in J;cbn[evaluate_body eval]in J;destruct(_<=?_)in J;vm_compute in J;injection J as<-;vm_compute;discriminate.
- set(mem:=load_table(memory u)ev 24)in*;set(len:=load_table(memory u)ev 32)in*;set(cp:=load_table(memory u)ev 40)in*.
assert(Bm:Yl u ev 24=Word(n2w(w2n mem)))by(rewrite n2w_w2n;apply Ybx).
assert(Ln:Yl u ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybx).
assert(Cp:Yl u ev 40=Word(n2w(w2n cp)))by(rewrite n2w_w2n;apply Ybx).
assert(Sz':Ya u(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ':n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cp))as[Within|Grow].
+assert(Lim:w2n mem+w2n cp<=w2n ev)by lia.
exact(Ylwg u z ev(w2n mem)(w2n len)(w2n cp)(w2n amount)rv M Fr V Bm Ln Cp Sz' NZ' Floor Within Lim Run).
+assert(Safe:w2n len+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exact(Ylwh u z ev(w2n mem)(w2n len)(w2n cp)(w2n amount)fp top rv M Fr V Arena Bm Ln Cp Sz' NZ' Fp Sp Order Before Floor Cap Grow Safe Run).
Qed.
End Qef5.
Module Qef6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qi9 Qap QAb QQ Qbe QJ QN QG QHv Qak Qqb Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QvE Qmx Qao QaC QaZ Q4R Qu0 Qef5 Qef0.
Lemma Ylwj {F}(start e x:state 64 F)ev rec args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e x ev rec ->reached QG.entry_call start(panLang.Call(Some(None,None))(strlit "extend_memory")args)x ->Qef0.work x(panLang.Call(Some(None,None))(strlit "extend_memory")args) (YA(panLang.Call(Some(None,None))(strlit "extend_memory")args)+203280000).
Proof.
intros M Fr Gap(Bk&Buf&Arena)Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
apply Qef0.flat_call;intros p ls rt Enter r z k Run Fl W.
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Re:reached QG.entry_call start Ydm u)by(eapply reached_child;[exact Hit|econstructor;exact Enter]).
destruct(Ys4 start u(proj1 M)Re)as(amount&Arg&Small).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Ylwi u z ev rec amount rv Mx Fr Gap Arena Buf(proj1 Bk)Arg Small Run k W).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Safe:@YEX F Ydm).
{ apply(YBJ _(@Yn9 F 6));vm_compute;reflexivity. }
exfalso;exact(Safe u z ex(proj1 Mx)Run).
- exfalso;rewrite expansion_split in Run.
destruct(Ya5 _ _ _ _ Run)as(x1&_&R1);unfold expansion_decls in R1.
destruct(Yd3 _ _ _ _ _ _ R1)as(v1&x2&_&R2&_).
destruct(Yd3 _ _ _ _ _ _ R2)as(v2&x3&_&R3&_).
destruct(Yd3 _ _ _ _ _ _ R3)as(v3&x4&_&R4&_).
exact(ends_here_sound capacity_body _ x4 ltac:(vm_compute;reflexivity)R4).
Qed.
End Qef6.
Module Qef7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qfa.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH Q3J QO8 QT Ql5 Qap QaV QQ Qbe Qaq QJ QN QG QdU QJU QHv Qak Qqb Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma slot_call {F}(x z e:state 64 F)ev rec f args p ls rt r:f=strlit "stack_pop" \/f=strlit "charge_gas" ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ykx e x ev rec ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ykx e z ev rec.
Proof.
intros Name Mx Fr Gap(Bk&Bf&Ba)Enter Body Fl.
assert(K:forall key,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ exact(copy_keys x z f args p ls rt r ltac:(tauto)Mx Enter Body). }
pose proof(proj1(proj1(proj1 Bk)))as Vx.
set(site:=panLang.Call(Some(None,None))f args).
assert(Eff:YcN f=true)by(destruct Name as[->| ->];reflexivity).
assert(Here:YJ site f args)by(split;reflexivity).
split;[exact(Yli site x e ev rec site f args Mx Fr Gap Eff Here x p ls rt r z(reached_root _ _)Bk Enter Body Fl)|split].
- apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
destruct Name as[->| ->].
+pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
+exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
Qed.
End Qef7.
Module Qef8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap QQ Qbe QJ QN QG QHv Qqb Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qao Qbf Qbx Qef7 Qef0 QbM Qay QbT QmX.
Local Opaque source_work.
Section Bind.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Lemma Ylwk s key sh f args q a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->QbT.Ybq(set_locals ls(dec_clock s))body a) -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->work(set_var key v(set_locals(locals s)z))q b) ->work s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
destruct(andb _ _)eqn:Sh;[|injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
apply andb_true_iff in Sh as[A1 A2];apply bool_decide_spec in A1,A2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;pose proof(Q _ _ _ _ _ En B A1 A2 o2 y h Qe good Hw)as X2 end.
injection W as<-;lazymatch goal with|-?m+_<=_=>change(m+(j+h)<=m+(a+b))end;lia.
Qed.
Lemma Ylwl s f args body ls rt a:mapped s ->YaI YoX f=Some a ->QJ.entry_call s f args body ls rt ->QbT.Ybq(set_locals ls(dec_clock s))body a.
Proof.
intros M A(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
exact(YHQ _ ps b sh a D A(set_locals _(dec_clock s))r t k(M:mapped(set_locals _(dec_clock s)))E Nt W).
Qed.
Lemma Ylwm start e s key sh f args q ev rec a b:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(DecCall key sh f args q)s ->YaI YoX f=Some a ->(f=strlit "stack_pop" \/arithmetic_reader 12 f=true) -> (forall u,reached QG.entry_call start q u ->Ykx e u ev rec ->work u q b) ->work s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros M Fr Gap B Hit A Kind Rest.
pose proof(path_mapped _ _ _ _ M Hit)as Ms.
refine(Ylwk _ _ _ _ _ _ a b(fun p ls rt=>Ylwl s f args p ls rt a Ms A)_).
intros p ls rt v z Entry Run Sh Rt.
apply Rest.
- eapply reached_child;[exact Hit|econstructor;eassumption].
- destruct Kind as[Pop|Read].
+exact(slot_call s z e ev rec f args p ls rt _(or_introl Pop)Ms Fr Gap B Entry Run Logic.I).
+destruct Entry as(vs&_&D&_);rewrite(proj1 Ms)in D.
apply(YFs e s _ ev rec);[|exact B].
exact(Yb3 12 f Read vs p ls rt D(set_locals ls(dec_clock s))z _(proj1 Ms)Run).
Qed.
End Bind.
End Qef8.
Module Qef9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap QQ Qbe QJ QN QG QHv Qqb Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qao Qjy Qef6 Qef7 Qef8 Qef0 QbM Qay.
Section Rules.
Context {F:Type}.
Implicit Types s e start:state 64 F.
Lemma Ylwn start e s ev rec args q n:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")args)q)s -> (forall u,reached QG.entry_call start q u ->Ykx e u ev rec ->work u q n) ->work s(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")args)q) (1+((YA(panLang.Call(Some(None,None))(strlit "charge_gas")args)+33)+n)).
Proof.
intros M Fr Gap B Hit Rest.
pose proof(path_mapped _ _ _ _ M Hit)as Ms.
apply Qef0.flat_seq.
- apply Qef0.flat_call;intros p ls rt Entry.
apply ordinary;refine(Ylwl s _ _ p ls rt 33 Ms _ Entry);vm_compute;reflexivity.
- intros u Run;apply Rest;[eapply reached_child;[exact Hit|exact(seq_right_run _ _ _ _ Run)]|].
destruct(Qjy.call_none _ _ _ _ Run)as(p&ls&rt&v&z&Entry&E& ->).
exact(slot_call s z e ev rec _ args p ls rt _(or_intror eq_refl)Ms Fr Gap B Entry E Logic.I).
Qed.
Theorem Ylwo start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Yh guestFn_charge_with_memory)s ->work s(Yh guestFn_charge_with_memory)203281000.
Proof.
intros M Fr Gap B Hit;unfold Yh in Hit|-*;cbn[guestFn_charge_with_memory body]in Hit|-*.
eapply weaken;[eapply Ylwm with(a:=470)(b:=203280400);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
intros x X Bx.
eapply weaken;[eapply Ylwm with(a:=13)(b:=203280300);[exact M|exact Fr|exact Gap|exact Bx|exact X|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
intros y Y By.
eapply weaken;[eapply Ylwn with(n:=203280200);[exact M|exact Fr|exact Gap|exact By|exact Y|]|vm_compute;discriminate].
intros z Z Bz.
eapply weaken;[eapply Qef0.flat_seq with(b:=40);[exact(Ylwj start e z ev rec _ M Fr Gap Bz(reached_child _ _ _ _ _ _ Z(seq_left_run _ _ _)))|]|vm_compute;discriminate].
intros u _ r t k E L W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate.
Qed.
End Rules.
End Qef9.
Module QefA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap QQ Qbe QJ QN QG QHv Qqb Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qao Qjy Qef6 Qef8 Qef0 QbM QbDY Qef9 Qa8 Qbx QmX.
Section Output.
Context {F:Type}.
Implicit Types s e start:state 64 F.
Lemma small_rest s p n:mapped s -> (match Yda(YaI YoX)p with Some j=>j<=?n|None=>false end)=true ->work s p n.
Proof.
intros M H;destruct(Yda _ _)as[j|]eqn:Q;[|discriminate H];apply N.leb_le in H.
apply ordinary;intros r t k E Nt W.
exact(N.le_trans _ _ _(YdY _ YHQ p j Q s r t k M E Nt W)H).
Qed.
Lemma after_clear start e s ev rec args q:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Seq(panLang.Call(Some(None,None))(strlit "extend_memory")args)q)s -> (match Yda(YaI YoX)q with Some j=>j<=?2000|None=>false end)=true ->work s(Seq(panLang.Call(Some(None,None))(strlit "extend_memory")args)q) (1+((YA(panLang.Call(Some(None,None))(strlit "extend_memory")args)+203280000)+2000)).
Proof.
intros M Fr Gap B Hit Small.
apply Qef0.flat_seq.
- exact(Ylwj start e s ev rec _ M Fr Gap B(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))).
- intros u E;exact(small_rest u q _(YI _ _ _ _ E(path_mapped _ _ _ _ M Hit))Small).
Qed.
Lemma Ylwp start e s ev rec args q:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Seq(panLang.Call(Some(None,None))(strlit "charge_with_memory")args)q)s -> (match Yda(YaI YoX)q with Some j=>j<=?2000|None=>false end)=true ->work s(Seq(panLang.Call(Some(None,None))(strlit "charge_with_memory")args)q) (1+((YA(panLang.Call(Some(None,None))(strlit "charge_with_memory")args)+203281000)+2000)).
Proof.
intros M Fr Gap B Hit Small.
apply Qef0.flat_seq.
- apply Qef0.flat_call;intros p ls rt En.
destruct(YfLY s args p ls rt(path_mapped _ _ _ _ M Hit)En)as(-> &_).
refine(Ylwo start e(set_locals ls(dec_clock s))ev rec M Fr Gap B _);eapply reached_child;[eapply reached_child;[exact Hit|apply seq_left_run]|econstructor;exact En].
- intros u E;exact(small_rest u q _(YI _ _ _ _ E(path_mapped _ _ _ _ M Hit))Small).
Qed.
Theorem Ylwq start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Yh guestFn_op_return)s ->work s(Yh guestFn_op_return)203284000.
Proof.
intros M Fr Gap B Hit;unfold Yh in Hit|-*;cbn[guestFn_op_return body]in Hit|-*.
eapply weaken;[eapply Ylwm with(a:=33)(b:=203283900);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
intros x X Bx.
eapply weaken;[eapply Ylwm with(a:=33)(b:=203283800);[exact M|exact Fr|exact Gap|exact Bx|exact X|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
intros y Y By.
eapply weaken;[eapply Ylwm with(a:=470)(b:=203283200);[exact M|exact Fr|exact Gap|exact By|exact Y|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
intros z Z Bz.
eapply weaken;[eapply Ylwn with(n:=203283100);[exact M|exact Fr|exact Gap|exact Bz|exact Z|]|vm_compute;discriminate].
intros u U Bu.
eapply weaken;[eapply after_clear;[exact M|exact Fr|exact Gap|exact Bu|exact U|vm_compute;reflexivity]|vm_compute;discriminate].
Qed.
Theorem Ylwr start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Yh guestFn_op_revert)s ->work s(Yh guestFn_op_revert)203284000.
Proof.
intros M Fr Gap B Hit;unfold Yh in Hit|-*;cbn[guestFn_op_revert body]in Hit|-*.
eapply weaken;[eapply Ylwm with(a:=33)(b:=203283900);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
intros x X Bx.
eapply weaken;[eapply Ylwm with(a:=33)(b:=203283800);[exact M|exact Fr|exact Gap|exact Bx|exact X|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
intros y Y By.
eapply weaken;[eapply Ylwm with(a:=470)(b:=203283200);[exact M|exact Fr|exact Gap|exact By|exact Y|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
intros z Z Bz.
eapply weaken;[eapply Ylwn with(n:=203283100);[exact M|exact Fr|exact Gap|exact Bz|exact Z|]|vm_compute;discriminate].
intros u U Bu.
eapply weaken;[eapply after_clear;[exact M|exact Fr|exact Gap|exact Bu|exact U|vm_compute;reflexivity]|vm_compute;discriminate].
Qed.
Theorem Ylws start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Yh guestFn_op_mstore)s ->work s(Yh guestFn_op_mstore)203284000.
Proof.
intros M Fr Gap B Hit;unfold Yh in Hit|-*;cbn[guestFn_op_mstore body]in Hit|-*.
eapply weaken;[eapply Ylwm with(a:=33)(b:=203283900);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
intros x X Bx.
eapply weaken;[eapply Ylwm with(a:=33)(b:=203283800);[exact M|exact Fr|exact Gap|exact Bx|exact X|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
intros y Y By.
eapply weaken;[eapply Ylwp;[exact M|exact Fr|exact Gap|exact By|exact Y|vm_compute;reflexivity]|vm_compute;discriminate].
Qed.
Theorem Ylwt start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Yh guestFn_op_mstore8)s ->work s(Yh guestFn_op_mstore8)203284000.
Proof.
intros M Fr Gap B Hit;unfold Yh in Hit|-*;cbn[guestFn_op_mstore8 body]in Hit|-*.
eapply weaken;[eapply Ylwm with(a:=33)(b:=203283900);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
intros x X Bx.
eapply weaken;[eapply Ylwm with(a:=33)(b:=203283800);[exact M|exact Fr|exact Gap|exact Bx|exact X|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
intros y Y By.
eapply weaken;[eapply Ylwp;[exact M|exact Fr|exact Gap|exact By|exact Y|vm_compute;reflexivity]|vm_compute;discriminate].
Qed.
End Output.
End QefA.
Module QefB.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QaF QQ QbF QJ Qab QlZ QoQ QY QN QG Qu0.
Import QdLM Quv QbS FrameIterationWork Qa2.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK QSs Qoj Qf1.
Import Base Classical.
Import Qav Qoj Qf1 QAL QFj QhE.
Import SiteTracker QQ QN Qcs Qab.
Import QdLM QdLN.
Import QaF FrameIterationWork QbS.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
Import QTD QXN QdNA Qca Qbc QfQ.
Open Scope hol_string_scope.
Open Scope N_scope.
Import QgJ Qeez QtY Qef0 QefA QHv Qap QjS.
  Definition Ylwu(p:prog 64):bool:=existsb(fun q=>match q with panLang.Raise _ _=>true|_=>false end)(ep_subs p).
Definition identifies f(p:prog 64):bool:=YlQ f p&&Bool.eqb(Ylwu p)(Ylwu(bodyof f)).
Lemma identifies_digest f p:identifies f p=true ->Yj2 p(bodyof f)=true.
Proof. unfold identifies;rewrite andb_true_iff;intros[H _];exact(Ysw _ _ H). Qed.
Definition is_selected f k:bool:=round_check f k&&forallb(YqG[f](identifies f)(YmW f))(functions guestAst) &&Qav.excludes_site(identifies f)(YmW f)YR&&forallb(YaD(fun p=>Yj2 p(bodyof f))(in_list(YY8(bodyof f))))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Yj2 p(bodyof f))(in_list(YY8(bodyof f))))(YBP(bodyof f)) &&forallb(in_list(YY8(bodyof f)))(ep_callees(bodyof f)) &&identifies f(bodyof f).
Section Rounds.
Context {F:Type}.
Theorem selected_budget(start h t en:state 64 F)f k p n ev rec:mapped start ->mapped h ->reached QG.entry_call start YR h ->evaluate(YR,h)=(None,t) ->YH ev ->w2n rec+104<=w2n ev ->Ykx h h ev rec ->is_selected f k=true -> (exists cost,Ygr(n2w k)dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(p,One)) ->reached YR h dispatcher en -> (forall s,reached dispatcher en p s ->Ykx h s ev rec ->reached QG.entry_call start p s ->Qef0.work s p n) ->YaW dispatcher en(f,n).
Proof.
intros M Mh At Done Fr Gap B Ck Route Fn There Price ps q sh D.
cbn[fst]in D;rewrite Fn in D;injection D as<- <- <-.
assert(Bd:p=bodyof f)by(unfold bodyof;rewrite Fn;reflexivity).
subst p;cbn[snd];intros z r u j Z Mz Eval _ W.
pose proof(reached_trans _ _ _ _ _ _ There Z)as Rz.
pose proof(proj1 Mh)as Ch;unfold is_selected in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](identifies f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(identifies_digest _ _ F4)))as ->.
destruct(YlwW f k h y t c args(bodyof f)ls rt Done Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
assert(Empty:ls=FEMPTY).
{ destruct En as(vs&_&L&_);unfold lookup_code in L;rewrite Cy,Fn in L;destruct(_&&_)%bool in L;[exact(eq_sym(f_equal(fun v=>match v with Some(_, (a,_))=>a|None=>FEMPTY end)L))|discriminate L]. }
subst y ls.
set(d:=Ybp(YaZ h)pc)in*.
refine(Price _ Z(YFs h h(set_locals FEMPTY(dec_clock(Ya2(Ybp(YaZ h)pc)(n2w k))))ev rec eq_refl B) (reached_trans _ _ _ _ _ _ At Rz)r u j Eval _ W).
destruct(evaluate(Yz,d))as[o fin]eqn:Call;cbn[fst]in Whole;subst o.
pose proof(YlwX d fin _ f _ Route Fn Mh Fetch Call)as Flow.
rewrite Eval in Flow;destruct r;[exact Flow|exact Logic.I].
Qed.
End Rounds.
End QefB.
Module QefC.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QbF QJ Qab QlZ QoQ QN Qu0.
Import QdLM Quv FrameIterationWork Qa2.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Import Base Classical.
Import QAL QFj QhE.
Import SiteTracker QN Qcs Qab.
Import QdLM QdLN.
Import FrameIterationWork.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
Import QdNA Qbc.
Open Scope hol_string_scope.
Open Scope N_scope.
Import QefB.
Lemma Ylwv:is_selected(strlit "op_mcopy")94=true.
Proof. vm_compute;reflexivity. Qed.
End QefC.
Module QefD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap QQ Qbe QJ QN QG QHv Qqb Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qao Qjy Qef6 Qef8 Qef0 QbM Qef9 Qa8 Qbx QmX.
Definition economical:=YoX|+ (strlit "memzero",QdVN.zero) |+ (strlit "memcpy",QdVN.copy).
Lemma economical_ok {F}:@Ydq F(YaI economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaI in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as<-;exact(QdVN.YZS F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+subst f;injection Lookup as<-;exact(QdVN.zero_bound F ps p sh Decl).
+exact(YHQ _ _ _ _ _ Decl Lookup).
Qed.
Section Output.
Context {F:Type}.
Implicit Types s e start:state 64 F.
Lemma small_rest s p n:mapped s -> (match Yda(YaI economical)p with Some j=>j<=?n|None=>false end)=true ->work s p n.
Proof.
intros M H;destruct(Yda _ _)as[j|]eqn:Q;[|discriminate H];apply N.leb_le in H.
apply ordinary;intros r t k E Nt W.
exact(N.le_trans _ _ _(YdY _ economical_ok p j Q s r t k M E Nt W)H).
Qed.
Lemma after_clear start e s ev rec args q:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Seq(panLang.Call(Some(None,None))(strlit "extend_memory")args)q)s -> (match Yda(YaI economical)q with Some j=>j<=?747000000000|None=>false end)=true ->work s(Seq(panLang.Call(Some(None,None))(strlit "extend_memory")args)q) (1+((YA(panLang.Call(Some(None,None))(strlit "extend_memory")args)+203280000)+747000000000)).
Proof.
intros M Fr Gap B Hit Small.
apply Qef0.flat_seq.
- exact(Ylwj start e s ev rec _ M Fr Gap B(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))).
- intros u E;exact(small_rest u q _(YI _ _ _ _ E(path_mapped _ _ _ _ M Hit))Small).
Qed.
End Output.
End QefD.
Module QefE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap QQ Qbe QJ QN QG QHv Qqb Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qao Qjy Qef7 Qef8 Qef0 QbM QbDY Qef9 QjS Qfo QeC Qkw QmX.
Section LoadWork.
Context {F:Type}.
Implicit Types s e start:state 64 F.
Lemma push_charge root en fee start e s ev rec args q:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Seq(panLang.Call(Some(None,None))(strlit "charge_with_memory")args)q)s ->reached root en(Seq(panLang.Call(Some(None,None))(strlit "charge_with_memory")args)q)s ->YaW root en(strlit "stack_push",fee) -> (match cost(known(YBM[(strlit "stack_push",fee)])sharp_rows)Yea 200 q[]with Some j=>rc j<=?1000000|None=>false end)=true ->work s(Seq(panLang.Call(Some(None,None))(strlit "charge_with_memory")args)q) (1+((YA(panLang.Call(Some(None,None))(strlit "charge_with_memory")args)+203281000)+1000000)).
Proof.
intros M Fr Gap B Hit Site Push Small.
apply Qef0.flat_seq.
- apply Qef0.flat_call;intros p ls rt En.
destruct(YfLY s args p ls rt(path_mapped _ _ _ _ M Hit)En)as(-> &_).
refine(Ylwo start e(set_locals ls(dec_clock s))ev rec M Fr Gap B _);eapply reached_child;[eapply reached_child;[exact Hit|apply seq_left_run]|econstructor;exact En].
- intros u E;destruct(cost _ _ _ _ _)as[j|]eqn:Q;[|discriminate Small];apply N.leb_le in Small.
apply ordinary;intros r t k Ev Nt W.
refine(N.le_trans _ _ _ _ Small).
eapply(YakE root en YoX Yea YHQ Ykdq sharp_rows _ 200 q j(YSl F) (YMa root en _(List.Forall_cons _ Push(List.Forall_nil _)))Q u r t k).
+exact(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E)).
+exact(YI _ _ _ _ E(path_mapped _ _ _ _ M Hit)).
+exact Ev.
+exact Nt.
+exact W.
Qed.
Theorem Ylww root en start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Yh guestFn_op_mload)s ->reached root en(Yh guestFn_op_mload)s ->YaW root en(strlit "stack_push",396009) ->work s(Yh guestFn_op_mload)204282000.
Proof.
intros M Fr Gap B Hit Site Push;unfold Yh in Hit,Site|-*;cbn[guestFn_op_mload body]in Hit,Site|-*.
pose proof(path_mapped _ _ _ _ M Hit)as Ms.
eapply weaken;[eapply Ylwk with(a:=33)(b:=204281900)|vm_compute;discriminate].
- intros p ls rt;apply Ylwl with(f:=strlit "stack_pop")(args:=[]);[exact Ms|vm_compute;reflexivity].
- intros p ls rt v z Entry Run Sh Rt.
pose proof(slot_call s z e ev rec(strlit "stack_pop") []p ls rt _(or_introl eq_refl)Ms Fr Gap B Entry Run Logic.I)as Bz.
eapply weaken;[eapply push_charge;[exact M|exact Fr|exact Gap|exact Bz| | |exact Push|vm_compute;reflexivity]|vm_compute;discriminate].
+eapply reached_child;[exact Hit|econstructor;eassumption].
+eapply reached_child;[exact Site|econstructor;eassumption].
Qed.
End LoadWork.
End QefE.
Module QefF.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QQ QbF QJ Qab QlZ QoQ QN QG Qu0.
Import QdLM Quv FrameIterationWork Qa2.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Import Base Classical.
Import QAL QFj QhE.
Import SiteTracker QQ QN Qcs Qab.
Import QdLM QdLN.
Import FrameIterationWork.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
Import QdNA Qbc.
Open Scope hol_string_scope.
Open Scope N_scope.
Import QefB QefA QefE QjS QHv Qap.
Definition Ylwx:list(mlstring*N):=[(strlit "op_mstore",203284000);(strlit "op_mstore8",203284000);(strlit "op_mload",204282000);(strlit "op_return",203284000);(strlit "op_revert",203284000)].
Theorem Ylwy {F}(start h t en:state 64 F)ev rec:mapped start ->mapped h ->reached QG.entry_call start YR h ->evaluate(YR,h)=(None,t) ->YH ev ->w2n rec+104<=w2n ev ->Ykx h h ev rec ->reached YR h dispatcher en ->YaW dispatcher en(strlit "stack_push",396009) ->is_selected(strlit "op_mstore")82=true ->is_selected(strlit "op_mstore8")83=true ->is_selected(strlit "op_mload")81=true ->is_selected(strlit "op_return")243=true ->is_selected(strlit "op_revert")253=true ->List.Forall(YaW dispatcher en)Ylwx.
Proof.
intros M Mh At Done Fr Gap B Site Push T82 T83 T81 T243 T253.
constructor.
{ refine(selected_budget start h t en _ _(Yh guestFn_op_mstore)_ ev rec M Mh At Done Fr Gap B T82 _ _ Site _).
- vm_compute;eexists;reflexivity.
- vm_compute;reflexivity.
- intros z Z Bz Hit;exact(Ylws start h z ev rec M Fr Gap Bz Hit). }
constructor.
{ refine(selected_budget start h t en _ _(Yh guestFn_op_mstore8)_ ev rec M Mh At Done Fr Gap B T83 _ _ Site _).
- vm_compute;eexists;reflexivity.
- vm_compute;reflexivity.
- intros z Z Bz Hit;exact(Ylwt start h z ev rec M Fr Gap Bz Hit). }
constructor.
{ refine(selected_budget start h t en _ _(Yh guestFn_op_mload)_ ev rec M Mh At Done Fr Gap B T81 _ _ Site _).
- vm_compute;eexists;reflexivity.
- vm_compute;reflexivity.
- intros z Z Bz Hit;exact(Ylww dispatcher en start h z ev rec M Fr Gap Bz Hit Z Push). }
constructor.
{ refine(selected_budget start h t en _ _(Yh guestFn_op_return)_ ev rec M Mh At Done Fr Gap B T243 _ _ Site _).
- vm_compute;eexists;reflexivity.
- vm_compute;reflexivity.
- intros z Z Bz Hit;exact(Ylwq start h z ev rec M Fr Gap Bz Hit). }
constructor.
{ refine(selected_budget start h t en _ _(Yh guestFn_op_revert)_ ev rec M Mh At Done Fr Gap B T253 _ _ Site _).
- vm_compute;eexists;reflexivity.
- vm_compute;reflexivity.
- intros z Z Bz Hit;exact(Ylwr start h z ev rec M Fr Gap Bz Hit). }
constructor.
Qed.
End QefF.
Module QefG.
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
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU QU3 QedK Qeeh.
Definition small_ranges:=List.app[(96,127); (128,143); (144,159)] (List.filter(fun r:rng=>negb((fst r=?96)||(fst r=?94)||(fst r=?55)||(fst r=?57)||(fst r=?62)))Qeeh.quick_ranges).
Definition quick_price:=Eval vm_compute in match YhY log_rates lean_rate(fast++extras) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32;92;94;55;57;62;74]small_ranges with Some n=>n|None=>0 end.
Lemma checked:YdF(YhY log_rates lean_rate(fast++extras) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32;92;94;55;57;62;74]small_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QefG.
Module QefH.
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
Import Qjv QBv Qwa QfY Qiq QcE QT Qkz Qvr QaF QeG Qa3 Qam Qah QaQ QAa QoL QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee.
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
  Import QcE Qbp.
Definition deep {F} (t:state 64 F):Prop:=exists ev h,FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\memory t(ev+n2w 16)%w=panSem.Word h/\1024<w2n h.
Lemma next_stack {F}(start y:state 64 F):Yb4 start y ->~deep y.
Proof.
intros(ev&rec&tail&root&stack& (((Ev&_&_&base&sp&cap&fp&top&_&Sp&_&Bound&Cap&_) &_) &_)) (e&h&Eq&Word&High).
unfold YF in Ev;rewrite Ev in Eq;injection Eq as<-.
unfold Yl in Sp;rewrite Sp in Word;injection Word as<-;lia.
Qed.
Import QHv Qap Qbu.
Definition memory_head(h:S):Prop:=exists ev rec,YH ev/\w2n rec+104<=w2n ev/\Ykx h h ev rec.
Lemma memory_head_more(start s:S):Yb4 start(more 3 s) ->YZ(more 3 s) ->memory_head(dec_clock s).
Proof.
intros(ev&rec&tail&root&stack&Exec&Nest&_&_&_&Buf&_)Arena.
destruct(YaK _ _ _ Nest)as((Frame&Gap&_) &_).
exists ev,rec;split;[exact Frame|split;[exact Gap|]].
split;[split;[exact Exec|intros a _;reflexivity]|split;[exact Buf|exact Arena]].
Qed.
Definition hash_split root(start:S)rate cheap:=QedF.hash_split root start rate(cheap*3) /\ forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~deep t ->memory_head s ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32;92;94;55;57;62] /\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
  Definition whole_bytes:=[84;85;240;245].
Definition whole_split root(start:S)rate high:=forall s t k b j,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~YbS s t k ->List.In(w2n b)whole_bytes ->YvB s t b j ->k+rate*room t<=high+rate*room s.
Theorem priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWS(set_clock(k+3)s0)1 ->Y0Q QG.entry_call start ->cheap<=dear ->five<=dear*5 ->middle<=last ->cheap<=middle ->middle+deposit<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->hash_split QG.entry_call start rate cheap ->five_split QG.entry_call start rate five ->YlmV QG.entry_call start rate five ->139+Qdxk.storage_cheap<=last ->139+create_cheap<=cheap ->YLp QG.entry_call start rate middle -> (forall s t j,reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->j+rate*room t<=clean+rate*room s) ->whole_split QG.entry_call start rate high ->Qdxb.paid_rounds QG.entry_call start(money dear deposit last)rate.
Proof.
intros D start Prem Pay Lm1 Lm2 Lm3 Lm4 Lm5 Lm6 Lm7 Lm8(Move&Split)Hash Five Cs Cc Medium CleanPrice Done s t c q j At M Act Tick Pot Open Heap Run Act' W.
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
assert(Ty:1<clock y)by(change(1<clock t+3);lia).
destruct(Above top Top y(Qbp.prefix_next _ _ _ Pre On Run')On' Ty)as(_&By).
assert(Shallow:~deep t)by exact(next_stack _ y By).
pose proof(YjWT _ _ Prem)as Drops.
assert(Arena:YZ x).
{ destruct Drops as(_&U&P&_).
exact(Yme(set_clock(k+3)s0)x Yce(1+1)Mu(Qaw.Yaa _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
destruct(Split _ _ _ Iter M Heap Run W Shallow(memory_head_more _ s Bank Arena))as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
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
assert(Which:(w2n b=94 \/w2n b=55 \/w2n b=57 \/w2n b=62) \/w2n b=92 \/w2n b=32 \/List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 20]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=middle+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]]]]].
- specialize(Mid ltac:(cbn[List.In];lia)).
assert(Self:j+rate*room t<=cheap*3+rate*room s).
{ destruct(Move _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(QedD.YltR input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 3(cheap*3) (YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
- specialize(Mid ltac:(rewrite Read;cbn[List.In];lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Hash _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qed8.load_round input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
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
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+pose proof(Back _(YjE _ x y l Bank Stay Fx))as Kept.
destruct(QedE.YltT input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 In2 Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 high(YkP 3 t m3 Pm3)Kept Funded _ _(Whole Wb));lia.
*destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)].
-- refine(Stops(139+Qdxk.storage_cheap)Kept Funded Off Cs _);lia.
-- refine(Stays m3 98 high Pm3 Kept Funded _ _(Whole Wb));lia.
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
End QefH.
Module QefI.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QbF QJ Qab QlZ QoQ QN Qu0.
Import QdLM Quv FrameIterationWork Qa2.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Import Base Classical.
Import QAL QFj QhE.
Import SiteTracker QN Qcs Qab.
Import QdLM QdLN.
Import FrameIterationWork.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
Import QdNA Qbc.
Open Scope hol_string_scope.
Open Scope N_scope.
Import QefB.
Lemma Ylwz:is_selected(strlit "op_mstore")82=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ylx0:is_selected(strlit "op_mstore8")83=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ylx1:is_selected(strlit "op_mload")81=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ylx2:is_selected(strlit "op_return")243=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ylx3:is_selected(strlit "op_revert")253=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
End QefI.
Module QefJ.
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
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import Qwb QJ.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU QU3.
Import QedK QdMN QefF QefG.
Import Qddc Qddd Qdde.
  Definition Ylx4:=List.app mem_rows[(YlLB,QdYe.push_fee)].
Definition Ylx5:=Eval vm_compute in List.filter(fun f=>negb(isin f(List.map strlit["stack_push";"buffer_read";"op_calldataload"])))fast_names.
Definition push_map:=List.fold_left(YkUl Yea sharp_rows 200)Ylx5(YBM Ylx4).
Definition Ylx6:=Eval vm_compute in List.app[(YlLB,QdYe.push_fee)] (List.flat_map(fun f=>match YaI push_map f with Some n=>[(f,n)]|None=>[]end)Ylx5).
Definition Ylx7:=List.app Ylx4 Ylx6.
Definition Ylx8:=Yel lean_rate(YlLJ Ylx7)Yea 200(List.app local_names[(strlit "op_calldataload",[])])account_rates.
Definition rates:=YlLJ Ylx7.
Definition with_topics(a:mlstring*list rng) :=match FLOOKUP Yi(fst a)with None=>Ylx8|Some(ps,(p,_))=>match tier lean_rate rates Yea 200(List.combine(List.map fst ps) (snd a))p with None=>Ylx8|Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::Ylx8 else Ylx8 end end.
Definition log_rates:=with_topics(strlit "op_log",[(0,4)]).
Lemma Ylx9 {F} root(start:state 64 F)a: (forall f args out,rates f args=Some out ->YtU root start f args out) ->List.Forall(Yb2 lean_rate root start)Ylx8 ->List.Forall(Yb2 lean_rate root start) (with_topics a).
Proof.
intros Ts Rs;unfold with_topics;destruct(FLOOKUP Yi(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(tier _ _ _ _ _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in*;rewrite D in D';injection D' as<- <- <-.
refine(YU2 _ _ _ root start Ts _ 200%nat p _ n s Q Re M H _);[apply YiE|].
apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
Definition YlxA:=[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32;92;94;55;57;62;74].
Definition cheap_rows:=List.app Ylx6(List.app Ylwx extras).
Definition push_price:=Eval vm_compute in match YhY log_rates lean_rate cheap_rows YlxA QefG.small_ranges with Some n=>n|None=>0 end.
Lemma price_checked:YdF(YhY log_rates lean_rate cheap_rows YlxA QefG.small_ranges)push_price=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
End QefJ.
Module QefK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap Qbe QJ QN Qqb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qjy Qef8 Qef0 QbM Qef9 Qa8 Qbx.
Import QefD Q7t QjS.
Definition revised:=List.fold_left YkO1(List.map strlit["extend_memory";"buffer_read";"copy_from_buffer";"op_calldatacopy";"op_codecopy";"op_returndatacopy"])economical.
Lemma YlxB {F}:@Ydq F(YaI revised).
Proof. apply YkO4;exact economical_ok. Qed.
Definition rows:list(mlstring*N):=Eval vm_compute in List.map(fun f=> (strlit f,match YaI revised(strlit f)with Some k=>k|None=>0 end)) ["op_calldatacopy";"op_codecopy";"op_returndatacopy"].
Print rows.
Lemma rows_ok {F} root(start:state 64 F):List.Forall(YaW root start)rows.
Proof.
assert(G:forall a,YaI revised(fst a)=Some(snd a) ->YaW root start a).
{ intros a A ps p sh Decl;apply Ydr;exact(YlxB _ _ _ _ _ Decl A). }
repeat constructor;apply G;vm_compute;reflexivity.
Qed.
End QefK.
Module QefL.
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
Import QU.
Import Ast.
Import string.
Import panProps.
Import QT QN.
Import QaY.
Local Opaque Yi guestAst.
Import Qfj QazM.
Local Opaque evaluate.
Import QdVL.
Import SourceSemantics Parameters.
Import QdVM.
Definition space(base:word 64)d:=1+Yye base d.
Definition ticks(base:word 64):=N.max((space base 32+3)+(0+(7+0)))(space base 8+(7+0)).
Lemma YlxC {F} g b d base:Ya2G b d ->0<d<=32 ->forall s:state 64 F,memaddrs s=ordinaryDomain ->Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w 0) ->clock s<=space base d+clock(snd(evaluate(While g b,s))).
Proof.
intros C L s M H I;pose proof(Ya2I g b d C L s M)as P.
unfold address_rank in P;rewrite(Ya2E _ _ _ H I),(proj1 WORD_ADD_0)in P;exact P.
Qed.
Theorem YlxD {F} d base:Ya2M d ->Ya0f d ->forall s:state 64 F,memaddrs s=ordinaryDomain ->Ya s(strlit "dst")base ->clock s<=ticks base+clock(snd(evaluate(Yh d,s))).
Proof.
unfold Ya2M,Ya0f. destruct(Y8A d)as[parts|]; [|contradiction].
intros[-> [wide[medium[bytes last]]]] (_&Wide&W&B&L)s D H. unfold Y8L.
apply Ya1A with(w:=n2w 0); [reflexivity|]. cbv zeta.
unfold ticks.
unfold scan_suffix;apply branches.
- apply YTz;[apply YlxC with(d:=32);[exact wide|lia|exact D|unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;exact H|unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
intros t E;destruct(while_exit _ _ _ _(fun x y=>Ya0U _ x y(proj2(proj2(proj2 Wide))))E)as[_ Stop].
destruct(Yl5W _ _ _ Stop)as(x&z&X&Z&Off).
exact(Yl5V _ _ _ W 3%nat t x z X Z Off).
- { intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(chunk _ _ 32 _,_))as[[r|]u];[discriminate|].
destruct(while_exit _ _ _ _(fun x y=>Ya0U _ x y(proj2(proj2(proj2 W))))E)as[_ Stop].
apply YTz;[unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Stop;change(bool_decide((n2w 0:word 64)=n2w 0))with true;apply N.le_refl|].
intros v Loop;destruct(while_exit _ _ _ _(fun x y=>Ya0U _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];destruct(Yl5U _ _ _ Off)as(x&z&X&Z&Few);apply YTz;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact(YGj(panLang.Return _)0 eq_refl a). }
- apply YTz;[apply YlxC with(d:=8);[exact bytes|lia|exact D|unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;exact H|unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
all:intros v Loop;destruct(while_exit _ _ _ _(fun x y=>Ya0U _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];destruct(Yl5U _ _ _ Off)as(x&z&X&Z&Few);apply YTz;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact(YGj(panLang.Return _)0 eq_refl a).
Qed.
Lemma YlxE base:8*ticks base<=heapEnd-w2n base+128.
Proof.
unfold ticks,space,Yye.
change(32-1)with 31;change(8-1)with 7;lia.
Qed.
Eval vm_compute in heapEnd.
End QefL.
Module QefM.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qfj Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Q9R QdYa Qat QdYb QbX QdYc.
  Local Abbreviation work:=(@QbT.Ybq _).
Local Abbreviation readb:=(Yh guestFn_buffer_read).
Local Abbreviation pushb:=(Yh guestFn_stack_push).
Import SourceSemantics Parameters.
Import Qkn QefL QdYe Qfj QAY QaA Qa7u.
Lemma copy_span {F} (s:state 64 F)a b c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=33806089735 ->QJ.entry_call s(strlit "memcpy") [a;b;c]body ls rt ->work(set_locals ls(dec_clock s))body(38+96*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va vb,extra.OPT_MMAP(eval s) [a;b;c]=Some[va;vb;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a),(eval s b);try discriminate Args;do 2 eexists;reflexivity. }
destruct A2 as(va&vb&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)copy_known A2 En)as(-> & ->).
refine(work_most _ _ _ _(YhwW _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 38 96 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
Definition padded:exp 64:=Op Add[Var Local(strlit "out");Var Local(strlit "avail")].
Lemma YlxF {F} (s u:state 64 F):mapped s ->evaluate(YlBq,s)=(None,u) ->exists b d,Ya s(strlit "avail")b/\ eval u padded=Some(ValWord d) /\ w2n b<=w2n d/\ w2n b<=33806089735.
Proof.
intros M E;unfold YlBq in E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Var Local(strlit "out")))as[av|]eqn:A;try discriminate Args.
destruct(eval s(Op Add[Var Local(strlit "buf");Var Local(strlit "start")]))as[src|];try discriminate Args.
destruct(eval s(Var Local(strlit "avail")))as[bv|]eqn:B;try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),copy_known in Look;destruct(_&&_)%bool eqn:Valid;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One/\ shape_of bv=One)by(repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto).
destruct av as[[dst]| |],bv as[[b]| |];try solve[destruct Sh as[H J];first[discriminate H|discriminate J]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fit:YZT dst<dimword 64)by(unfold YZT;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]).
assert(L:w2n dst+w2n b<=YZT dst).
{ apply(YbHV entry z dst b val M);[| |exact Fit|exact Call];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
exists b,(dst+b)%w;split;[exact B|];split.
- unfold padded;cbn[eval extra.OPT_MMAP lookup_kvar set_locals locals]in A,B|-*;rewrite A,B;change(Some(ValWord(dst+(b+n2w 0))%w)=Some(ValWord(dst+b)%w));now rewrite(proj1 WORD_ADD_0).
- change(dst+b)%w with(n2w(w2n dst+w2n b):word 64);rewrite w2n_n2w,N.mod_small by lia.
unfold YZT in L;change heapEnd with 33806089704 in L;lia.
Qed.
Lemma YlxG {F} (s:state 64 F)c d body ls rt:mapped s ->eval s padded=Some(ValWord d) ->QJ.entry_call s(strlit "memzero") [padded;c]body ls rt ->work(set_locals ls(dec_clock s))body(36+65*ticks d).
Proof.
intros M C En;pose proof En as(vs&Args&_).
assert(A2:exists va,extra.OPT_MMAP(eval s) [padded;c]=Some[ValWord d;va]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s c);try discriminate Args;eexists;reflexivity. }
destruct A2 as(va&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YlBm A2 En)as(-> & ->).
intros r t k E Nt W.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaE8 YA _ _ _ entry k(proj2 memory_loop_prices)W).
assert(D:Ya entry(strlit "dst")d)by(unfold entry,Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YlxD _ d(proj2 checked_memory_routines) (proj2 actual_scans)entry(proj2 M)D);lia.
Qed.
End QefM.
Module QefN.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao QN QT QQ Qa8 Qbx Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qds Qa8 QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import Qbx Qa8 QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Q9R QdYa Qat QdYb QbX QdYc QdYd.
  Local Abbreviation work:=(@QbT.Ybq _).
Local Abbreviation readb:=(Yh guestFn_buffer_read).
Local Abbreviation pushb:=(Yh guestFn_stack_push).
Import SourceSemantics Parameters.
Import QefL QdYe QefM.
Lemma YlxH {F} (s:state 64 F)p n:mapped s ->(match Yda(YaI QefK.revised)p with Some m=>m<=?n|None=>false end)=true ->work s p n.
Proof.
intros M Q r t k E Nt W;destruct(Yda(YaI QefK.revised)p)as[m|]eqn:P;[|discriminate Q];apply N.leb_le in Q.
exact(N.le_trans _ _ _(YdY _ QefK.YlxB _ _ P s _ _ _ M E Nt W)Q).
Qed.
Definition prefix:=If YlBn(Seq YlBo(Seq YlBp YlBq))panLang.Skip.
Definition suffix:=Seq YlBr(panLang.Return(panLang.Const(n2w 0))).
Theorem YlxI {F} (s:state 64 F):mapped s ->work s readb 406000000000.
Proof.
intros M;rewrite read_shape.
refine(work_most s _ _ _(YOP s _ _ _ _ 405999999900 _)_);[|vm_compute;discriminate].
intros v V;cbn[eval]in V;injection V as<-;set(s1:=set_var _ _ s).
assert(M1:mapped s1)by exact M;clearbody s1.
change(work s1(Seq prefix suffix)405999999900).
destruct(evaluate(prefix,s1))as[[r|]u]eqn:P.
{ refine(work_most _ _ _ _(flat_seq s1 _ _ 380000000000 0(YlxH _ _ _ M1 _)_)_);[vm_compute;reflexivity|intros t T;congruence|vm_compute;discriminate]. }
pose proof(YI _ _ _ _ P M1)as Mu.
destruct(if_none _ _ _ _ _ P)as(w&G&Run);destruct(negb(bool_decide(w=n2w 0)))eqn:Test.
- destruct(seq_none _ _ _ _ Run)as(m&E1&E2);destruct(seq_none _ _ _ _ E2)as(x&E3&E4).
pose proof(YI _ _ _ _ E1 M1)as Mm;pose proof(YI _ _ _ _ E3 Mm)as Mx.
destruct(YlxF _ _ Mx E4)as(b&d&Hb&Hd&Bd&Lim).
refine(work_most _ _ _ _(flat_seq s1 _ _(300+(38+96*(w2n b/8+7))) (300+(36+65*ticks d))_ _)_).
+refine(work_most _ _ _ _(flat_if s1 _ _ _(200+(38+96*(w2n b/8+7)))_ _)_).
*intros y _ _.
refine(work_most _ _ _ _(flat_seq s1 _ _ 50(81+(38+96*(w2n b/8+7))) (YlBl s1 _ _ M1 _)_)_);[vm_compute;reflexivity| |lia].
intros m' Em;assert(m'=m)by congruence;subst m'.
refine(work_most _ _ _ _(flat_seq m _ _ 50(30+(38+96*(w2n b/8+7))) (YlBl m _ _ Mm _)_)_);[vm_compute;reflexivity| |lia].
intros x' Ex;assert(x'=x)by congruence;subst x'.
refine(work_most _ _ _ _(flat_call x _ _ _(38+96*(w2n b/8+7)) (or_intror eq_refl)_)_);[|apply N.add_le_mono_r;vm_compute;discriminate].
intros body ls rt En;exact(copy_span x _ _(Var Local(strlit "avail"))b(w2n b)body ls rt Mx Hb(N.le_refl _)Lim En).
*intros y _ _;refine(work_most _ _ _ _(YlBe _)_);eapply N.le_trans with(m:=200);[vm_compute;discriminate|lia].
*assert(A:YA prefix<=100)by(vm_compute;discriminate);unfold prefix in A;lia.
+intros u' Tu;assert(u'=u)by congruence;subst u'.
refine(work_most _ _ _ _(flat_seq u _ _ _ 100(flat_call u _ _ _(36+65*ticks d) (or_intror eq_refl)_) (fun x _=>_))_).
*intros body ls rt En;exact(YlxG u _ d body ls rt Mu Hd En).
*refine(work_most _ _ _ _(flat_return _ _)_);vm_compute;discriminate.
*assert(A:YA YlBr<=100)by(vm_compute;discriminate);unfold YlBr in A;lia.
+pose proof(YlxE d)as T;change heapEnd with 33806089704 in T;lia.
- refine(work_most _ _ _ _(flat_seq s1 _ _ 100 300000000000 _ _)_);[|intros t T;apply YlxH;[exact(YI _ _ _ _ T M1)|vm_compute;reflexivity]|vm_compute;discriminate].
refine(work_most _ _ _ _(flat_if s1 _ _ _ 50 _ _)_);[|intros;refine(work_most _ _ _ _(YlBe _)_);vm_compute;discriminate|vm_compute;discriminate].
intros y G' Ne;rewrite G in G';injection G' as<-;apply Bool.negb_false_iff in Test;apply bool_decide_spec in Test;contradiction.
Qed.
End QefN.
Module QefO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap QQ Qbe QJ QN QG QHv Qak Qqb Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qao Qjy Qef6 Qef8 Qef0 QbM Qay Qef9 Qa8 Qbx.
Definition cheap(f:mlstring):option N:=if bool_decide(f=strlit "buffer_read")then Some 406000000000 else YaI QefK.revised f.
Lemma YlxJ {F}:@Ydq F cheap.
Proof.
intros f args p sh n G;unfold cheap;destruct(bool_decide _)eqn:B.
- apply bool_decide_spec in B;subst f.
assert(L:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
rewrite L in G;injection G as _<- _;intros[= <-]s r t k M;exact(QefN.YlxI s M r t k).
- exact(QefK.YlxB _ _ _ _ _ G).
Qed.
Section Output.
Context {F:Type}.
Implicit Types s e start:state 64 F.
Lemma small_rest s p n:mapped s -> (match Yda cheap p with Some j=>j<=?n|None=>false end)=true ->work s p n.
Proof.
intros M H;destruct(Yda _ _)as[j|]eqn:Q;[|discriminate H];apply N.leb_le in H.
apply ordinary;intros r t k E Nt W.
exact(N.le_trans _ _ _(YdY _ YlxJ p j Q s r t k M E Nt W)H).
Qed.
Lemma after_clear start e s ev rec args q:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Seq(panLang.Call(Some(None,None))(strlit "extend_memory")args)q)s -> (match Yda cheap q with Some j=>j<=?407000000000|None=>false end)=true ->work s(Seq(panLang.Call(Some(None,None))(strlit "extend_memory")args)q) (1+((YA(panLang.Call(Some(None,None))(strlit "extend_memory")args)+203280000)+407000000000)).
Proof.
intros M Fr Gap B Hit Small.
apply Qef0.flat_seq.
- exact(Ylwj start e s ev rec _ M Fr Gap B(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))).
- intros u E;exact(small_rest u q _(YI _ _ _ _ E(path_mapped _ _ _ _ M Hit))Small).
Qed.
Theorem YlxK start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Yh guestFn_copy_from_buffer)s ->work s(Yh guestFn_copy_from_buffer)408000000000.
Proof.
intros M Fr Gap B Hit;unfold Yh in Hit|-*;cbn[guestFn_copy_from_buffer body]in Hit|-*.
eapply weaken;[eapply Ylwm with(b:=407900000000);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit;intros x0 Hit B.
eapply weaken;[eapply Ylwm with(b:=407800000000);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit;intros x1 Hit B.
eapply weaken;[eapply Ylwm with(b:=407700000000);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit;intros x2 Hit B.
eapply weaken;[eapply Ylwm with(b:=407600000000);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit;intros x3 Hit B.
eapply weaken;[eapply Ylwm with(b:=407500000000);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit;intros x4 Hit B.
eapply weaken;[eapply Ylwm with(a:=470)(b:=407400000000);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit;intros x5 Hit B.
eapply weaken;[eapply Ylwm with(b:=407300000000);[exact M|exact Fr|exact Gap|exact B|exact Hit|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit;intros x6 Hit B.
eapply weaken;[eapply Ylwn with(n:=407250000000);[exact M|exact Fr|exact Gap|exact B|exact Hit|]|vm_compute;discriminate].
intros z Z Bz.
eapply weaken;[eapply after_clear;[exact M|exact Fr|exact Gap|exact Bz|exact Z|vm_compute;reflexivity]|vm_compute;discriminate].
Qed.
Lemma input_site start e s ev rec args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Seq(panLang.Call(Some(None,None))(strlit "copy_from_buffer")args) (panLang.Return(panLang.Const(n2w 0))))s ->work s(Seq(panLang.Call(Some(None,None))(strlit "copy_from_buffer")args) (panLang.Return(panLang.Const(n2w 0)))) (1+((YA(panLang.Call(Some(None,None))(strlit "copy_from_buffer")args)+408000000000)+40)).
Proof.
intros M Fr Gap B Hit;apply Qef0.flat_seq.
- apply Qef0.flat_call;intros p ls rt En.
pose proof En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "copy_from_buffer")=Some( [(strlit "base",One);(strlit "buf",One);(strlit "buf_len",One)],(Yh guestFn_copy_from_buffer,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M Hit))Fn Found)as Bq;subst p.
refine(YlxK start e(set_locals ls(dec_clock s))ev rec M Fr Gap B _);eapply reached_child;[eapply reached_child;[exact Hit|apply seq_left_run]|econstructor;exact En].
- intros u _ r t k E L W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate.
Qed.
Lemma priced_dec s x sh exp p a: (forall v,eval s exp=Some v ->sh=shape_of v ->work(set_var x v s)p a) ->work s(Dec x sh exp p) (YA(Dec x sh exp p)+a).
Proof.
intros H r t k E Good W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s exp)as[v|]eqn:Val;[destruct(bool_decide _)eqn:Sh|];try solve[injection W as<-;lia].
rewrite<-YaO in W.
match type of W with context[source_work _ _ ?entry] =>destruct(Yaz YA p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[z u]eqn:R;injection E as<- _;pose proof(H v eq_refl(proj1(bool_decide_spec _)Sh)_ _ _ R Good J)end.
injection W as<-;lia.
Qed.
Theorem code_work start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Yh guestFn_op_codecopy)s ->work s(Yh guestFn_op_codecopy)409000000000.
Proof.
intros M Fr Gap B Hit;unfold Yh in Hit|-*;cbn[guestFn_op_codecopy body]in Hit|-*.
eapply weaken;[eapply input_site;[exact M|exact Fr|exact Gap|exact B|exact Hit]|vm_compute;discriminate].
Qed.
Theorem calldata_work start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Yh guestFn_op_calldatacopy)s ->work s(Yh guestFn_op_calldatacopy)409000000000.
Proof.
intros M Fr Gap B Hit;unfold Yh in Hit|-*;cbn[guestFn_op_calldatacopy body]in Hit|-*.
eapply weaken;[eapply priced_dec with(a:=408000100000)|vm_compute;discriminate].
intros v V Sh.
eapply weaken;[eapply input_site;[exact M|exact Fr|exact Gap|exact B|eapply reached_child;[exact Hit|eapply dec_run;eassumption]]|vm_compute;discriminate].
Qed.
End Output.
End QefO.
Module QefP.
Import QefC QefB QefD.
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
Import QEz QF2 QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU QU3.
Import QefF QefG.
Import Qddd.
Import QefI QefJ.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
  Definition copy_skip:=[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32;92].
Definition hash_skip:=[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;92].
Definition wide_rows:list(mlstring*N):=[(strlit "op_calldatacopy",457000000);(strlit "op_codecopy",457000000);(strlit "op_mcopy",102000000000);(strlit "op_returndatacopy",354500000);(strlit "op_keccak",1541680000)].
Definition span_rows:=List.app Ylx6(List.app wide_rows(List.app Ylwx extras)).
Definition hash_ranges:list rng:=(32,32)::Qeek.small_ranges.
Definition span_price:=Eval vm_compute in match YhY log_rates lean_rate span_rows copy_skip Qeek.small_ranges with Some n=>n|None=>0 end.
Definition both_price:=Eval vm_compute in match YhY log_rates lean_rate span_rows hash_skip hash_ranges with Some n=>n|None=>0 end.
End QefP.
Module QefQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ.
Import Qvw PlacedSites RunInvCont SiteEm Qi9.
Import QbD7 QbD Qbv Qe0 QeS QwH Qwf QwZ Qtc Qss Qwx Qam Qkr Qir Qjy QvR QkO QfR Qc9 Qbr QpM Qa7 SiteTracker Qaq.
Import lemmas.
Import list.
Import alist.
Import Qari QaeI Qar QsI.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Y3k:N:=12509184.
Definition YlxL {F}(s:state 64 F)(ev:word 64):Prop:=exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp/\w2n sp<=w2n ev.
Lemma YlxM {F}(e u z:state 64 F)ev mem cur cap len amount rv:mapped u ->YH ev ->YF e ev ->YZ e ->YlxL e ev ->Yad e ev ->globals u=globals e ->Yl e ev 24=panSem.Word mem ->Yl e ev 32=panSem.Word cur ->Yl e ev 40=panSem.Word cap ->Yl u ev 24=panSem.Word mem ->Yl u ev 32=panSem.Word cur ->Yl u ev 40=panSem.Word cap ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->Yl z ev 32=panSem.Word len ->w2n len<=Y3k.
Proof.
intros M Fr Act Ar(fp&sp&Fp&Sp&Ord&Below)Buf G E24 E32 E40 U24 U32 U40 Arg Small Run Len.
assert(Au:YZ u)by(unfold YZ,YaH;rewrite G;exact Ar).
assert(Bu:Yad u ev).
{ unfold Yad,load_table in*;unfold Yl in E24,E32,E40,U24,U32,U40;rewrite E24,E32,E40 in Buf;rewrite U24,U32,U40,G;exact Buf. }
assert(Vu:YF u ev)by(unfold YF;rewrite G;exact Act).
rewrite<-G in Fp,Sp.
pose proof(Ye2V u z ev amount rv fp sp M Fr Vu Au Fp Sp Ord Below Bu Arg Small Run)as Bz.
pose proof(expansion_arenas u z rv M Au Run)as(hp1&fp1&sp1& (_&Fp1&_) & (_&_&_&O1&O2&_)).
unfold Yad in Bz;cbv zeta in Bz;destruct Bz as(fp2&Fp2&Lo&Le&Fit);rewrite Fp1 in Fp2;injection Fp2 as<-.
assert(El:load_table(memory z)ev 32=len)by(unfold load_table;unfold Yl in Len;rewrite Len;reflexivity).
rewrite El in Le;change(2952790016<=w2n(load_table(memory z)ev 24))in Lo;change(w2n sp1<=2965299200)in O2;clear -Lo Le Fit O1 O2;unfold Y3k.
set(x:=w2n(load_table(memory z)ev 24))in*;set(y:=w2n(load_table(memory z)ev 40))in*;lia.
Qed.
Theorem YlxN {F}(e u:state 64 F)q args bs(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->YZ e ->YlxL e ev ->Yad e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->lreach(Yh guestFn_copy_from_buffer)e q u ->YJ q(strlit "buffer_read")args ->forall vs sz,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 3=Some(ValWord sz) ->w2n sz<=Y3k.
Proof.
intros M Fr Ev Ar Room Buf0 M32 M64 Gb Al Lb R Here.
destruct(Yl e ev 16)as[sp0]eqn:S16;destruct(Yl e ev 24)as[mem]eqn:M24;destruct(Yl e ev 40)as[cap]eqn:M40.
destruct(Yuu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold Yh in R;cbn[guestFn_copy_from_buffer body]in R.
  destruct(YmD _ _ _ _ _ _ _ _ R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
destruct(YGR v1 Sh1)as(a&b&c&d& ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
  destruct(YmD _ _ _ _ _ _ _ _ R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "dstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2&S2&G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
  destruct(YmD _ _ _ _ _ _ _ _ R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3&S3&G3).
destruct(YGR v3 Sh3)as(h&i&j&k& ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite YkJ by discriminate;unfold s2;rewrite YkJ by discriminate;unfold s1;exact(Yrf _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(Yrf _ _ _ _)).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YhN)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YhN);(strlit "size",YhN)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
  destruct(YmD _ _ _ _ _ _ _ _ R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4&Mz4).
destruct(Yo1 s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(YjS h i j k))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
  destruct(YmD _ _ _ _ _ _ _ _ R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5&Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(YhX h i j k)))by(unfold s5;rewrite YkJ by discriminate;unfold s4;exact(Yrf _ _ _ _)).
  destruct(YmD _ _ _ _ _ _ _ _ R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6&Mz6).
destruct(Yo1 s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply YdFz in Q6;[|exact(proj1 W5)];destruct Q6 as(fee&dl& -> &Bd).
assert(Cov:fee<>Ykj ->YhX h i j k=n2w 0 \/w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5&M5&G5&C24&C32&C40).
refine(YdHl _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6); [unfold YF;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
  assert(Gas6:Yl s6 ev 64=panSem.Word gas).
{ unfold Yl,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite YkJ by discriminate;unfold s5;exact(Yrf _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(Yrf _ _ _ _)).
  destruct(YmD _ _ _ _ _ _ _ _ R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7&A7&_&_).
assert(Lb6:FLOOKUP(locals s6)(strlit "base")=Some(ValWord bs))by(unfold s6,s5,s4,s3,s2,s1;rewrite !YkJ by discriminate;exact Lb).
pose proof A7 as A7o;cbn[extra.OPT_MMAP eval]in A7;rewrite Lb6,Lw6,Lx6 in A7;cbn in A7.
destruct(Yo1 s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7o)as(-> & ->).
injection A7 as<-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yl s7 ev 64=panSem.Word gas)by(unfold Yl,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
  destruct(lreach_seq _ _ _ _ _ R7)as[(-> &_)|[Rl|(w8&E8&R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8&ls8&rt8&v8&z8&En8&Eb8& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(Yo1 s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite Yrf;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7&M7&G7&C24_7&C32_7&C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ybc(strlit "ev")64)=Some(ValWord gas)).
{ apply(Yfl gen ev 64 gas EvG);[exact(Ycr gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(YWQ gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after&_&Debit).
assert(Fin:fee<>Ykj).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord Ykj))as[Eq|NE].
- injection Eq as ->;change(w2n Ykj)with 18446744073709551615 in Debit;lia.
- destruct(YdGo aen z7 xa Ykj(ValWord tot)Ha Hb E7 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n Ykj)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YKq gen z8 ev v8 EvG Eb8)as(Gz8&Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YI _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yl,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite YkJ by discriminate;exact Lx6).
  destruct(lreach_seq _ _ _ _ _ R8)as[(-> &_)|[Rl|(w12&E12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(Yo1 s8 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W8)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx8;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(Ydm,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W8 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:Yl z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite<-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12 M10 Fr);[unfold YF;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Bn:w2n(YhX h i j k)<=Y3k).
{ destruct(Cov Fin)as[Z|Le];[rewrite Z;unfold Y3k;change(w2n(n2w 0:word 64))with 0;lia|].
assert(Cu:w2n cur<=2965299200).
{ destruct Buf0 as(f0&F0&L0&C0&T0);destruct Ar as(h1&f1&s1' & (_&F1&_) & (_&_&_&O1&O2&_));rewrite F0 in F1;injection F1 as<-.
assert(El:load_table(memory e)ev 32=cur)by(unfold load_table;unfold Yl in M32;rewrite M32;reflexivity).
rewrite El in C0;change(w2n s1'<=2965299200)in O2;clear -C0 T0 O1 O2;lia. }
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
pose proof(YlxM e een z12 ev mem cur cap(cur+dl)%w dl v12 M10 Fr Ev Ar Room Buf0 Ge M24 M32 M40 C24_10 C32_10 C40_10 Amount ltac:(lia)Eb12 T32);lia. }
set(s12:=set_locals(locals s8)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(YhX h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6,s5;rewrite !YkJ by discriminate;unfold s4;exact(Yrf _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6;rewrite YkJ by discriminate;exact Lm5. }
  destruct(lreach_seq _ _ _ _ _ R12)as[(-> &_)|[Rl|(w13&E13&R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> &_)|[Rl|(w14&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YJf in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdNE _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YJf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YmD _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&R14)];[notsite Here|].
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(Yo1 s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(YjS a b c d))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z14 a b c d v14 FLm E14)as ->.
destruct(YAW s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14&Gz14).
set(s14:=set_var(strlit "ms")_ _)in R14.
assert(C14:code s14=Yi)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C12).
destruct(YmD _ _ _ _ _ _ _ _ R14)as[(-> &_)|(b15&ls15&rt15&v15&z15&En15&E15&Sh15&R15)];[notsite Here|].
destruct(YAW s14 z15(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En15 E15)as(Mz15&Gz15).
apply YGb in R15;destruct R15 as(-> & ->).
set(u:=set_var(strlit "ds")v15(set_locals(locals s14)z15)).
cbn[YJ]in Here;destruct Here as[_ Ea];subst args.
intros vs sz Av N3;destruct(mmap_nth _ _ _ 3 _ Av eq_refl)as(y3&Y3&Ea3);rewrite N3 in Y3;injection Y3 as<-.
cbn[eval]in Ea3;unfold u in Ea3;rewrite YkJ in Ea3 by discriminate;unfold s14 in Ea3;rewrite YkJ in Ea3 by discriminate;rewrite Ln12 in Ea3;injection Ea3 as<-;exact Bn.
Qed.
Theorem YlxO {F}(e u:state 64 F)q args(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->YZ e ->YlxL e ev ->Yad e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->lreach(Yh guestFn_op_returndatacopy)e q u ->YJ q(strlit "memcpy")args ->forall dst src sz,extra.OPT_MMAP(eval u)args=Some[ValWord dst;ValWord src;ValWord sz] ->w2n sz<=Y3k.
Proof.
intros M Fr Ev Ar Room Buf0 M32 M64 Gb Al R Here.
destruct(Yl e ev 16)as[sp0]eqn:S16;destruct(Yl e ev 24)as[mem]eqn:M24;destruct(Yl e ev 40)as[cap]eqn:M40.
destruct(Yuu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold Yh in R;cbn[guestFn_op_returndatacopy body]in R.
  destruct(YmD _ _ _ _ _ _ _ _ R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
destruct(YGR v1 Sh1)as(a&b&c&d& ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
  destruct(YmD _ _ _ _ _ _ _ _ R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "rstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2&S2&G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
  destruct(YmD _ _ _ _ _ _ _ _ R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3&S3&G3).
destruct(YGR v3 Sh3)as(h&i&j&k& ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite YkJ by discriminate;unfold s2;rewrite YkJ by discriminate;unfold s1;exact(Yrf _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(Yrf _ _ _ _)).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YhN)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YhN);(strlit "size",YhN)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
  destruct(YmD _ _ _ _ _ _ _ _ R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4&Mz4).
destruct(Yo1 s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(YjS h i j k))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
  destruct(YmD _ _ _ _ _ _ _ _ R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5&Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(YhX h i j k)))by(unfold s5;rewrite YkJ by discriminate;unfold s4;exact(Yrf _ _ _ _)).
  destruct(YmD _ _ _ _ _ _ _ _ R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6&Mz6).
destruct(Yo1 s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply YdFz in Q6;[|exact(proj1 W5)];destruct Q6 as(fee&dl& -> &Bd).
assert(Cov:fee<>Ykj ->YhX h i j k=n2w 0 \/w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5&M5&G5&C24&C32&C40).
refine(YdHl _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6); [unfold YF;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
  assert(Gas6:Yl s6 ev 64=panSem.Word gas).
{ unfold Yl,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite YkJ by discriminate;unfold s5;exact(Yrf _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(Yrf _ _ _ _)).
  destruct(YmD _ _ _ _ _ _ _ _ R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7&A7&_&_).
cbn[extra.OPT_MMAP eval]in A7;rewrite Lw6,Lx6 in A7;cbn in A7.
destruct(Yo1 s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7)as(-> & ->).
injection A7 as<-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yl s7 ev 64=panSem.Word gas)by(unfold Yl,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
  destruct(lreach_seq _ _ _ _ _ R7)as[(-> &_)|[Rl|(w8&E8&R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8&ls8&rt8&v8&z8&En8&Eb8& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(Yo1 s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite Yrf;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7&M7&G7&C24_7&C32_7&C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ybc(strlit "ev")64)=Some(ValWord gas)).
{ apply(Yfl gen ev 64 gas EvG);[exact(Ycr gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(YWQ gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after&_&Debit).
assert(Fin:fee<>Ykj).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord Ykj))as[Eq|NE].
- injection Eq as ->;change(w2n Ykj)with 18446744073709551615 in Debit;lia.
- destruct(YdGo aen z7 xa Ykj(ValWord tot)Ha Hb E7 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n Ykj)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YKq gen z8 ev v8 EvG Eb8)as(Gz8&Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YI _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yl,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite YkJ by discriminate;exact Lx6).
  destruct(YmD _ _ _ _ _ _ _ _ R8)as[(-> &_)|(b9&ls9&rt9&v9&z9&En9&E9&Sh9&R9)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s8(strlit "sat_word")_ b9 ls9 rt9(strlit "rs")v9 z9 W8 ltac:(vm_compute;reflexivity)En9 E9)as(W9&Mz9).
set(s9:=set_var _ _ _)in R9,W9.
destruct(YmD _ _ _ _ _ _ _ _ R9)as[(-> &_)|(b10&ls10&rt10&v10&z10&En10&E10&Sh10&R10)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s9(strlit "add_sat")_ b10 ls10 rt10(strlit "endp")v10 z10 W9 ltac:(vm_compute;reflexivity)En10 E10)as(W10&Mz10).
set(s10:=set_var _ _ _)in R10,W10.
assert(Lx10:FLOOKUP(locals s10)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s10,s9;rewrite !YkJ by discriminate;exact Lx8).
  destruct(lreach_seq _ _ _ _ _ R10)as[(-> &_)|[Rl|(w11&E11&R11)]];[notsite Here| |].
{ destruct(YdNE _ _ _ _ _ _ Rl)as[(-> &_)|(gw&_&Rb)];[notsite Here|].
destruct(negb _);apply YJf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)|subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
apply YdNG in E11;subst w11.
  destruct(lreach_seq _ _ _ _ _ R11)as[(-> &_)|[Rl|(w12&E12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(Yo1 s10 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W10)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx10;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(Ydm,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W10 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:Yl z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite<-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12 M10 Fr);[unfold YF;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Bn:w2n(YhX h i j k)<=Y3k).
{ destruct(Cov Fin)as[Z|Le];[rewrite Z;unfold Y3k;change(w2n(n2w 0:word 64))with 0;lia|].
assert(Cu:w2n cur<=2965299200).
{ destruct Buf0 as(f0&F0&L0&C0&T0);destruct Ar as(h1&f1&s1' & (_&F1&_) & (_&_&_&O1&O2&_));rewrite F0 in F1;injection F1 as<-.
assert(El:load_table(memory e)ev 32=cur)by(unfold load_table;unfold Yl in M32;rewrite M32;reflexivity).
rewrite El in C0;change(w2n s1'<=2965299200)in O2;clear -C0 T0 O1 O2;lia. }
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
pose proof(YlxM e een z12 ev mem cur cap(cur+dl)%w dl v12 M10 Fr Ev Ar Room Buf0 Ge M24 M32 M40 C24_10 C32_10 C40_10 Amount ltac:(lia)Eb12 T32);lia. }
set(s12:=set_locals(locals s10)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(YhX h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !YkJ by discriminate;unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6,s5;rewrite !YkJ by discriminate;unfold s4;exact(Yrf _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !YkJ by discriminate;unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6;rewrite YkJ by discriminate;exact Lm5. }
  destruct(lreach_seq _ _ _ _ _ R12)as[(-> &_)|[Rl|(w13&E13&R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> &_)|[Rl|(w14&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YJf in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdNE _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YJf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YmD _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&R14)];[notsite Here|].
apply YGb in R14;destruct R14 as(-> & ->).
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(Yo1 s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(YjS a b c d))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z14 a b c d v14 FLm E14)as ->.
destruct(YAW s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14&Gz14).
cbn[YJ]in Here;destruct Here as[_ Ea];subst args.
intros dst src sz A;destruct(mmap3 _ _ _ _ _ _ _ A)as(_&_&A3).
cbn[eval]in A3;rewrite YkJ in A3 by discriminate;rewrite Ln12 in A3;injection A3 as<-;exact Bn.
Qed.
Theorem YlxP {F}(e u:state 64 F)q args(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->YZ e ->YlxL e ev ->Yad e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->lreach(Yh guestFn_op_keccak)e q u ->YJ q(strlit "keccak256")args ->forall p0 nv o,extra.OPT_MMAP(eval u)args=Some[p0;ValWord nv;o] ->w2n nv<=Y3k.
Proof.
intros M Fr Ev Ar Room Buf0 M32 M64 Gb Al R Here.
destruct(Yl e ev 16)as[sp0]eqn:S16;destruct(Yl e ev 24)as[mem]eqn:M24;destruct(Yl e ev 40)as[cap]eqn:M40.
destruct(Yuu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold Yh in R;cbn[guestFn_op_keccak body]in R.
  destruct(YmD _ _ _ _ _ _ _ _ R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "start")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
destruct(YGR v1 Sh1)as(a&b&c&d& ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
  destruct(YmD _ _ _ _ _ _ _ _ R1)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b3 ls3 rt3(strlit "size")v3 z3 _ W1 Fr Ev S1 En3 E3)as(W3&S3&G3).
destruct(YGR v3 Sh3)as(h&i&j&k& ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "start")=Some(quad a b c d)).
{ unfold s3;rewrite YkJ by discriminate;unfold s1;exact(Yrf _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(Yrf _ _ _ _)).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YhN)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YhN);(strlit "size",YhN)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
  destruct(YmD _ _ _ _ _ _ _ _ R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4&Mz4).
destruct(Yo1 s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(YjS h i j k))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
  destruct(YmD _ _ _ _ _ _ _ _ R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5&Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "start")=Some(quad a b c d))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(YhX h i j k)))by(unfold s5;rewrite YkJ by discriminate;unfold s4;exact(Yrf _ _ _ _)).
  destruct(YmD _ _ _ _ _ _ _ _ R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6&Mz6).
destruct(Yo1 s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply YdFz in Q6;[|exact(proj1 W5)];destruct Q6 as(fee&dl& -> &Bd).
assert(Cov:fee<>Ykj ->YhX h i j k=n2w 0 \/w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5&M5&G5&C24&C32&C40).
refine(YdHl _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6); [unfold YF;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
  assert(Gas6:Yl s6 ev 64=panSem.Word gas).
{ unfold Yl,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite YkJ by discriminate;unfold s5;exact(Yrf _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(Yrf _ _ _ _)).
  destruct(YmD _ _ _ _ _ _ _ _ R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7&A7&_&_).
cbn[extra.OPT_MMAP eval]in A7;rewrite Lw6,Lx6 in A7;cbn in A7.
destruct(Yo1 s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7)as(-> & ->).
injection A7 as<-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yl s7 ev 64=panSem.Word gas)by(unfold Yl,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
  destruct(lreach_seq _ _ _ _ _ R7)as[(-> &_)|[Rl|(w8&E8&R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8&ls8&rt8&v8&z8&En8&Eb8& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(Yo1 s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite Yrf;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7&M7&G7&C24_7&C32_7&C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ybc(strlit "ev")64)=Some(ValWord gas)).
{ apply(Yfl gen ev 64 gas EvG);[exact(Ycr gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(YWQ gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after&_&Debit).
assert(Fin:fee<>Ykj).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord Ykj))as[Eq|NE].
- injection Eq as ->;change(w2n Ykj)with 18446744073709551615 in Debit;lia.
- destruct(YdGo aen z7 xa Ykj(ValWord tot)Ha Hb E7 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n Ykj)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YKq gen z8 ev v8 EvG Eb8)as(Gz8&Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YI _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yl,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite YkJ by discriminate;exact Lx6).
assert(Ln8:FLOOKUP(locals s8)(strlit "n")=Some(ValWord(YhX h i j k))).
{ unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6,s5;rewrite !YkJ by discriminate;unfold s4;exact(Yrf _ _ _ _). }
  destruct(lreach_seq _ _ _ _ _ R8)as[(-> &_)|[Rl|(w12&E12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(Yo1 s8 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W8)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx8;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(Ydm,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W8 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:Yl z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite<-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12 M10 Fr);[unfold YF;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Bn:w2n(YhX h i j k)<=Y3k).
{ destruct(Cov Fin)as[Z|Le];[rewrite Z;unfold Y3k;change(w2n(n2w 0:word 64))with 0;lia|].
assert(Cu:w2n cur<=2965299200).
{ destruct Buf0 as(f0&F0&L0&C0&T0);destruct Ar as(h1&f1&s1' & (_&F1&_) & (_&_&_&O1&O2&_));rewrite F0 in F1;injection F1 as<-.
assert(El:load_table(memory e)ev 32=cur)by(unfold load_table;unfold Yl in M32;rewrite M32;reflexivity).
rewrite El in C0;change(w2n s1'<=2965299200)in O2;clear -C0 T0 O1 O2;lia. }
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
pose proof(YlxM e een z12 ev mem cur cap(cur+dl)%w dl v12 M10 Fr Ev Ar Room Buf0 Ge M24 M32 M40 C24_10 C32_10 C40_10 Amount ltac:(lia)Eb12 T32);lia. }
destruct(YmD _ _ _ _ _ _ _ _ R12)as[(-> &_)|(b13&ls13&rt13&v13&z13&_&_&_&R13)];[notsite Here|].
destruct(YmD _ _ _ _ _ _ _ _ R13)as[(-> &_)|(b14&ls14&rt14&v14&z14&_&_&_&R14)];[notsite Here|].
destruct(YmD _ _ _ _ _ _ _ _ R14)as[(-> &_)|(b15&ls15&rt15&v15&z15&_&_&_&R15)];[notsite Here|].
destruct(lreach_seq _ _ _ _ _ R15)as[(-> &_)|[Rl|(w16&_&R16)]];[notsite Here| |apply(nocall_reach(strlit "keccak256"))in R16;[exact(False_ind _(nocall_site _ _ _ R16 Here))|vm_compute;reflexivity]].
apply YGb in Rl;destruct Rl as(-> & ->);cbn[YJ]in Here;destruct Here as[_<-].
intros p0 nv o A;destruct(mmap3 _ _ _ _ _ _ _ A)as(_&A2&_).
cbn[eval]in A2;rewrite !YkJ in A2 by discriminate;cbn[locals set_locals]in A2;rewrite Ln8 in A2;injection A2 as<-;exact Bn.
Qed.
End QefQ.
Module QefR.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao QN QT QU QQ Qbx Qds QeC Qhc Qfo QmY QmX QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import Qbx QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import Qad QbIt Qbe QAT Q23 QdYX QJe QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Q9R QdYa Qat QdYb QbX QdYc.
Import QdYe Qax Qbt Qa4 Qef8 QefD Qef0.
Local Abbreviation work:=(@QbT.Ybq _).
Lemma copy_at {F} (s:state 64 F)a b c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=2952790016 ->QJ.entry_call s(strlit "memcpy") [a;b;c]body ls rt ->work(set_locals ls(dec_clock s))body(38+96*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va vb,extra.OPT_MMAP(eval s) [a;b;c]=Some[va;vb;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a),(eval s b);try discriminate Args;do 2 eexists;reflexivity. }
destruct A2 as(va&vb&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)copy_known A2 En)as(-> & ->).
refine(work_most _ _ _ _(YhwW _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 38 96 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
Section Heap.
Context {F:Type}.
Implicit Types s:state 64 F.
Definition room s:=exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=w2n Yy.
Lemma YlxQ s key sh f args q a b:mapped s ->room s ->YaI YoX f=Some a ->preserves_key(strlit "heap_ptr")6 f=true -> (forall u,mapped u ->room u ->Qef0.work u q b) ->Qef0.work s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros M(hp&Hp&Hi)A Safe Rest.
refine(Qef0.flat_bind _ _ _ _ _ _ a b(fun p ls rt=>Ylwl s f args p ls rt a M A)_).
intros p ls rt v z(vs&_&L&_)E.
apply Rest;[exact(YI _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
rewrite(proj1 M)in L;exists hp;split;[|exact Hi].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp)).
rewrite(YbM _ 6 f Safe vs _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)E);exact Hp.
Qed.
Lemma after_alloc s v z p ls rt:mapped s ->room s ->QJ.entry_call s(strlit "alloc") [Var Local(strlit "n")]p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->exists bytes,Ya(set_var(strlit "tmp")v(set_locals(locals s)z)) (strlit "n")bytes/\ w2n bytes<=2952790016.
Proof.
intros M(hp&Hp&Hi) (vs&A&L&_)Run.
rewrite(proj1 M)in L.
destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(bytes& -> &Arg& ->).
destruct(Yd8(set_locals ls(dec_clock s))z bytes v(proj1 M)Arg Run)as(h&Orig&Room&Limit&_).
exists bytes;split.
- apply QdYe.keep;[discriminate|].
cbn[extra.OPT_MMAP]in A;destruct(eval s(Var Local(strlit "n")))eqn:K;try discriminate A;injection A as ->;exact K.
- change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Orig;rewrite Hp in Orig;injection Orig as<-.
specialize(Room Hi);change(w2n Yy)with 2952790016 in Limit;lia.
Qed.
End Heap.
End QefR.
Module QefS.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Q9R QdYa Qat QdYb QbX QdYc QdYd.
  Local Abbreviation work:=(@QbT.Ybq _).
Local Abbreviation readb:=(Yh guestFn_buffer_read).
Local Abbreviation pushb:=(Yh guestFn_stack_push).
Import QdYe.
  Lemma YlxR {F} (s:state 64 F)a c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=2952790016 ->QJ.entry_call s(strlit "memzero") [a;c]body ls rt ->work(set_locals ls(dec_clock s))body(36+65*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va,extra.OPT_MMAP(eval s) [a;c]=Some[va;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a);try discriminate Args;eexists;reflexivity. }
destruct A2 as(va&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YlBm A2 En)as(-> & ->).
refine(work_most _ _ _ _(YhwX _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 36 65 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
Theorem wide_read {F} (s:state 64 F)sz:mapped s ->Ya s(strlit "size")sz ->w2n sz<=12509184 ->work s readb 252000000.
Proof.
intros M Sz Le;rewrite read_shape.
refine(work_most s _ _ _(YOP s _ _ _ _(1+((300+(38+96*(12509184/8+7)))+(1+((200+(36+65*(12509184/8+7)))+100))))_)_);[|vm_compute;discriminate].
intros v V;cbn[eval]in V;injection V as<-;set(s1:=set_var _ _ s).
assert(M1:mapped s1)by exact M.
assert(S1:Ya s1(strlit "size")sz)by(apply keep;[discriminate|exact Sz]).
assert(A1:Ya s1(strlit "avail") (n2w 0))by apply put.
clearbody s1.
apply flat_seq.
- refine(work_most s1 _ _ _(flat_if s1 _ _ _(200+(38+96*(12509184/8+7)))_ _)_);[| |vm_compute;discriminate].
+intros w _ _.
refine(work_most s1 _ _ _(flat_seq s1 _ _ 50(81+(38+96*(12509184/8+7))) (YlBl s1 _ _ M1 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros m Em;pose proof(YI _ _ _ _ Em M1)as Mm;destruct(YlBu _ _ Em)as(a&Q).
assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put);clear Q Em.
refine(work_most m _ _ _(flat_seq m _ _ 50(30+(38+96*(12509184/8+7))) (YlBl m _ _ Mm _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YI _ _ _ _ Eu Mm)as Mu;destruct(YlBs _ _ sz a Sm Am Eu)as(_&b&Ab&Lb).
refine(work_most u _ _ _(flat_call u _ _ _(38+96*(12509184/8+7)) (or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros body ls rt En;exact(QefR.copy_at u _ _(Var Local(strlit "avail"))b 12509184 body ls rt Mu Ab(N.le_trans _ _ _ Lb Le)ltac:(discriminate)En).
+intros w _ _;refine(work_most _ _ _ _(YlBe _)_);vm_compute;discriminate.
- intros u Eu;pose proof(YI _ _ _ _ Eu M1)as Mu.
assert(St:Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz).
{ destruct(if_none _ _ _ _ _ Eu)as(w&_&E2);destruct(negb _)in E2.
- destruct(seq_none _ _ _ _ E2)as(m&E3&E4);destruct(seq_none _ _ _ _ E4)as(m2&E5&E6).
destruct(YlBu _ _ E3)as(a&Q);assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put).
destruct(YlBs _ _ sz a Sm Am E5)as(S2&b&A2&L2).
split;[exact(YlBt _ _ _ _ _ _ E6 S2)|exists b;split;[exact(YlBt _ _ _ _ _ _ E6 A2)|exact L2]].
- rewrite(skip_none _ _ E2);split;[exact S1|exists(n2w 0);split;[exact A1|apply N.le_0_l]]. }
destruct St as(Su&b&Ab&Lb).
assert(Arg:eval u(Op Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-b)%w)).
{ unfold Ya in Su,Ab;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Su,Ab;reflexivity. }
assert(Small:w2n(sz-b)%w<=12509184).
{ assert(Q:w2n(sz-b)%w=w2n sz-w2n b)by(apply word_sub_w2n;apply WORD_LS;exact Lb);rewrite Q;lia. }
refine(work_most u _ _ _(flat_seq u _ _ _ 100(flat_call u _ _ _(36+65*(12509184/8+7)) (or_intror eq_refl)_) (fun x _=>_))_);[| |vm_compute;discriminate].
{ intros body ls rt En;exact(YlxR u _ _ _ 12509184 body ls rt Mu Arg Small ltac:(discriminate)En). }
refine(work_most _ _ _ _(flat_return _ _)_);vm_compute;discriminate.
Qed.
End QefS.
Module QefT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbDE.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 QU Qap QQ Qbe QJ QN Qqb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qao Qjy Qef8 Qef0 QbM Qay Qef9.
Import QefD QefR.
Section Output.
Context {F:Type}.
Implicit Types s e start:state 64 F.
Lemma flat_if s g p q a:(forall w,eval s g=Some(ValWord w) ->w<>n2w 0 ->work s p a) ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0 ->work s q a) ->work s(If g p q) (YA(If g p q)+a).
Proof.
intros P Q r t k E good W;rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[v|]eqn:G;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct v as[[w]|x|x y];try solve[injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W;rewrite<-?YaO in W.
- apply bool_decide_spec in Z;destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q w eq_refl Z _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
- assert(Nz:w<>n2w 0)by(intros Eq;assert(T:bool_decide(w=n2w 0)=true)by(apply bool_decide_spec;exact Eq);congruence).
destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl Nz _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
Qed.
Lemma YlxS s a b w:mapped s ->Ya s(strlit "n")w ->w2n w<=2952790016 ->work s(panLang.Call(Some(None,None))(strlit "memcpy")[a;b;Var Local(strlit "n")]) (YA(panLang.Call(Some(None,None))(strlit "memcpy")[a;b;Var Local(strlit "n")])+(38+96*(2952790016/8+7))).
Proof.
intros M H L;apply Qef0.flat_call;intros body ls rt E;apply ordinary.
exact(QefR.copy_at s a b(Var Local(strlit "n"))w 2952790016 body ls rt M H L(N.le_refl _)E).
Qed.
Lemma staged s:mapped s ->room s ->work s YS5 80000000000.
Proof.
intros M R;unfold YS5.
eapply weaken;[eapply YlxQ with(b:=79000000000);[exact M|exact R|vm_compute;reflexivity|vm_compute;reflexivity|]|vm_compute;discriminate].
intros u Mu Ru.
eapply weaken;[eapply Qef0.flat_bind with(b:=78000000000);[intros p ls rt;eapply Ylwl;[exact Mu|vm_compute;reflexivity]|]|vm_compute;discriminate].
intros p ls rt v z Entry Run.
destruct(after_alloc u v z p ls rt Mu Ru Entry Run)as(w&H&L).
pose proof(YI _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u))))as Mz.
eapply weaken;[eapply Qef0.flat_seq with(b:=38000000000);[eapply YlxS;[exact Mz|exact H|exact L]|]|vm_compute;discriminate].
intros x X;pose proof(YI _ _ _ _ X Mz)as Mx.
eapply weaken;[eapply Qef0.flat_seq with(b:=10000000);[eapply YlxS;[exact Mx|exact(QdYe.YlBt _ _ _ _ _ _ X H)|exact L]|]|vm_compute;discriminate].
intros y Y;apply small_rest;[exact(YI _ _ _ _ Y Mx)|vm_compute;reflexivity].
Qed.
End Output.
End QefT.
Module QefU.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QaF QQ QbF QJ Qab QlZ QoQ QY QN QG Qu0.
Import QdLM Quv QbS FrameIterationWork Qa2.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK QSs Qoj Qf1.
Import Base Classical.
Import Qav Qoj Qf1 QAL QFj QhE.
Import SiteTracker QQ QN Qcs Qab.
Import QdLM QdLN.
Import QaF FrameIterationWork QbS.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
Import QTD QXN QdNA Qca Qbc QfQ.
Open Scope hol_string_scope.
Open Scope N_scope.
Import QgJ Qeez QtY Qef0 QefA QHv Qap QjS.
Definition is_selected f k:bool:=round_check f k&&forallb(YqG[f](YlQ f)(YmW f))(functions guestAst) &&Qav.excludes_site(YlQ f)(YmW f)YR&&forallb(YaD(fun p=>Yj2 p(bodyof f))(in_list(YY8(bodyof f))))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Yj2 p(bodyof f))(in_list(YY8(bodyof f))))(YBP(bodyof f)) &&forallb(in_list(YY8(bodyof f)))(ep_callees(bodyof f)) &&YlQ f(bodyof f).
Section Rounds.
Context {F:Type}.
Theorem selected_budget(start h t en:state 64 F)f k p n ev rec:mapped start ->mapped h ->reached QG.entry_call start YR h ->evaluate(YR,h)=(None,t) ->YH ev ->w2n rec+104<=w2n ev ->Ykx h h ev rec ->is_selected f k=true -> (exists cost,Ygr(n2w k)dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(p,One)) ->reached YR h dispatcher en -> (forall s,reached dispatcher en p s ->Ykx h s ev rec ->reached QG.entry_call start p s ->Qef0.work s p n) ->YaW dispatcher en(f,n).
Proof.
intros M Mh At Done Fr Gap B Ck Route Fn There Price ps q sh D.
cbn[fst]in D;rewrite Fn in D;injection D as<- <- <-.
assert(Bd:p=bodyof f)by(unfold bodyof;rewrite Fn;reflexivity).
subst p;cbn[snd];intros z r u j Z Mz Eval _ W.
pose proof(reached_trans _ _ _ _ _ _ There Z)as Rz.
pose proof(proj1 Mh)as Ch;unfold is_selected in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(YlwW f k h y t c args(bodyof f)ls rt Done Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
assert(Empty:ls=FEMPTY).
{ destruct En as(vs&_&L&_);unfold lookup_code in L;rewrite Cy,Fn in L;destruct(_&&_)%bool in L;[exact(eq_sym(f_equal(fun v=>match v with Some(_, (a,_))=>a|None=>FEMPTY end)L))|discriminate L]. }
subst y ls.
set(d:=Ybp(YaZ h)pc)in*.
refine(Price _ Z(YFs h h(set_locals FEMPTY(dec_clock(Ya2(Ybp(YaZ h)pc)(n2w k))))ev rec eq_refl B) (reached_trans _ _ _ _ _ _ At Rz)r u j Eval _ W).
destruct(evaluate(Yz,d))as[o fin]eqn:Call;cbn[fst]in Whole;subst o.
pose proof(YlwX d fin _ f _ Route Fn Mh Fetch Call)as Flow.
rewrite Eval in Flow;destruct r;[exact Flow|exact Logic.I].
Qed.
End Rounds.
End QefU.
Module QefV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap Qbe QJ QN Qqb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qjy Qef8 Qef0 QbM Qef9.
Import QefD.
Lemma YlxT:QefU.is_selected(strlit "op_returndatacopy")62=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Output.
Context {F:Type}.
Implicit Types s e start:state 64 F.
Lemma passed s(u:state 64 F)g f x:evaluate(If g(Raise f x)panLang.Skip,s)=(None,u) ->u=s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;repeat match type of Run with context[match ?c with _=>_ end]=>destruct c end;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;reflexivity.
Qed.
End Output.
End QefV.
Module QefW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk QZ Qee Qa3 Qbp QaP QaH QT Ql5 QU Qap QbD QQ Qbe Qaq QJ QN QG QHv Qqb Qar Qge Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qao Qjy Qef6 Qef7 Qef8 Qef0 QbM Qef9 Qa8 Qbx QmX.
Import Qge Qac Qbf Qbx QmX Qao Qjy Qef6 Qef7 Qef8 Qef0 QbM Qe0 QefQ QefS.
Import SiteTracker Qaq QaG QZ Qa2 Qge Qee Qar QbD.
Import lemmas.
Import list.
Import alist.
Local Opaque Y3k.
  Definition YlxU {F}(s:state 64 F)(ev:word 64):Prop:=YF s ev/\YZ s/\YlxL s ev/\Yad s ev/\ exists cur gas,Yl s ev 32=panSem.Word cur/\Yl s ev 64=panSem.Word gas/\w2n gas<=200000000/\w2n cur mod 32=0.
Lemma entry_ready {F}(o s:state 64 F)ev rec:Ykx o s ev rec ->YdU s ev ->spendable s ev<=30000002 ->YlxU s ev.
Proof.
intros((((V&_&_& (b0&h0&cap&fp&top&_&_&_&_&_&_&_&Sp&Fp&_&Order&Before)) &_) &_) &Buf&Ar) (cur&C&Al)Few.
split;[exact V|split;[exact Ar|split;[exists fp,top;auto|split;[exact Buf|]]]].
exists cur;destruct(Yl s ev 64)as[g]eqn:G;exists g;split;[exact C|split;[reflexivity|split;[|exact Al]]].
unfold spendable,Ybw in Few;rewrite G in Few;lia.
Qed.
Lemma YlxV {F}(s:state 64 F)f args body ls rt ps b sh:code s=Yi ->FLOOKUP Yi f=Some(ps,(b,sh)) ->QJ.entry_call s f args body ls rt ->exists vs,extra.OPT_MMAP(eval s)args=Some vs/\List.map snd ps=List.map(shape_of(a:=64))vs/\body=b/\ls=FEMPTY|++ZIP(List.map fst ps,vs).
Proof.
intros C D(vs&V&L&_);exists vs;split;[exact V|];unfold lookup_code in L;rewrite C,D in L.
destruct(andb _ _)eqn:K in L;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in K as[_ K];apply bool_decide_spec in K;split;[|split;reflexivity].
clear -K;induction K as[|q w qs ws E _ IH];[reflexivity|cbn[List.map];rewrite IH;f_equal;exact E].
Qed.
  Lemma YlxW {F}(s:state 64 F)p n:mapped s ->(match Yda(YaI QefK.revised)p with Some m=>m<=?n|None=>false end)=true ->work s p n.
Proof. intros M Q;apply ordinary;exact(QefN.YlxH s p n M Q). Qed.
Section Walk.
Context {F:Type}.
Implicit Types s e start:state 64 F.
Lemma Y4G root(e0:state 64 F)start e s key sh f args q ev rec a b:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(DecCall key sh f args q)s ->lreach root e0(DecCall key sh f args q)s ->YaI YoX f=Some a ->(f=strlit "stack_pop" \/arithmetic_reader 12 f=true) -> (forall u,reached QG.entry_call start q u ->Ykx e u ev rec ->lreach root e0 q u ->work u q b) ->work s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros M Fr Gap B Hit Lr A Kind Rest.
pose proof(path_mapped _ _ _ _ M Hit)as Ms.
refine(Ylwk _ _ _ _ _ _ a b(fun p ls rt=>Ylwl s f args p ls rt a Ms A)_).
intros p ls rt v z Entry Run Sh Rt.
apply Rest.
- eapply reached_child;[exact Hit|econstructor;eassumption].
- destruct Kind as[Pop|Read].
+exact(slot_call s z e ev rec f args p ls rt _(or_introl Pop)Ms Fr Gap B Entry Run Logic.I).
+destruct Entry as(vs&_&D&_);rewrite(proj1 Ms)in D.
apply(YFs e s _ ev rec);[|exact B].
exact(Yb3 12 f Read vs p ls rt D(set_locals ls(dec_clock s))z _(proj1 Ms)Run).
- eapply lrs;[exact Lr|econstructor;eassumption].
Qed.
Lemma YlxX root(e0:state 64 F)start e s ev rec args q n:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")args)q)s ->lreach root e0(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")args)q)s -> (forall u,reached QG.entry_call start q u ->Ykx e u ev rec ->lreach root e0 q u ->work u q n) ->work s(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")args)q) (1+((YA(panLang.Call(Some(None,None))(strlit "charge_gas")args)+33)+n)).
Proof.
intros M Fr Gap B Hit Lr Rest.
pose proof(path_mapped _ _ _ _ M Hit)as Ms.
apply Qef0.flat_seq.
- apply Qef0.flat_call;intros p ls rt Entry.
apply ordinary;refine(Ylwl s _ _ p ls rt 33 Ms _ Entry);vm_compute;reflexivity.
- intros u Run;apply Rest;[eapply reached_child;[exact Hit|exact(seq_right_run _ _ _ _ Run)]| |exact(lrs _ _ _ _ _ _ Lr(l_seqr _ _ _ _ Run))].
destruct(Qjy.call_none _ _ _ _ Run)as(p&ls&rt&v&z&Entry&E& ->).
exact(slot_call s z e ev rec _ args p ls rt _(or_intror eq_refl)Ms Fr Gap B Entry E Logic.I).
Qed.
Lemma YlxY root(e0:state 64 F)start e s ev rec args q n:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->reached QG.entry_call start(Seq(panLang.Call(Some(None,None))(strlit "extend_memory")args)q)s ->lreach root e0(Seq(panLang.Call(Some(None,None))(strlit "extend_memory")args)q)s -> (forall u,mapped u ->lreach root e0 q u ->work u q n) ->work s(Seq(panLang.Call(Some(None,None))(strlit "extend_memory")args)q) (1+((YA(panLang.Call(Some(None,None))(strlit "extend_memory")args)+203280000)+n)).
Proof.
intros M Fr Gap B Hit Lr Rest;apply Qef0.flat_seq.
- exact(Ylwj start e s ev rec _ M Fr Gap B(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))).
- intros u E;exact(Rest u(YI _ _ _ _ E(path_mapped _ _ _ _ M Hit))(lrs _ _ _ _ _ _ Lr(l_seqr _ _ _ _ E))).
Qed.
Lemma YlxZ root(e0:state 64 F)s key sh f args q a b:mapped s ->lreach root e0(DecCall key sh f args q)s ->YaI YoX f=Some a -> (forall u,mapped u ->lreach root e0 q u ->work u q b) ->work s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros Ms Lr A Rest;refine(Ylwk _ _ _ _ _ _ a b(fun p ls rt=>Ylwl s f args p ls rt a Ms A)_).
intros p ls rt v z Entry Run Sh Rt;apply Rest;[exact(YI _ _ _ _ Run(Ms:mapped(set_locals ls(dec_clock s))))|eapply lrs;[exact Lr|econstructor;eassumption]].
Qed.
Lemma Ylxa root(e0:state 64 F)s g p rest n m:mapped s ->lreach root e0(Seq(If g p panLang.Skip)rest)s -> (lreach root e0 p s ->work s p n) -> (match Yda(YaI QefK.revised)rest with Some j=>j<=?m|None=>false end)=true ->work s(Seq(If g p panLang.Skip)rest) (1+((YA(If g p panLang.Skip)+(n+1))+m)).
Proof.
intros Ms Lr P Small;apply Qef0.flat_seq.
- apply QefT.flat_if.
+intros w G Nz;apply(weaken s p n(n+1));[apply P|lia].
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Lr(l_seql _ _ _)) (l_branch _ _ _ _ _ G))as Q.
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Q].
+intros w _ _;apply(weaken s panLang.Skip 1(n+1));[apply(YlxW s panLang.Skip 1 Ms);vm_compute;reflexivity|lia].
- intros u E;exact(YlxW u rest m(YI _ _ _ _ E Ms)Small).
Qed.
  Theorem Ylxb start e s ev rec bs:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->YlxU s ev ->FLOOKUP(locals s)(strlit "base")=Some(ValWord bs) ->reached QG.entry_call start(Yh guestFn_copy_from_buffer)s ->work s(Yh guestFn_copy_from_buffer)456000000.
Proof.
intros M Fr Gap B(V&Ar&Room&Buf&cur&gas&C32&C64&Few&Al)Base Hit.
pose proof(YlxN s)as Len.
pose proof(lr0(Yh guestFn_copy_from_buffer)s)as Lr.
assert(Known:forall u q args vs sz,lreach(Yh guestFn_copy_from_buffer)s q u ->YJ q(strlit "buffer_read")args ->extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 3=Some(ValWord sz) ->w2n sz<=12509184)by(intros u q args vs sz L H A N;exact(Len u q args bs ev cur gas(path_mapped _ _ _ _ M Hit)Fr V Ar Room Buf C32 C64 Few Al Base L H vs sz A N)).
clear Len;unfold Yh in Hit,Lr|-*;cbn[guestFn_copy_from_buffer body]in Hit,Lr,Known|-*.
match type of Known with forall u q args vs sz,lreach ?r _ _ _ ->_=>set(root:=r)in Known end.
set(e0:=s)in Known.
match type of Lr with lreach ?r _ _ _=>change(lreach root e0 r s)in Lr end;clearbody root e0.
eapply weaken;[eapply(Y4G root e0)with(b:=455900000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x0 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=455800000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x1 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=455700000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x2 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=455600000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x3 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=455500000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x4 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(a:=470)(b:=455490000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x5 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=455400000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x6 Hit B Lr.
eapply weaken;[eapply(YlxX root e0)with(n:=455390000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|]|vm_compute;discriminate].
clear B Hit Lr;intros x7 Hit B Lr.
eapply weaken;[eapply(YlxY root e0)with(n:=252100000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|]|vm_compute;discriminate].
clear B Hit Lr;intros u Mu Lr.
eapply weaken;[eapply(Ylxa root e0)with(n:=252090000)(m:=1000);[exact Mu|exact Lr| |vm_compute;reflexivity]|vm_compute;discriminate].
clear Lr;intros Lr.
eapply weaken;[eapply(YlxZ root e0)with(b:=252080000);[exact Mu|exact Lr|vm_compute;reflexivity|]|vm_compute;discriminate].
clear Lr;intros y My Lr.
eapply weaken;[eapply(YlxZ root e0)with(b:=252070000);[exact My|exact Lr|vm_compute;reflexivity|]|vm_compute;discriminate].
clear Lr;intros z Mz Lr.
eapply weaken;[eapply Qef0.flat_call with(a:=252000000)|vm_compute;discriminate].
intros p ls rt En.
assert(Fn:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct(YlxV z _ _ p ls rt _ _ _(proj1 Mz)Fn En)as(vs&Vs&Sh& -> & ->).
destruct vs as[|v0[|v1[|v2[|v3[|v4[|? ?]]]]]];try discriminate Sh.
destruct v3 as[[sz]| |];try discriminate Sh.
pose proof(Known z _ _ _ sz Lr(conj eq_refl eq_refl)Vs eq_refl)as Le.
apply ordinary;refine(QefS.wide_read _ sz(Mz:mapped(set_locals _(dec_clock z)))_ Le).
unfold Ya;cbn[set_locals locals List.map fst ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
  Theorem returned_work start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->YlxU s ev ->reached QG.entry_call start(Yh guestFn_op_returndatacopy)s ->work s(Yh guestFn_op_returndatacopy)354500000.
Proof.
intros M Fr Gap B(V&Ar&Room&Buf&cur&gas&C32&C64&Few&Al)Hit.
pose proof(lr0(Yh guestFn_op_returndatacopy)s)as Lr.
assert(Known:forall u q args d a sz,lreach(Yh guestFn_op_returndatacopy)s q u ->YJ q(strlit "memcpy")args ->extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord a;ValWord sz] ->w2n sz<=12509184)by(intros u q args d a sz L H A;exact(YlxO s u q args ev cur gas(path_mapped _ _ _ _ M Hit)Fr V Ar Room Buf C32 C64 Few Al L H d a sz A)).
unfold Yh in Hit,Lr|-*;cbn[guestFn_op_returndatacopy body]in Hit,Lr,Known|-*.
match type of Known with forall u q args d a sz,lreach ?r _ _ _ ->_=>set(root:=r)in Known end.
set(e0:=s)in Known.
match type of Lr with lreach ?r _ _ _=>change(lreach root e0 r s)in Lr end;clearbody root e0.
eapply weaken;[eapply(Y4G root e0)with(b:=354400000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x0 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=354300000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x1 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=354200000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x2 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=354100000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x3 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=354000000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x4 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(a:=470)(b:=353990000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x5 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=353900000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x6 Hit B Lr.
eapply weaken;[eapply(YlxX root e0)with(n:=353890000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|]|vm_compute;discriminate].
clear B Hit Lr;intros x7 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=353880000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x8 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=353870000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x9 Hit B Lr.
eapply weaken;[eapply Qef0.flat_seq with(a:=1000)(b:=353860000)|vm_compute;discriminate].
{ apply YlxW;[exact(path_mapped _ _ _ _ M Hit)|vm_compute;reflexivity]. }
intros x10 Run;pose proof(QefV.passed _ _ _ _ _ Run)as Eq;subst x10.
pose proof(lrs _ _ _ _ _ _ Lr(l_seqr _ _ _ _ Run))as Lr2;pose proof(reached_child _ _ _ _ _ _ Hit(seq_right_run _ _ _ _ Run))as Hit2.
clear Run Lr Hit;rename Lr2 into Lr;rename Hit2 into Hit.
eapply weaken;[eapply(YlxY root e0)with(n:=150400000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|]|vm_compute;discriminate].
clear B Hit Lr;intros u Mu Lr.
eapply weaken;[eapply(Ylxa root e0)with(n:=150300000)(m:=1000);[exact Mu|exact Lr| |vm_compute;reflexivity]|vm_compute;discriminate].
clear Lr;intros Lr.
eapply weaken;[eapply(YlxZ root e0)with(b:=150200000);[exact Mu|exact Lr|vm_compute;reflexivity|]|vm_compute;discriminate].
clear Lr;intros z Mz Lr.
eapply weaken;[eapply Qef0.flat_call with(a:=38+96*(12509184/8+7))|vm_compute;discriminate].
intros p ls rt En.
destruct(YlxV z _ _ p ls rt _ _ _(proj1 Mz)QdYe.copy_known En)as(vs&Vs&Sh&_&_).
destruct vs as[|v0[|v1[|v2[|? ?]]]];try discriminate Sh.
destruct v0 as[[d]| |];try discriminate Sh;destruct v1 as[[a]| |];try discriminate Sh;destruct v2 as[[sz]| |];try discriminate Sh.
pose proof(Known z _ _ d a sz Lr(conj eq_refl eq_refl)Vs)as Le.
apply ordinary;refine(QefR.copy_at z _ _ _ sz 12509184 p ls rt Mz _ Le ltac:(discriminate)En).
destruct(mmap3 _ _ _ _ _ _ _ Vs)as(_&_&E3);exact E3.
Qed.
End Walk.
End QefW.
Module QefX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap QQ Qbe QJ QN QG QHv Qqb Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qao Qjy Qef8 Qef0 QbM Qay Qef9.
Import list.
Import alist.
Section Output.
Context {F:Type}.
Implicit Types s e start:state 64 F.
Lemma input_site start e s ev rec args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->QefW.YlxU s ev ->reached QG.entry_call start(Seq(panLang.Call(Some(None,None))(strlit "copy_from_buffer")args) (panLang.Return(panLang.Const(n2w 0))))s ->work s(Seq(panLang.Call(Some(None,None))(strlit "copy_from_buffer")args) (panLang.Return(panLang.Const(n2w 0)))) (1+((YA(panLang.Call(Some(None,None))(strlit "copy_from_buffer")args)+456000000)+40)).
Proof.
intros M Fr Gap B Ready Hit;apply Qef0.flat_seq.
- apply Qef0.flat_call;intros p ls rt En.
pose proof En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "copy_from_buffer")=Some( [(strlit "base",One);(strlit "buf",One);(strlit "buf_len",One)],(Yh guestFn_copy_from_buffer,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Hit)as Ms.
destruct(QefW.YlxV s _ _ p ls rt _ _ _(proj1 Ms)Fn En)as(ws&Ws&Sh& -> & ->).
destruct ws as[|v0[|v1[|v2[|? ?]]]];try discriminate Sh;destruct v0 as[[bs]| |];try discriminate Sh.
refine(QefW.Ylxb start e(set_locals _(dec_clock s))ev rec bs M Fr Gap B Ready _ _).
{ cbn[set_locals locals List.map fst ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
eapply reached_child;[eapply reached_child;[exact Hit|apply seq_left_run]|econstructor;exact En].
- intros u _ r t k E L W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate.
Qed.
Lemma priced_dec s x sh exp p a: (forall v,eval s exp=Some v ->sh=shape_of v ->work(set_var x v s)p a) ->work s(Dec x sh exp p) (YA(Dec x sh exp p)+a).
Proof.
intros H r t k E Good W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s exp)as[v|]eqn:Val;[destruct(bool_decide _)eqn:Sh|];try solve[injection W as<-;lia].
rewrite<-YaO in W.
match type of W with context[source_work _ _ ?entry] =>destruct(Yaz YA p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[z u]eqn:R;injection E as<- _;pose proof(H v eq_refl(proj1(bool_decide_spec _)Sh)_ _ _ R Good J)end.
injection W as<-;lia.
Qed.
Theorem code_work start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->QefW.YlxU s ev ->reached QG.entry_call start(Yh guestFn_op_codecopy)s ->work s(Yh guestFn_op_codecopy)457000000.
Proof.
intros M Fr Gap B Ready Hit;unfold Yh in Hit|-*;cbn[guestFn_op_codecopy body]in Hit|-*.
eapply weaken;[eapply input_site;[exact M|exact Fr|exact Gap|exact B|exact Ready|exact Hit]|vm_compute;discriminate].
Qed.
Theorem calldata_work start e s ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->QefW.YlxU s ev ->reached QG.entry_call start(Yh guestFn_op_calldatacopy)s ->work s(Yh guestFn_op_calldatacopy)457000000.
Proof.
intros M Fr Gap B Ready Hit;unfold Yh in Hit|-*;cbn[guestFn_op_calldatacopy body]in Hit|-*.
eapply weaken;[eapply priced_dec with(a:=456000100)|vm_compute;discriminate].
intros v V Sh.
eapply weaken;[eapply input_site;[exact M|exact Fr|exact Gap|exact B|exact Ready|eapply reached_child;[exact Hit|eapply dec_run;eassumption]]|vm_compute;discriminate].
Qed.
End Output.
End QefX.
Module QefY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap QQ Qbe Qaq QJ QY QN QG QHv Qqb Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qjy Qef8 Qef0 QbM Qef9 QmX.
Import Qac Qkw QmX QjS Qjy Qef8 Qef0 QbM Qe0 QefQ QefS.
Import SiteTracker Qaq Qa2 Qee.
Import lemmas.
Import list.
Import alist.
Import QjS Qfo QeC Qkw QmX QefW.
Local Opaque Y3k.
Definition hash_fee:N:=1336400000.
Lemma Ylxc:Qqj.sharp_steps 12509184<=?hash_fee=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylxd n m:n<=m ->Qqj.sharp_steps n<=Qqj.sharp_steps m.
Proof.
intro H;unfold Qqj.sharp_steps;pose proof(N.Div0.div_le_mono n m 136 H).
apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
  Theorem Ylxe {F}(s:state 64 F)args p ls rt vp n vo:mapped s ->QJ.entry_call s(strlit "keccak256")args p ls rt ->extra.OPT_MMAP(eval s)args=Some[vp;ValWord n;vo] ->w2n n<=12509184 ->work(set_locals ls(dec_clock s))p hash_fee.
Proof.
intros M En V Le;destruct(YlxV s _ _ p ls rt _ _ _(proj1 M)QBr.Ya6B En)as(vs&Vs&Sh& -> & ->).
rewrite V in Vs;injection Vs as<-;apply ordinary;intros r t k E Nt W.
assert(Small:forall j,j<=Qqj.sharp_price[vp;ValWord n;vo] ->j<=hash_fee).
{ intros j J;refine(N.le_trans _ _ _ J _);change(Qqj.sharp_steps(w2n n)<=hash_fee).
refine(N.le_trans _ _ _(Ylxd _ _ Le)_);apply N.leb_le;exact Ylxc. }
pose proof(Qqj.keccak_spec F _ _ _ QBr.Ya6B(set_locals _(dec_clock s)) (Qds.Build_world(memory s)(fun x=>FLOOKUP(globals s)x)) [vp;ValWord n;vo] (fun j=>j<=hash_fee)(fun _ _ j=>j<=hash_fee) (M:mapped(set_locals _(dec_clock s))) (conj eq_refl(fun _=>eq_refl))eq_refl Sh(conj Small(fun _ _ j J _=>Small j J))r t k E Nt W)as Out.
destruct r as[[| | | |v| |]|];try exact Out;destruct Out as(_&_&Out);exact Out.
Qed.
Theorem Ylxf {F} top en(start e s:state 64 F)ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->YlxU s ev ->reached QG.entry_call start(Yh guestFn_op_keccak)s ->reached top en(Yh guestFn_op_keccak)s ->YaW top en(strlit "stack_push",396009) ->work s(Yh guestFn_op_keccak)1541680000.
Proof.
intros M Fr Gap B(V&Ar&Room&Buf&cur&gas&C32&C64&Few&Al)Hit Site Push.
pose proof(lr0(Yh guestFn_op_keccak)s)as Lr.
assert(Known:forall u q args d a sz,lreach(Yh guestFn_op_keccak)s q u ->YJ q(strlit "keccak256")args ->extra.OPT_MMAP(eval u)args=Some[d;ValWord sz;a] ->w2n sz<=12509184)by(intros u q args d a sz L H A;exact(YlxP s u q args ev cur gas(path_mapped _ _ _ _ M Hit)Fr V Ar Room Buf C32 C64 Few Al L H d sz a A)).
unfold Yh in Hit,Lr,Site|-*;cbn[guestFn_op_keccak body]in Hit,Lr,Known,Site|-*.
match type of Known with forall u q args d a sz,lreach ?r _ _ _ ->_=>set(root:=r)in Known end.
set(e0:=s)in Known.
match type of Lr with lreach ?r _ _ _=>change(lreach root e0 r s)in Lr;change(reached top en root e0)in Site end;clearbody root e0.
eapply weaken;[eapply(Y4G root e0)with(b:=1541670000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x0 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=1541660000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x1 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=1541650000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x2 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=1541640000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x3 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(a:=470)(b:=1541630000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x4 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=1541620000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x5 Hit B Lr.
eapply weaken;[eapply(YlxX root e0)with(n:=1541610000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|]|vm_compute;discriminate].
clear B Hit Lr;intros x7 Hit B Lr.
eapply weaken;[eapply(YlxY root e0)with(n:=1338200000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|]|vm_compute;discriminate].
clear B Hit Lr;intros u Mu Lr.
eapply weaken;[eapply(YlxZ root e0)with(b:=1338100000);[exact Mu|exact Lr|vm_compute;reflexivity|]|vm_compute;discriminate].
clear Mu Lr;intros u1 Mu Lr.
eapply weaken;[eapply(YlxZ root e0)with(b:=1338000000);[exact Mu|exact Lr|vm_compute;reflexivity|]|vm_compute;discriminate].
clear Mu Lr;intros u2 Mu Lr.
eapply weaken;[eapply(YlxZ root e0)with(b:=1337900000);[exact Mu|exact Lr|vm_compute;reflexivity|]|vm_compute;discriminate].
clear Mu Lr;intros u3 Mu Lr.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lr))as There.
lazymatch goal with|-work _(Seq ?call ?rest)_=>assert(Q:(match cost(known(YBM[(strlit "stack_push",396009)])sharp_rows)Yea 200 rest[]with Some j=>rc j<=?1000000|None=>false end)=true)by(vm_compute;reflexivity)end.
eapply weaken;[eapply Qef0.flat_seq with(b:=1000000)|].
{ eapply Qef0.flat_call with(a:=hash_fee);intros p ls rt En.
destruct(YlxV u3 _ _ p ls rt _ _ _(proj1 Mu)QBr.Ya6B En)as(vs&Vs&Sh&_&_).
destruct vs as[|v0[|v1[|v2[|? ?]]]];try discriminate Sh;destruct v1 as[[sz]| |];try discriminate Sh.
exact(Ylxe u3 _ p ls rt v0 sz v2 Mu En Vs(Known u3 _ _ v0 v2 sz(lrs _ _ _ _ _ _ Lr(l_seql _ _ _)) (conj eq_refl eq_refl)Vs)). }
{ intros z E;destruct(cost _ _ _ _ _)as[j|]eqn:Qj in Q;[|discriminate Q];apply N.leb_le in Q.
apply ordinary;intros r t k Ev Nt W;refine(N.le_trans _ _ _ _ Q).
eapply(YakE top en YoX Yea YHQ Ykdq sharp_rows _ 200 _ j(YSl F) (YMa top en _(List.Forall_cons _ Push(List.Forall_nil _)))Qj z r t k).
- exact(reached_child _ _ _ _ _ _ There(seq_right_run _ _ _ _ E)).
- exact(YI _ _ _ _ E Mu).
- exact Ev.
- exact Nt.
- exact W. }
vm_compute;discriminate.
Qed.
End QefY.
Module QefZ.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QaF QQ QbF QJ Qab QlZ QoQ QY QN QG Qu0.
Import QdLM Quv QbS FrameIterationWork Qa2.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK QSs Qoj Qf1.
Import Base Classical.
Import Qav Qoj Qf1 QAL QFj QhE.
Import SiteTracker QQ QN Qcs Qab.
Import QdLM QdLN.
Import QaF FrameIterationWork QbS.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
Import QTD QXN QdNA Qca Qbc QfQ.
Open Scope hol_string_scope.
Open Scope N_scope.
Import QgJ Qeez QtY Qef0 QefA QHv Qap QjS.
  Definition Ylxg(p:prog 64):bool:=match p with|Seq(panLang.Call _ _(_::panLang.Load _(Op _(Var Global _::_))::_))_=>true|_=>false end.
Definition identifies f(p:prog 64):bool:=YlQ f p&&Ylxg p.
Lemma identifies_digest f p:identifies f p=true ->Yj2 p(bodyof f)=true.
Proof. unfold identifies;rewrite andb_true_iff;intros[H _];exact(Ysw _ _ H). Qed.
Definition is_selected f k:bool:=round_check f k&&forallb(YqG[f](identifies f)(YmW f))(functions guestAst) &&Qav.excludes_site(identifies f)(YmW f)YR&&forallb(YaD(fun p=>Yj2 p(bodyof f))(in_list(YY8(bodyof f))))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Yj2 p(bodyof f))(in_list(YY8(bodyof f))))(YBP(bodyof f)) &&forallb(in_list(YY8(bodyof f)))(ep_callees(bodyof f)) &&identifies f(bodyof f).
Section Rounds.
Context {F:Type}.
Theorem selected_budget(start h t en:state 64 F)f k p n ev rec:mapped start ->mapped h ->reached QG.entry_call start YR h ->evaluate(YR,h)=(None,t) ->YH ev ->w2n rec+104<=w2n ev ->Ykx h h ev rec ->is_selected f k=true -> (exists cost,Ygr(n2w k)dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(p,One)) ->reached YR h dispatcher en -> (forall s,reached dispatcher en p s ->Ykx h s ev rec ->reached QG.entry_call start p s ->Qef0.work s p n) ->YaW dispatcher en(f,n).
Proof.
intros M Mh At Done Fr Gap B Ck Route Fn There Price ps q sh D.
cbn[fst]in D;rewrite Fn in D;injection D as<- <- <-.
assert(Bd:p=bodyof f)by(unfold bodyof;rewrite Fn;reflexivity).
subst p;cbn[snd];intros z r u j Z Mz Eval _ W.
pose proof(reached_trans _ _ _ _ _ _ There Z)as Rz.
pose proof(proj1 Mh)as Ch;unfold is_selected in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](identifies f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(identifies_digest _ _ F4)))as ->.
destruct(YlwW f k h y t c args(bodyof f)ls rt Done Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
assert(Empty:ls=FEMPTY).
{ destruct En as(vs&_&L&_);unfold lookup_code in L;rewrite Cy,Fn in L;destruct(_&&_)%bool in L;[exact(eq_sym(f_equal(fun v=>match v with Some(_, (a,_))=>a|None=>FEMPTY end)L))|discriminate L]. }
subst y ls.
set(d:=Ybp(YaZ h)pc)in*.
refine(Price _ Z(YFs h h(set_locals FEMPTY(dec_clock(Ya2(Ybp(YaZ h)pc)(n2w k))))ev rec eq_refl B) (reached_trans _ _ _ _ _ _ At Rz)r u j Eval _ W).
destruct(evaluate(Yz,d))as[o fin]eqn:Call;cbn[fst]in Whole;subst o.
pose proof(YlwX d fin _ f _ Route Fn Mh Fetch Call)as Flow.
rewrite Eval in Flow;destruct r;[exact Flow|exact Logic.I].
Qed.
End Rounds.
Lemma Ylxh:is_selected(strlit "op_codecopy")57=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
End QefZ.
Module Qefa.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QaF QQ QbF QJ Qab Qaj QlZ QoQ QY QN QG Qu0.
Import QdLM Quv QbS FrameIterationWork Qa2.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK Qoj Qf1.
Import Base Classical.
Import Qoj Qf1 QAL QFj QhE.
Import SiteTracker QQ QN Qcs Qab.
Import QdLM QdLN.
Import QaF FrameIterationWork QbS.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
Import QXN QdNA Qca Qbc QfQ.
Open Scope hol_string_scope.
Open Scope N_scope.
Import QgJ Qeez QtY Qef0 QefA QHv Qap QjS QefU.
  Section Rounds.
Context {F:Type}.
Theorem Ylxi(start h t en:state 64 F)f k p n ev rec:mapped start ->mapped h ->reached QG.entry_call start YR h ->evaluate(YR,h)=(None,t) ->YH ev ->w2n rec+104<=w2n ev ->Ykx h h ev rec ->QefU.is_selected f k=true -> (exists cost,Ygr(n2w k)dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(p,One)) ->reached YR h dispatcher en -> (forall s,reached dispatcher en p s ->Ykx h s ev rec ->Yx s=Yx h ->reached QG.entry_call start p s ->Qef0.work s p n) ->YaW dispatcher en(f,n).
Proof.
intros M Mh At Done Fr Gap B Ck Route Fn There Price ps q sh D.
cbn[fst]in D;rewrite Fn in D;injection D as<- <- <-.
assert(Bd:p=bodyof f)by(unfold bodyof;rewrite Fn;reflexivity).
subst p;cbn[snd];intros z r u j Z Mz Eval _ W.
pose proof(reached_trans _ _ _ _ _ _ There Z)as Rz.
pose proof(proj1 Mh)as Ch;unfold QefU.is_selected in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(YlwW f k h y t c args(bodyof f)ls rt Done Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
assert(Empty:ls=FEMPTY).
{ destruct En as(vs&_&L&_);unfold lookup_code in L;rewrite Cy,Fn in L;destruct(_&&_)%bool in L;[exact(eq_sym(f_equal(fun v=>match v with Some(_, (a,_))=>a|None=>FEMPTY end)L))|discriminate L]. }
subst y ls.
set(d:=Ybp(YaZ h)pc)in*.
refine(Price _ Z(YFs h h(set_locals FEMPTY(dec_clock(Ya2(Ybp(YaZ h)pc)(n2w k))))ev rec eq_refl B)eq_refl(reached_trans _ _ _ _ _ _ At Rz)r u j Eval _ W).
destruct(evaluate(Yz,d))as[o fin]eqn:Call;cbn[fst]in Whole;subst o.
pose proof(YlwX d fin _ f _ Route Fn Mh Fetch Call)as Flow.
rewrite Eval in Flow;destruct r;[exact Flow|exact Logic.I].
Qed.
Theorem Ylxj(start h t en:state 64 F)f k p n ev rec:mapped start ->mapped h ->reached QG.entry_call start YR h ->evaluate(YR,h)=(None,t) ->YH ev ->w2n rec+104<=w2n ev ->Ykx h h ev rec ->QefZ.is_selected f k=true -> (exists cost,Ygr(n2w k)dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(p,One)) ->reached YR h dispatcher en -> (forall s,reached dispatcher en p s ->Ykx h s ev rec ->Yx s=Yx h ->reached QG.entry_call start p s ->Qef0.work s p n) ->YaW dispatcher en(f,n).
Proof.
intros M Mh At Done Fr Gap B Ck Route Fn There Price ps q sh D.
cbn[fst]in D;rewrite Fn in D;injection D as<- <- <-.
assert(Bd:p=bodyof f)by(unfold bodyof;rewrite Fn;reflexivity).
subst p;cbn[snd];intros z r u j Z Mz Eval _ W.
pose proof(reached_trans _ _ _ _ _ _ There Z)as Rz.
pose proof(proj1 Mh)as Ch;unfold QefZ.is_selected in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](QefZ.identifies f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(QefZ.identifies_digest _ _ F4)))as ->.
destruct(YlwW f k h y t c args(bodyof f)ls rt Done Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
assert(Empty:ls=FEMPTY).
{ destruct En as(vs&_&L&_);unfold lookup_code in L;rewrite Cy,Fn in L;destruct(_&&_)%bool in L;[exact(eq_sym(f_equal(fun v=>match v with Some(_, (a,_))=>a|None=>FEMPTY end)L))|discriminate L]. }
subst y ls.
set(d:=Ybp(YaZ h)pc)in*.
refine(Price _ Z(YFs h h(set_locals FEMPTY(dec_clock(Ya2(Ybp(YaZ h)pc)(n2w k))))ev rec eq_refl B)eq_refl(reached_trans _ _ _ _ _ _ At Rz)r u j Eval _ W).
destruct(evaluate(Yz,d))as[o fin]eqn:Call;cbn[fst]in Whole;subst o.
pose proof(YlwX d fin _ f _ Route Fn Mh Fetch Call)as Flow.
rewrite Eval in Flow;destruct r;[exact Flow|exact Logic.I].
Qed.
End Rounds.
Lemma Ylxk:QefU.is_selected(strlit "op_keccak")32=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylxl:QefU.is_selected(strlit "op_calldatacopy")55=true.
Proof. vm_compute;reflexivity. Qed.
End Qefa.
Module Qefb.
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
Import FrameIterationWork Qnn.
Import Qu0 QvX QuO.
Open Scope N_scope.
Import QvT QhE.
Import Qee Qge Qa2 QuO Qnn SiteTracker QAM QRW IRBackCapBuilderShift.
Import QdaG QdaI QdNB Qdbp Qdbs Qdbx.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdby.
  Definition Ylxm(s:S):Prop:=forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdU s ev/\spendable s ev<=30000002.
Theorem Ylxn:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YR h ->evaluate(YR,h)=(None,t) ->Ylxm h).
Proof.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds Ykkj)).
intros input ctxt s0 r((D&C0&_) &Meters)E h t At _.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
exact(metered_dispatch x h(Meters head x Hd Pre On Late)(f_equal Yj Eh)).
Qed.
Theorem Ylxo:covered_starts(fun _ _ s0 k=>forall h t,reached QG.entry_call(set_clock k s0)YR h ->evaluate(YR,h)=(None,t) ->Ylxm h).
Proof.
refine(YRr 3 _ _ Ylxn _).
intros input ctxt s0 k _ B s t At Run.
exact(B(raised 3 s)(raised 3 t)(Yvq 3 _ _ _ _ At)(YBl 3 _ _ _ _ Run ltac:(discriminate))).
Qed.
End Qefb.
Module Qefc.
Import QefC QefB QefD.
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
Import Qfl QaP QbM.
Open Scope N_scope.
Import Qcz QJ.
Import QjS QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU.
Import Qcm QwT QefF.
Import Qddb Qddd.
Import QefI QefJ.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Import QefP.
Import Qee Qa2.
Local Opaque Ylx6 span_price both_price.
Definition shallow_on(skip:list N)root(start:state 64 HostMemory.HostMemory)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~deep t ->QefH.memory_head s ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b)skip/\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
    End Qefc.
Module Qefd.
Import QhD QZ Qgp Qcs QzL Qap QaG QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QcE QT Qkz QeG Qa3 QaQ QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW Qgs Qee.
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
Import QAk QBO Qgr QeW QcJ QoX Qsm QzJ QN QEG QE7 QGh QaH Qao Qay.
Import QJ FrameIterationWork Qcm.
Import QGY QaP Qzk Qfl QwT QE2 QEy Qar Qa2 QFR QGU QHQ Qdx Qcz Qcg QHI QIO QrP QsJ.
Import QrP QsJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnv QdUL QdUM QdUN QdUO QdUR QdUW QdUX Qdxe Qdxi.
  Import Qdxl.
Definition money {F} dear deposit last(s:state 64 F)q:=exists n l b,Yfx s n/\frames s l/\(b=last \/b=0/\cold s) /\q=dear*n+deposit*N.of_nat l+b.
Lemma money_data {F} dear deposit last(s t:state 64 F)q:memory t=memory s ->globals t=globals s ->money dear deposit last s q ->money dear deposit last t q.
Proof.
intros Me G(n&l&b&Pn&Fs&B& ->);exists n,l,b.
split;[exact(YMr s t n G Me Pn)|split;[exact(YQE s t l Me G Fs)|split;[|reflexivity]]].
destruct B as[B|(B&C)];[left;exact B|right;split;[exact B|]].
intros ev rec A R;unfold YF in A;rewrite G in A,R;pose proof(C ev rec A R)as V;unfold YgL,Qa2.Ybw,Yl in*;rewrite Me;exact V.
Qed.
  Import QcE Qbp.
Definition deep {F} (t:state 64 F):Prop:=exists ev h,FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\memory t(ev+n2w 16)%w=panSem.Word h/\1024<w2n h.
Lemma next_stack {F}(start y:state 64 F):Yb4 start y ->~deep y.
Proof.
intros(ev&rec&tail&root&stack& (((Ev&_&_&base&sp&cap&fp&top&_&Sp&_&Bound&Cap&_) &_) &_)) (e&h&Eq&Word&High).
unfold YF in Ev;rewrite Ev in Eq;injection Eq as<-.
unfold Yl in Sp;rewrite Sp in Word;injection Word as<-;lia.
Qed.
Import QHv Qap Qbu.
Definition memory_head(h:S):Prop:=exists ev rec,YH ev/\w2n rec+104<=w2n ev/\Ykx h h ev rec.
Lemma memory_head_more(start s:S):Yb4 start(more 3 s) ->YZ(more 3 s) ->memory_head(dec_clock s).
Proof.
intros(ev&rec&tail&root&stack&Exec&Nest&_&_&_&Buf&_)Arena.
destruct(YaK _ _ _ Nest)as((Frame&Gap&_) &_).
exists ev,rec;split;[exact Frame|split;[exact Gap|]].
split;[split;[exact Exec|intros a _;reflexivity]|split;[exact Buf|exact Arena]].
Qed.
Definition hash_split root(start:S)rate cheap:=(forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~deep t ->memory_head s ->room t<=room s/\ (k+rate*room t<=cheap*3+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32;92] /\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k)) /\ forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~deep t ->memory_head s ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32;92;94;55;57;62;74] /\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
  Definition whole_bytes:=[84;85;240;245].
Definition focal_bytes:list N:=[241;242;244;250;255;49;63;59;60;71;93;92].
Definition Ylxp(v:N) (s:S) := ((v=241 \/v=242) \/ (v=244 \/v=250)) /\ Qdkq.checked YR(more 3 s).
Definition whole_split root(start:S)rate high:=forall s t k b j,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~YbS s t k ->List.In(w2n b)whole_bytes ->YvB s t b j ->k+rate*room t<=high+rate*room s.
Definition self_shallow root(start:S)rate fee:Prop:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~deep t ->room t<=room s/\ (k+rate*room t<=fee+rate*room s \/(exists b j,w2n b<>71/\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
Definition dual_split root(start:S)rate five:=Qefc.shallow_on QefP.hash_skip root start rate(6*five).
End Qefd.
Module Qefe.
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
Import QG Qgr Qay Qao QN QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Open Scope N_scope.
Import Qcz Qwb QJ.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qkw Qoq Qds Qfo Qcg.
Import words.
Import QEz QF2 Qcl Qcn Qsa QdNq QsT QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QUc.
Import QpU QU3.
Import Qeeg QedK QmX Qcm QwT Qeei QefF QefG.
Import Qddb Qddc Qddd Qdde.
Import Qah QefI QefJ.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Lemma push_fast_checked:List.forallb(YkXy(YaI push_map))Ylx6=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ylx6 push_price.
Lemma push_fast_ok {F} root(start:state 64 F):List.Forall(YaW root start)Ylx4 ->List.Forall(YaW root start)Ylx6.
Proof.
intros M;refine(checked_env _ _ _ _ _ push_fast_checked).
exact(YkUo root start YoX Yea YHQ Ykdq sharp_rows 200 Ylx5(YBM Ylx4) (YSl F) (YMa root start _ M)).
Qed.
Definition shallow_on(skip:list N)root(start:state 64 HostMemory.HostMemory)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~deep t ->QefH.memory_head s ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b)skip/\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
Theorem shallow_given skip ranges price(skips:List.forallb(listed skip)YlLD=true) (checked:YdF(YhY log_rates lean_rate cheap_rows skip ranges)price=true):YkR Yfd ->covered_starts(fun _ _ s0 k=>shallow_on skip QG.entry_call(set_clock k s0)lean_rate price).
Proof.
intro G;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ G(Yab _ _ YwR QdzT.done_pairs_hold))));intros input ctxt s0 k(D&H&Site&Ready)s t j At M Heap E W Nd(ev&rec&Fr&Gap&B).
assert(Mu:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
assert(Gm:List.Forall(YaW YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Mem:List.Forall(YaW YR s)mem_rows).
{ constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QedJ.quick_blob_price _)));vm_compute;reflexivity|].
constructor;[refine(YdK _ _ "u256_divmod" _ _ _(Ydr _ _ _ _(QKB.Yl3p _)));vm_compute;reflexivity|].
constructor;[refine(YdK _ _ "u256_div" _ _ _(Ydr _ _ _ _(QKB.Yl3r _)));vm_compute;reflexivity|].
constructor;[refine(YdK _ _ "u256_mod" _ _ _(Ydr _ _ _ _(Qt1.Yl3v _)));vm_compute;reflexivity|].
constructor;[refine(YdK _ _ "u256_mulmod" _ _ _(Ydr _ _ _ _(Qt1.Yl3y _)));vm_compute;reflexivity|].
constructor;[refine(YdK _ _ "u256_addmod" _ _ _(Ydr _ _ _ _(Qt1.Yl3z _)));vm_compute;reflexivity|].
constructor;[intros ps p sh Dlook;exact(Ydr _ _ _ _(QdVN.YZS _ ps p sh Dlook))|].
constructor;[intros ps p sh Dlook;exact(Ydr _ _ _ _(QdVN.zero_bound _ ps p sh Dlook))|constructor]. }
assert(Acc:List.Forall(Yb2 lean_rate YR s)account_rates).
{ unfold account_rates;apply Yla;[exact(Yhp _ _ _ Gm)|apply YiE|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)). }
refine(proj2(YlLQ YR s log_rates lean_rate cheap_rows skip ranges price(fun b I=>proj1(List.forallb_forall _ _)skips b I) (YdT _ _ checked)s t j(reached_root _ _)M Heap E W Nd _)).
intros e Re Push.
assert(Me:List.Forall(YaW dispatcher e)mem_rows)by exact(List.Forall_impl _(fun a=>YlLM YR s dispatcher e a Re)Mem).
assert(Ge:List.Forall(YaW dispatcher e)extras)by exact(List.Forall_impl _(fun a=>YlLM YR s dispatcher e a Re)Gm).
assert(Pr:List.Forall(YaW dispatcher e)Ylx4)by exact(proj2(List.Forall_app _ _ _)(conj Me(List.Forall_cons _ Push(List.Forall_nil _)))).
pose proof(push_fast_ok _ _ Pr)as FastOk.
pose proof(Ylwy _ _ _ _ ev rec Mu M At E Fr Gap B Re Push Ylwz Ylx0 Ylx1 Ylx2 Ylx3)as Costs.
split;[unfold cheap_rows;apply List.Forall_app;split;[exact FastOk|apply List.Forall_app;auto]|].
unfold log_rates;apply Ylx9;[exact(YlLL _ _ _(proj2(List.Forall_app _ _ _)(conj Pr FastOk)))|].
unfold Ylx8;apply Yla;[exact(YlLL _ _ _(proj2(List.Forall_app _ _ _)(conj Pr FastOk)))|apply YiE|].
exact(List.Forall_impl _(fun a=>rate_below lean_rate YR s dispatcher e a Re)Acc).
Qed.
Lemma Ylxq:List.forallb(listed YlxA)YlLD=true. Proof. vm_compute;reflexivity. Qed.
Theorem Ylxr:YkR Yfd ->covered_starts(fun _ _ s0 k=>shallow_on YlxA QG.entry_call(set_clock k s0)lean_rate push_price).
Proof. exact(shallow_given YlxA QefG.small_ranges push_price Ylxq price_checked). Qed.
End Qefe.
Module Qeff.
Import QefC QefB QefD.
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
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU QU3.
Import QefF QefG.
Import Qddd.
Import QefI QefJ.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
  Definition copy_skip:=[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32;92].
Definition hash_skip:=[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;92].
Definition wide_rows:list(mlstring*N):=[(strlit "op_calldatacopy",457000000);(strlit "op_codecopy",457000000);(strlit "op_mcopy",505000000);(strlit "op_returndatacopy",354500000);(strlit "op_keccak",1541680000)].
Definition span_rows:=List.app Ylx6(List.app wide_rows(List.app Ylwx extras)).
Definition hash_ranges:list rng:=(32,32)::Qeek.small_ranges.
Definition span_price:=Eval vm_compute in match YhY log_rates lean_rate span_rows copy_skip Qeek.small_ranges with Some n=>n|None=>0 end.
Definition both_price:=Eval vm_compute in match YhY log_rates lean_rate span_rows hash_skip hash_ranges with Some n=>n|None=>0 end.
Lemma Ylxs:YdF(YhY log_rates lean_rate span_rows copy_skip Qeek.small_ranges)span_price=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ylxt:YdF(YhY log_rates lean_rate span_rows hash_skip hash_ranges)both_price=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
End Qeff.
Module Qefg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qaq.
Import RunInvCont Qi9.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 CoreSites3 Qbe QwH Qar SiteTracker Qtc Qss Qwx Qam Qkr Qir Qjy QvR QkO QfR Qwf Qc9 Qbr QpM Qa7 Qe0 QaeQ QaeR Qpy QrZ QbEl.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ.
Import Qvw PlacedSites RunInvCont QrZ SiteEm Qi9.
Import QbD7 QbD Qbv Qe0 QwH Qwf Qtc Qss Qwx Qam Qkr Qir Qjy QvR QkO QfR Qc9 Qbr QpM Qa7 SiteTracker Qaq.
Import lemmas.
Import list.
Import alist.
Import Qar QsI.
Import QefQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem Ylxu {F}(e u:state 64 F)q args(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->YZ e ->YlxL e ev ->Yad e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->lreach(Yh guestFn_op_mcopy)e q u ->YJ q(strlit "memcpy")args ->forall d0 s0 n0,extra.OPT_MMAP(eval u)args=Some[ValWord d0;ValWord s0;ValWord n0] ->w2n n0<=Y3k.
Proof.
intros M Fr Ev Ar Room Buf0 M32 M64 Gb Al R Here.
destruct(Yl e ev 16)as[sp0]eqn:S16;destruct(Yl e ev 24)as[mem]eqn:M24;destruct(Yl e ev 40)as[cap]eqn:M40.
destruct(Yuu ev Fr)as(Hi&Lo0);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(Cu:w2n cur<=2965299200).
{ destruct Buf0 as(f0&F0&L0&C0&T0);destruct Ar as(h1&f1&s1' & (_&F1&_) & (_&_&_&O1&O2&_));rewrite F0 in F1;injection F1 as<-.
assert(El:load_table(memory e)ev 32=cur)by(unfold load_table;unfold Yl in M32;rewrite M32;reflexivity).
rewrite El in C0;change(w2n s1'<=2965299200)in O2;clear -C0 T0 O1 O2;lia. }
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YhN)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold Yh in R;cbn[guestFn_op_mcopy body]in R.
  destruct(YmD _ _ _ _ _ _ _ _ R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "dst")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
destruct(YGR v1 Sh1)as(a&b&c&d& ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
destruct(YmD _ _ _ _ _ _ _ _ R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "src")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2&S2&G2).
destruct(YGR v2 Sh2)as(a' &b' &c' &d' & ->).
set(s2:=set_var _ _ _)in R2,W2,S2.
destruct(YmD _ _ _ _ _ _ _ _ R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "len")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3&S3&G3).
destruct(YGR v3 Sh3)as(h&i&j&k& ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Ld3:FLOOKUP(locals s3)(strlit "dst")=Some(quad a b c d))by(unfold s3,s2;rewrite !YkJ by discriminate;unfold s1;exact(Yrf _ _ _ _)).
assert(Ls3:FLOOKUP(locals s3)(strlit "src")=Some(quad a' b' c' d'))by(unfold s3;rewrite YkJ by discriminate;unfold s2;exact(Yrf _ _ _ _)).
assert(Ll3:FLOOKUP(locals s3)(strlit "len")=Some(quad h i j k))by(unfold s3;exact(Yrf _ _ _ _)).
  destruct(YmD _ _ _ _ _ _ _ _ R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4&Mz4).
destruct(Yo1 s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Ll3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(YjS h i j k))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
destruct(YmD _ _ _ _ _ _ _ _ R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5&Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Ld5:FLOOKUP(locals s5)(strlit "dst")=Some(quad a b c d))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Ld3).
assert(Ls5:FLOOKUP(locals s5)(strlit "src")=Some(quad a' b' c' d'))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Ls3).
assert(Ll5:FLOOKUP(locals s5)(strlit "len")=Some(quad h i j k))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Ll3).
  destruct(YmD _ _ _ _ _ _ _ _ R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&R6)];[notsite Here|].
assert(Dc2:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
destruct(Yo1 s5 _ _ b6 ls6 rt6 _ _ _[quad a' b' c' d';quad h i j k;quad a b c d;quad h i j k](proj1 W5)Dc2 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Ls5,Ll5,Ld5;reflexivity))as(-> & ->).
lazymatch type of E6 with evaluate(_,?en)=_=>set(en6:=en)in E6 end.
destruct W5 as(C5&M5&G5&C24_5&C32_5&C40_5).
assert(Ev6:FLOOKUP(globals en6)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals s5)(strlit "ev")=Some(ValWord ev));rewrite G5;exact Ev).
destruct(YdGu en6 z6 v6 C5 E6)as(fee&dl& -> &Bdl&Aldl).
destruct(YTU en6 z6 ev cur _ C5 Ev6 C32_5 E6)as(Mz6&Gz6).
assert(Cov:fee<>Ykj ->YhX h i j k=n2w 0 \/w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n cur+w2n dl).
{ intro Fn;refine(proj2(YfUF en6 z6 ev cur a' b' c' d' h i j k a b c d h i j k fee dl(M5:mapped en6)Fr Ev6 C32_5 Al ltac:(lia)_ _ _ _ E6 Fn));unfold en6;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(W6:Wst ev mem cur cap(globals e)(set_var(strlit "x")(panSem.RStruct[ValWord fee;ValWord dl])(set_locals(locals s5)z6)))by exact(W_mg ev mem cur cap _ s5 _ _ _ _ z6 _(conj C5(conj M5(conj G5(conj C24_5(conj C32_5 C40_5)))))E6 Mz6 Gz6).
set(s6:=set_var _ _ _)in R6,W6.
assert(Gas6:Yl s6 ev 64=panSem.Word gas).
{ unfold Yl,s6;cbn[memory set_var set_locals];rewrite Mz6;change(memory s5(ev+n2w 64)%w=Word gas);unfold s5;cbn[memory set_var set_locals];rewrite Mz5;unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite YkJ by discriminate;unfold s5;exact(Yrf _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(Yrf _ _ _ _)).
  destruct(YmD _ _ _ _ _ _ _ _ R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7&A7&_&_).
cbn[extra.OPT_MMAP eval]in A7;rewrite Lw6,Lx6 in A7;cbn in A7.
destruct(Yo1 s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7)as(-> & ->).
injection A7 as<-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yl s7 ev 64=panSem.Word gas)by(unfold Yl,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
  destruct(lreach_seq _ _ _ _ _ R7)as[(-> &_)|[Rl|(w8&E8&R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8&ls8&rt8&v8&z8&En8&Eb8& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(Yo1 s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite Yrf;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7&M7&G7&C24_7&C32_7&C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ybc(strlit "ev")64)=Some(ValWord gas)).
{ apply(Yfl gen ev 64 gas EvG);[exact(Ycr gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(YWQ gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after&_&Debit).
assert(Fin:fee<>Ykj).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord Ykj))as[Eq|NE].
- injection Eq as ->;change(w2n Ykj)with 18446744073709551615 in Debit;lia.
- destruct(YdGo aen z7 xa Ykj(ValWord tot)Ha Hb E7 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n Ykj)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YKq gen z8 ev v8 EvG Eb8)as(Gz8&Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YI _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yl,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;clear;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite YkJ by discriminate;exact Lx6).
  destruct(lreach_seq _ _ _ _ _ R8)as[(-> &_)|[Rl|(w12&E12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(Yo1 s8 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W8)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx8;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(Ydm,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W8 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:Yl z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite<-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12 M10 Fr);[unfold YF;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Bn:w2n(YhX h i j k)<=Y3k).
{ destruct(Cov Fin)as[Z|Le];[rewrite Z;unfold Y3k;change(w2n(n2w 0:word 64))with 0;lia|].
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
pose proof(YlxM e een z12 ev mem cur cap(cur+dl)%w dl v12 M10 Fr Ev Ar Room Buf0 Ge M24 M32 M40 C24_10 C32_10 C40_10 Amount ltac:(lia)Eb12 T32);lia. }
set(s12:=set_locals(locals s8)z12)in R12.
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(YhX h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6,s5;rewrite !YkJ by discriminate;unfold s4;exact(Yrf _ _ _ _). }
assert(Ld12:FLOOKUP(locals s12)(strlit "dst")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6;rewrite YkJ by discriminate;exact Ld5. }
assert(Ls12:FLOOKUP(locals s12)(strlit "src")=Some(quad a' b' c' d')).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6;rewrite YkJ by discriminate;exact Ls5. }
  destruct(lreach_seq _ _ _ _ _ R12)as[(-> &_)|[Rl|(w13&E13&R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> &_)|[Rl|(w14&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YJf in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdNE _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YJf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
  destruct(YmD _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&R14)];[notsite Here|].
destruct(Yo1 s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Ld12;reflexivity))as(-> & ->).
assert(FLd:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(YjS a b c d))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z14 a b c d v14 FLd E14)as ->.
destruct(YAW s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14&Gz14).
set(s14:=set_var _ _ _)in R14.
  destruct(YmD _ _ _ _ _ _ _ _ R14)as[(-> &_)|(b15&ls15&rt15&v15&z15&En15&E15&Sh15&R15)];[notsite Here|].
assert(C14:code s14=Yi)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C12).
destruct(YAW s14 z15(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En15 E15)as(Mz15&Gz15).
set(s15:=set_var _ _ _)in R15.
  destruct(YmD _ _ _ _ _ _ _ _ R15)as[(-> &_)|(b16&ls16&rt16&v16&z16&En16&E16&Sh16&R16)];[notsite Here|].
assert(C15:code s15=Yi)by(unfold s15;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E15);exact C14).
destruct(YAW s15 z16(strlit "heap_mark")_ _ _ _ _ ltac:(vm_compute;reflexivity)C15 En16 E16)as(Mz16&Gz16).
set(s16:=set_var _ _ _)in R16.
assert(C16:code s16=Yi)by(unfold s16;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E16);exact C15).
assert(Ln16:FLOOKUP(locals s16)(strlit "n")=Some(ValWord(YhX h i j k)))by(unfold s16,s15,s14;rewrite !YkJ by discriminate;exact Ln12).
  destruct(YmD _ _ _ _ _ _ _ _ R16)as[(-> &_)|(b17&ls17&rt17&v17&z17&En17&E17&Sh17&R17)];[notsite Here|].
set(s17:=set_var _ _ _)in R17.
assert(Ln17:FLOOKUP(locals s17)(strlit "n")=Some(ValWord(YhX h i j k)))by(unfold s17;rewrite YkJ by discriminate;exact Ln16).
  destruct(lreach_seq _ _ _ _ _ R17)as[(-> &_)|[RM1|(w18&E18&R18)]];[notsite Here| |].
{ apply YGb in RM1;destruct RM1 as(-> & ->).
cbn[YJ]in Here;destruct Here as[_ Ea];subst args.
intros dd ss nn A;destruct(mmap3 _ _ _ _ _ _ _ A)as(_&_&A3);cbn[eval]in A3;rewrite Ln17 in A3;injection A3 as<-;exact Bn. }
destruct(call_none _ _ _ _ E18)as(b18&ls18&rt18&v18&z18&En18&Eb18& ->).
destruct(lreach_seq _ _ _ _ _ R18)as[(-> &_)|[RM2|(w19&_&R19)]];[notsite Here| |].
2:{ apply lreach_plain in R19;subst q;notsite Here. }
apply YGb in RM2;destruct RM2 as(-> & ->).
cbn[YJ]in Here;destruct Here as[_ Ea];subst args.
intros dd ss nn A;destruct(mmap3 _ _ _ _ _ _ _ A)as(_&_&A3);cbn[eval locals set_locals]in A3;rewrite Ln17 in A3;injection A3 as<-;exact Bn.
Qed.
End Qefg.
Module Qefh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QrZ Qco.
Import BBCopy QbDl.
Import QgZ Qzk Qee Qa3 Qbp QaP QaH QT Ql5 Qap QQ Qbe Qaq QJ Qaj Qbv QN QG QHv Qak Qqb Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qao Qjy Qef8 Qef0 QbM Qef9.
Import Qac Qao Qjy Qef8 Qef0 QbM Qe0 QefQ QefS.
Import SiteTracker Qaq Qa2 Qee.
Import lemmas.
Import list.
Import alist.
Local Opaque Y3k.
Import QefQ QefW.
Import QefD QrZ.
Lemma Ylxv {F} root(e0:state 64 F) (start e s:state 64 F)key sh args q ev rec b:mapped start ->Ykx e s ev rec ->reached QG.entry_call start(DecCall key sh(strlit "extend_memory_cost2")args q)s ->lreach root e0(DecCall key sh(strlit "extend_memory_cost2")args q)s -> (forall u,reached QG.entry_call start q u ->Ykx e u ev rec ->lreach root e0 q u ->work u q b) ->work s(DecCall key sh(strlit "extend_memory_cost2")args q) (YA(DecCall key sh(strlit "extend_memory_cost2")args q)+(994+b)).
Proof.
intros M B Hit Lr Rest.
pose proof(path_mapped _ _ _ _ M Hit)as Ms.
refine(Ylwk _ _ _ _ _ _ 994 b(fun p ls rt=>Ylwl s(strlit "extend_memory_cost2")args p ls rt 994 Ms ltac:(vm_compute;reflexivity))_).
intros p ls rt v z Entry Run Sh Rt.
apply Rest;[eapply reached_child;[exact Hit|econstructor;eassumption]| |exact(lrs _ _ _ _ _ _ Lr ltac:(econstructor;eassumption))].
pose proof Entry as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Found)as Bq;subst p.
pose proof(proj1(proj1(proj1(proj1 B))))as Vx.
destruct(YTU(set_locals ls(dec_clock s))z ev(load_table(memory s)ev 32)v(proj1 Ms)Vx(Ybx _ _ _)Run)as(Mf&Gf).
apply(YFs e s _ ev rec);[unfold Yx;cbn[memory globals set_var set_locals];rewrite Mf,Gf;reflexivity|exact B].
Qed.
  Theorem Ylxw {F} (start e s:state 64 F)ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->Ykx e s ev rec ->YlxU s ev ->reached QG.entry_call start(Yh guestFn_op_mcopy)s ->work s(Yh guestFn_op_mcopy)505000000.
Proof.
intros M Fr Gap B(V&Ar&Room&Buf&cur&gas&C32&C64&Few&Al)Hit.
pose proof(lr0(Yh guestFn_op_mcopy)s)as Lr.
assert(Known:forall u q args d a sz,lreach(Yh guestFn_op_mcopy)s q u ->YJ q(strlit "memcpy")args ->extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord a;ValWord sz] ->w2n sz<=12509184)by(intros u q args d a sz L H A;exact(Qefg.Ylxu s u q args ev cur gas(path_mapped _ _ _ _ M Hit)Fr V Ar Room Buf C32 C64 Few Al L H d a sz A)).
unfold Yh in Hit,Lr|-*;cbn[guestFn_op_mcopy body]in Hit,Lr,Known|-*.
match type of Known with forall u q args d a sz,lreach ?r _ _ _ ->_=>set(root:=r)in Known end.
set(e0:=s)in Known.
match type of Lr with lreach ?r _ _ _=>change(lreach root e0 r s)in Lr end;clearbody root e0.
assert(Copy:forall z a b p ls rt,mapped z ->lreach root e0(panLang.Call(Some(None,None))(strlit "memcpy")[a;b;Var Local(strlit "n")])z ->YJ(panLang.Call(Some(None,None))(strlit "memcpy")[a;b;Var Local(strlit "n")])(strlit "memcpy")[a;b;Var Local(strlit "n")] ->QJ.entry_call z(strlit "memcpy")[a;b;Var Local(strlit "n")]p ls rt ->work(set_locals ls(dec_clock z))p(38+96*(12509184/8+7))).
{ intros z a b p ls rt Mz L Here En.
destruct(YlxV z _ _ p ls rt _ _ _(proj1 Mz)QdYe.copy_known En)as(vs&Vs&Sh&_&_).
destruct vs as[|v0[|v1[|v2[|? ?]]]];try discriminate Sh.
destruct v0 as[[d]| |];try discriminate Sh;destruct v1 as[[c]| |];try discriminate Sh;destruct v2 as[[sz]| |];try discriminate Sh.
pose proof(Known z _ _ d c sz L Here Vs)as Le.
apply ordinary;refine(QefR.copy_at z _ _ _ sz 12509184 p ls rt Mz _ Le ltac:(discriminate)En).
destruct(mmap3 _ _ _ _ _ _ _ Vs)as(_&_&E3);exact E3. }
eapply weaken;[eapply(Y4G root e0)with(b:=504980000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x0 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=504960000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x1 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=504940000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|left;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x2 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=504920000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x3 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=504900000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x4 Hit B Lr.
eapply weaken;[eapply(Ylxv root e0)with(b:=504880000);[exact M|exact B|exact Hit|exact Lr|]|vm_compute;discriminate].
clear B Hit Lr;intros x5 Hit B Lr.
eapply weaken;[eapply(Y4G root e0)with(b:=504860000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|vm_compute;reflexivity|right;vm_compute;reflexivity|]|vm_compute;discriminate].
clear B Hit Lr;intros x6 Hit B Lr.
eapply weaken;[eapply(YlxX root e0)with(n:=504800000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|]|vm_compute;discriminate].
clear B Hit Lr;intros x7 Hit B Lr.
eapply weaken;[eapply(YlxY root e0)with(n:=301000000);[exact M|exact Fr|exact Gap|exact B|exact Hit|exact Lr|]|vm_compute;discriminate].
clear B Hit Lr;intros u Mu Lr.
eapply weaken;[eapply(Ylxa root e0)with(n:=300900000)(m:=1000);[exact Mu|exact Lr| |vm_compute;reflexivity]|vm_compute;discriminate].
clear Lr;intros Lr.
eapply weaken;[eapply(YlxZ root e0)with(b:=300850000);[exact Mu|exact Lr|vm_compute;reflexivity|]|vm_compute;discriminate].
clear Lr;intros y1 My1 Lr.
eapply weaken;[eapply(YlxZ root e0)with(b:=300800000);[exact My1|exact Lr|vm_compute;reflexivity|]|vm_compute;discriminate].
clear Lr;intros y2 My2 Lr.
eapply weaken;[eapply(YlxZ root e0)with(b:=300750000);[exact My2|exact Lr|vm_compute;reflexivity|]|vm_compute;discriminate].
clear Lr;intros y3 My3 Lr.
eapply weaken;[eapply(YlxZ root e0)with(b:=300700000);[exact My3|exact Lr|vm_compute;reflexivity|]|vm_compute;discriminate].
clear Lr;intros z Mz Lr.
eapply weaken;[eapply Qef0.flat_seq with(a:=150120000)(b:=150500000)|vm_compute;discriminate].
{ eapply weaken;[eapply Qef0.flat_call with(a:=38+96*(12509184/8+7))|vm_compute;discriminate].
intros p ls rt En;exact(Copy z _ _ p ls rt Mz(lrs _ _ _ _ _ _ Lr(l_seql _ _ _)) (conj eq_refl eq_refl)En). }
intros q Run;pose proof(lrs _ _ _ _ _ _ Lr(l_seqr _ _ _ _ Run))as Lq;pose proof(YI _ _ _ _ Run Mz)as Mq.
clear Run Lr;rename Lq into Lr.
eapply weaken;[eapply Qef0.flat_seq with(a:=150120000)(b:=10000)|vm_compute;discriminate].
{ eapply weaken;[eapply Qef0.flat_call with(a:=38+96*(12509184/8+7))|vm_compute;discriminate].
intros p ls rt En;exact(Copy q _ _ p ls rt Mq(lrs _ _ _ _ _ _ Lr(l_seql _ _ _)) (conj eq_refl eq_refl)En). }
intros w Run;apply YlxW;[exact(YI _ _ _ _ Run Mq)|vm_compute;reflexivity].
Qed.
End Qefh.
Module Qefi.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QaF QQ QbF QJ Qab Qaj QlZ QoQ QY QN QG Qu0.
Import QdLM Quv QbS FrameIterationWork Qa2.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK Qoj Qf1.
Import Base Classical.
Import Qoj Qf1 QAL QFj QhE.
Import SiteTracker QQ QN Qcs Qab.
Import QdLM QdLN.
Import QaF FrameIterationWork QbS.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
Import QXN QdNA Qca Qbc QfQ.
Open Scope hol_string_scope.
Open Scope N_scope.
Import QgJ Qeez QtY Qef0 QefA QHv Qap QjS QefU.
  Section Rounds.
Context {F:Type}.
Theorem Ylxx(start h t en:state 64 F)f k p n ev rec:mapped start ->mapped h ->reached QG.entry_call start YR h ->evaluate(YR,h)=(None,t) ->YH ev ->w2n rec+104<=w2n ev ->Ykx h h ev rec ->QefB.is_selected f k=true -> (exists cost,Ygr(n2w k)dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(p,One)) ->reached YR h dispatcher en -> (forall s,reached dispatcher en p s ->Ykx h s ev rec ->Yx s=Yx h ->reached QG.entry_call start p s ->Qef0.work s p n) ->YaW dispatcher en(f,n).
Proof.
intros M Mh At Done Fr Gap B Ck Route Fn There Price ps q sh D.
cbn[fst]in D;rewrite Fn in D;injection D as<- <- <-.
assert(Bd:p=bodyof f)by(unfold bodyof;rewrite Fn;reflexivity).
subst p;cbn[snd];intros z r u j Z Mz Eval _ W.
pose proof(reached_trans _ _ _ _ _ _ There Z)as Rz.
pose proof(proj1 Mh)as Ch;unfold QefB.is_selected in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](QefB.identifies f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(QefB.identifies_digest _ _ F4)))as ->.
destruct(YlwW f k h y t c args(bodyof f)ls rt Done Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
assert(Empty:ls=FEMPTY).
{ destruct En as(vs&_&L&_);unfold lookup_code in L;rewrite Cy,Fn in L;destruct(_&&_)%bool in L;[exact(eq_sym(f_equal(fun v=>match v with Some(_, (a,_))=>a|None=>FEMPTY end)L))|discriminate L]. }
subst y ls.
set(d:=Ybp(YaZ h)pc)in*.
refine(Price _ Z(YFs h h(set_locals FEMPTY(dec_clock(Ya2(Ybp(YaZ h)pc)(n2w k))))ev rec eq_refl B)eq_refl(reached_trans _ _ _ _ _ _ At Rz)r u j Eval _ W).
destruct(evaluate(Yz,d))as[o fin]eqn:Call;cbn[fst]in Whole;subst o.
pose proof(YlwX d fin _ f _ Route Fn Mh Fetch Call)as Flow.
rewrite Eval in Flow;destruct r;[exact Flow|exact Logic.I].
Qed.
End Rounds.
End Qefi.
Module Qefj.
Import QefC QefB QefD.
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
Import QG Qgr Qay Qao QN QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Open Scope N_scope.
Import Qcz Qwb QJ.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qkw Qoq Qds Qfo Qcg.
Import words.
Import QEz QF2 Qcl Qcn Qsa QdNq QsT QFL.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QUc.
Import QpU QU3.
Import Qeeg QedK QmX Qcm QwT Qeei QefF QefG.
Import Qddb Qddc Qddd Qdde.
Import Qah QefI QefJ.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Import Qeff.
Import Qaj QHv Qee Qge Qa2 QZ.
Lemma push_fast_checked:List.forallb(YkXy(YaI push_map))Ylx6=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ylx6 span_price both_price.
Lemma push_fast_ok {F} root(start:state 64 F):List.Forall(YaW root start)Ylx4 ->List.Forall(YaW root start)Ylx6.
Proof.
intros M;refine(checked_env _ _ _ _ _ push_fast_checked).
exact(YkUo root start YoX Yea YHQ Ykdq sharp_rows 200 Ylx5(YBM Ylx4) (YSl F) (YMa root start _ M)).
Qed.
Definition shallow_on(skip:list N)root(start:state 64 HostMemory.HostMemory)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~deep t ->QefH.memory_head s ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b)skip/\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
Theorem shallow_given skip ranges price(skips:List.forallb(listed skip)YlLD=true) (checked:YdF(YhY log_rates lean_rate span_rows skip ranges)price=true):YkR Yfd ->covered_starts(fun _ _ s0 k=>shallow_on skip QG.entry_call(set_clock k s0)lean_rate price).
Proof.
intro G;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ G(Yab _ _ YwR(Yab _ _ QdzT.done_pairs_hold Qefb.Ylxo)))));intros input ctxt s0 k(D&H&Site&Ready&Meter)s t j At M Heap E W Nd(ev&rec&Fr&Gap&B).
assert(Mu:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
assert(Gm:List.Forall(YaW YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Mem:List.Forall(YaW YR s)mem_rows).
{ constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QedJ.quick_blob_price _)));vm_compute;reflexivity|].
constructor;[refine(YdK _ _ "u256_divmod" _ _ _(Ydr _ _ _ _(QKB.Yl3p _)));vm_compute;reflexivity|].
constructor;[refine(YdK _ _ "u256_div" _ _ _(Ydr _ _ _ _(QKB.Yl3r _)));vm_compute;reflexivity|].
constructor;[refine(YdK _ _ "u256_mod" _ _ _(Ydr _ _ _ _(Qt1.Yl3v _)));vm_compute;reflexivity|].
constructor;[refine(YdK _ _ "u256_mulmod" _ _ _(Ydr _ _ _ _(Qt1.Yl3y _)));vm_compute;reflexivity|].
constructor;[refine(YdK _ _ "u256_addmod" _ _ _(Ydr _ _ _ _(Qt1.Yl3z _)));vm_compute;reflexivity|].
constructor;[intros ps p sh Dlook;exact(Ydr _ _ _ _(QdVN.YZS _ ps p sh Dlook))|].
constructor;[intros ps p sh Dlook;exact(Ydr _ _ _ _(QdVN.zero_bound _ ps p sh Dlook))|constructor]. }
assert(Acc:List.Forall(Yb2 lean_rate YR s)account_rates).
{ unfold account_rates;apply Yla;[exact(Yhp _ _ _ Gm)|apply YiE|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)). }
refine(proj2(YlLQ YR s log_rates lean_rate span_rows skip ranges price(fun b I=>proj1(List.forallb_forall _ _)skips b I) (YdT _ _ checked)s t j(reached_root _ _)M Heap E W Nd _)).
intros e Re Push.
assert(Me:List.Forall(YaW dispatcher e)mem_rows)by exact(List.Forall_impl _(fun a=>YlLM YR s dispatcher e a Re)Mem).
assert(Ge:List.Forall(YaW dispatcher e)extras)by exact(List.Forall_impl _(fun a=>YlLM YR s dispatcher e a Re)Gm).
assert(Pr:List.Forall(YaW dispatcher e)Ylx4)by exact(proj2(List.Forall_app _ _ _)(conj Me(List.Forall_cons _ Push(List.Forall_nil _)))).
pose proof(push_fast_ok _ _ Pr)as FastOk.
pose proof(Ylwy _ _ _ _ ev rec Mu M At E Fr Gap B Re Push Ylwz Ylx0 Ylx1 Ylx2 Ylx3)as Costs.
assert(Begin:forall z,Ykx s z ev rec ->Yx z=Yx s ->QefW.YlxU z ev).
{ intros z Bz Eq;destruct(Meter s t At E ev(proj1(proj1(proj1(proj1 B)))))as(Al&Few).
assert(Em:memory z=memory s)by exact(f_equal fst Eq).
refine(QefW.entry_ready s z ev rec Bz(Yty s z ev Al _)_);[rewrite Em;reflexivity|].
unfold spendable,Ybw,Yl in*;rewrite Em;exact Few. }
assert(Move:YaW dispatcher e(strlit "op_mcopy",505000000)).
{ refine(Qefi.Ylxx _ _ _ _ _ _(Yh guestFn_op_mcopy)_ ev rec Mu M At E Fr Gap B Ylwv _ _ Re _).
- vm_compute;eexists;reflexivity.
- vm_compute;reflexivity.
- intros z Z Bz Eq Hit;exact(Qefh.Ylxw _ _ z ev rec Mu Fr Gap Bz(Begin z Bz Eq)Hit). }
assert(S55:YaW dispatcher e(strlit "op_calldatacopy",457000000)).
{ refine(Qefa.Ylxi _ _ _ _ _ _(Yh guestFn_op_calldatacopy)_ ev rec Mu M At E Fr Gap B Qefa.Ylxl _ _ Re _).
- vm_compute;eexists;reflexivity.
- vm_compute;reflexivity.
- intros z Z Bz Eq Hit;exact(QefX.calldata_work _ _ z ev rec Mu Fr Gap Bz(Begin z Bz Eq)Hit). }
assert(S57:YaW dispatcher e(strlit "op_codecopy",457000000)).
{ refine(Qefa.Ylxj _ _ _ _ _ _(Yh guestFn_op_codecopy)_ ev rec Mu M At E Fr Gap B QefZ.Ylxh _ _ Re _).
- vm_compute;eexists;reflexivity.
- vm_compute;reflexivity.
- intros z Z Bz Eq Hit;exact(QefX.code_work _ _ z ev rec Mu Fr Gap Bz(Begin z Bz Eq)Hit). }
assert(S62:YaW dispatcher e(strlit "op_returndatacopy",354500000)).
{ refine(Qefa.Ylxi _ _ _ _ _ _(Yh guestFn_op_returndatacopy)_ ev rec Mu M At E Fr Gap B QefV.YlxT _ _ Re _).
- vm_compute;eexists;reflexivity.
- vm_compute;reflexivity.
- intros z Z Bz Eq Hit;exact(QefW.returned_work _ _ z ev rec Mu Fr Gap Bz(Begin z Bz Eq)Hit). }
assert(S32:YaW dispatcher e(strlit "op_keccak",1541680000)).
{ refine(Qefa.Ylxi _ _ _ _ _ _(Yh guestFn_op_keccak)_ ev rec Mu M At E Fr Gap B Qefa.Ylxk _ _ Re _).
- vm_compute;eexists;reflexivity.
- vm_compute;reflexivity.
- intros z Z Bz Eq Hit;exact(QefY.Ylxf _ _ _ _ z ev rec Mu Fr Gap Bz(Begin z Bz Eq)Hit Z Push). }
split;[unfold span_rows;apply List.Forall_app;split;[exact FastOk|apply List.Forall_app;split;[unfold wide_rows;repeat(constructor;[assumption|]);constructor|apply List.Forall_app;auto]]|].
unfold log_rates;apply Ylx9;[exact(YlLL _ _ _(proj2(List.Forall_app _ _ _)(conj Pr FastOk)))|].
unfold Ylx8;apply Yla;[exact(YlLL _ _ _(proj2(List.Forall_app _ _ _)(conj Pr FastOk)))|apply YiE|].
exact(List.Forall_impl _(fun a=>rate_below lean_rate YR s dispatcher e a Re)Acc).
Qed.
Lemma Ylxy:List.forallb(listed copy_skip)YlLD=true. Proof. vm_compute;reflexivity. Qed.
Lemma Ylxz:List.forallb(listed hash_skip)YlLD=true. Proof. vm_compute;reflexivity. Qed.
  Theorem Yly0:YkR Yfd ->covered_starts(fun _ _ s0 k=>shallow_on copy_skip QG.entry_call(set_clock k s0)lean_rate span_price).
Proof. exact(shallow_given copy_skip Qeek.small_ranges span_price Ylxy Ylxs). Qed.
  Theorem Yly1:YkR Yfd ->covered_starts(fun _ _ s0 k=>shallow_on hash_skip QG.entry_call(set_clock k s0)lean_rate both_price).
Proof. exact(shallow_given hash_skip hash_ranges both_price Ylxz Ylxt). Qed.
End Qefj.
Module Qefk.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav QG2 QHj Qbd QaH QYM.
Import Q1X Qa3 Qf0 FrameIterationWork QbY.
Import panProps.
Import words.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yly2(p:prog 64):=match p with|Dec k One _(Seq(If _ _ _) (If _ _ _))=>bool_decide(k=strlit "done") |_=>false end.
Definition catches_driver(p:prog 64):=match p with|Call(Some(_,Some _))f _=>negb(outside_driver f) |_=>false end.
Definition Yly3 f:=outside_names YDi f||bool_decide(f=strlit "process_transaction").
Lemma round_only:Yly2 YR=true/\ forallb(YaD Yly2 outside_driver)(functions guestAst)=true/\ forallb(YaD catches_driver Yly3)(functions guestAst)=true/\ excludes_site catches_driver Yly3 YdC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition clean(r:option(result 64)):=match r with|None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>True|_=>False end.
Local Ltac resume_entry H:=destruct H as(vs&Args&Lookup&Nonzero);rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma clean_edge {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->catches_driver p=false ->clean(fst(evaluate(p,s))) ->clean(fst(evaluate(q,u))) \/excludes_site Yly2 outside_driver q=true.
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
Theorem Yly4 {F} (s t x:state 64 F):code s=Yi ->evaluate(YdC,s)=(None,t) ->reached YdC s YR x ->exists y,evaluate(YR,x)=(None,y).
Proof.
intros C Run Path.
destruct round_only as(Mark&Closed&Tables&Top).
assert(W:forall q u,reached YdC s q u ->clean(fst(evaluate(q,u))) \/excludes_site Yly2 outside_driver q=true).
{ intros q u R;induction R.
- left;rewrite Run;exact I.
- pose proof(YN _ _ C _ _ R)as Cp.
destruct IHR as[Ok|No].
+exact(clean_edge _ _ _ _ Cp H(YaR _ _ Tables _ _ _ _ C Top R)Ok).
+right;exact(Yy5 _ _ Closed _ _ _ _ Cp H No). }
destruct(W _ _ Path)as[Yes|No].
- destruct(evaluate(YR,x))as[[r|]y]eqn:E;[|eauto].
pose proof(Yai2 _ _ _ E)as Flow;destruct r;contradiction.
- change(excludes_site Yly2 outside_driver YR=true)in No;vm_compute in No;discriminate.
Qed.
End Qefk.
Module Qefl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBv QfZ QbgL Qdl QT QcMF Qap Qf8 Qql QQ Qw7 QSU QWL Qaq QJ QN QG.
Open Scope N_scope.
Import ListNotations.
Import SourceSemantics Parameters.
Import extra.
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
Import QpG Qdl QhH QdM Qap QbJ QbD Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QjV.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz Qav QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG.
Import QkF Qat Qux Qqi QiM QtY QtI.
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
Import QpG Qdl QhH QdM Qap QbJ QbD Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QjV.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG.
Import QkF Qat Qux Qqi QiM QtY QtI QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QkF Qat Qux Qqi QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qut Qav QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QrE QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 Qf8 QQv QCC Qut Qsz.
Import SiteTracker.
Import QSk Qeag Qeaf QJe Qd3 Qcs5.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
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
Import QbaJ QbIl Qas QT Qca FirstDirectRows QCJ QwW QD2 Qap QgJ QQ Qhl Qbe Qac Qaq QJ Qab QaJ QN Qat SiteTracker QaT Qa9 Qad.
Import QC5.
Open Scope N_scope.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import Qas QT FirstDirectRows QCJ QwW QD2 Qap QpM QnC QgJ QQ Qhl Qkm Qaq QjJ QaJ QN Qat SiteTracker QaT Qad QC5.
Import ListNotations.
Import Q1K QC5.
Import QbV0 QT FirstDirectRows QwW Qap QQ Qhl Qab QaJ QN Qat QaT.
Import Qk2 Qlc Qav.
Import Parameters.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qad QY.
Import Qaq Qac.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qah Qef Qai QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qaw QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM Qhy QaX QhI QbY Qa9 QMb Qr5 QLL QgJ.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QmU QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QtV QOF QNV QOp QOL.
Import option.
Import Qca QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef Qav.
Import Classical.
Import QnC.
Import QQ SiteTracker QJ Qaq QaJ QiN Qad QbX Qaj QjJ Qkm Qe0 QC5 Qqb.
Import QaQ QD2 Qwr Qqf Qbe.
Import Qmz Qap QpM Qav QME QCJ QN FirstDirectRows Qhl QaT Qas.
Import Qfo QeC Qhf QM3.
Import Ast HostMemory.
Import QT QN QQ Qap QaJ Qad QG Qai Qf8 Qah Qac QJ QbF QbYl Qaj QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import SourceSemantics.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qad Qap.
Import SiteTracker.
Import Qf9 Qbu QbJ QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QhH QgZ.
Import Qca Qil QiK QaG QbD QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qai Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz Qav.
Import QkQ Qcl Qcn Qah QQ QgJ.
Import QaF FrameIterationWork Qnn.
Import Qu0 Quv QvX QuX QuO QvT.
Import QtY Qf1 IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM Qsz QCC QQv QSk QnC QrE Q0n QcMU QKi.
Import QaT FirstDirectRows Qaq Qoj QSs QcK QAM QhE.
Import QT QaM QJ Qab QN QTD.
Open Scope hol_string_scope.
Import FirstDirectRows QwW.
Import byte.
Import Qaw.
Import QiK.
Import Qil.
Import Qca QcK Qkm.
Import QAM Q76.
Import QbdR QSf QbdT QcLW QCO QbdS QcLY QcLZ QbSV QcLa.
Import QcM8 QbSU ReachKey Q1c.
Import Qf8 QYI QZX QZP Q0V.
Import QIF QrE Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl QaT Q0Q QR6 QEF QSr QL7 QkF Qat QHf Qql QbF QX7 Q09 QWb Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ SiteTracker QJg QOk Qsz Qut QYH QXF QSU QKi.
Import Q0n QcMS QKE QpG QhH Qa3 Qap QaG Qbp QaP QaH Qac QoY Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ Qk4 QY Qi4 QjV QT QaJ QuQ QrQ Qcp QfL.
Import QhE Qf1 QkQ Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG.
Import Qux Qqi QiM QtY QtI QyF QAO QxZ QPL Qav QlM Quo QEm QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG QoY Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc.
Import FrameIterationWork.
Import Qvk Qru QfI Qpn QkF Qux Qqi QiM QtI QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QQv QCC QXN Q0n QcMU QOk QdcN.
Import FirstDirectRows QcKS Qaj.
Import QwW.
Import Q7c QTD.
Import QT Qf8 Qaq Qap Qat QgJ QcKY Qdl Qas Qgp QdM QaF QbJ QaG QbD Qah QQ Qbu Qac QhV Qai QJ Qab QiV Qk4 QjV QfJ Qi4 QN QG QoX Qcp QhH Qd3.
Import SiteTracker.
Import QY.
Import Qad Qfb QcKW QfZ Qdfj Qdfk Qdfm QWE QdhJ QbIl QcML QcMF QKE Qeag Qeah Qeaf Qut Qdj9 QBv QbdG Q6b Qkm QWL QrE.
Import panSem.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation crb:=(Yh guestFn_op_create).
Definition ready_create {F} (z:state 64 F):Prop:=forall key sh args q y b ls rt,lreach crb z(DecCall key sh(strlit "get_account")args q)y ->QJ.entry_call y(strlit "get_account")args b ls rt ->slab_reads b(set_locals ls(dec_clock y)).
Definition create_rest:=match prefix_target YjM[]crb with Some p=>p|None=>panLang.Skip end.
Lemma create_cut:prefix_target YjM[]crb=Some create_rest/\hasc(strlit "get_account")create_rest=false.
Proof. vm_compute;auto. Qed.
Theorem create_self_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s crb h ->Yj h=Yj s ->ready_create h.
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
destruct Core as(b1&t1&B1&T1&Cache&Reads);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-.
assert(Active:YF s ev)by exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))Eg)Ev).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfh bs tx msg fence first s h ev Eq Ta)as(cm&target&Pt&Name&Key&Lm).
assert(Ah:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Active).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
pose proof(dispatch_slab input ctxt s0 k s ws bs D Site Bs ltac:(lia)Work Place(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref))as Seen.
destruct Seen as(b2&w2&ch&nb&ki&li&Gb&Fo).
destruct(evaluate(Yz,s))as[ow u0]eqn:RunD.
pose proof(Late _ _ RunD)as Low.
pose proof(evaluate_clock _ _ _ _ RunD)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof(proj1 X)as Ex.
assert(I:rjbL h ev rec h).
{ apply(rjbL_data h s h ev rec(f_equal(@Yx HostMemory.HostMemory)Eq)).
split;[split;[exact Ex|intros q _;rewrite(f_equal memory Eq:memory h=memory s);reflexivity]|exact(conj Buf Arena)]. }
pose proof(conj Runtime(conj Cache Reads):Yd5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)as Is.
pose proof(Yfg s h _ _ _ _ _ _ _ _ _ _ _ _ Eq Is)as Ih.
pose proof(Yfh bs tx msg fence first s h ev Eq Ta)as Th.
intros key0 sh0 args q0 y b ls rt L En.
assert(Here:YJ(DecCall key0 sh0(strlit "get_account")args q0)(strlit "get_account")args)by(split;reflexivity).
destruct(YlIP YjM crb create_rest(proj1 create_cut)h _ y _ args L Here)as[(c' &At&Hc&_)|(v&Tail)]; [|exfalso;exact(Yfj _ _ _ _ _ _ Tail Here(proj2 create_cut))].
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))as My.
destruct(Yi6p start h y ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first c' args b ls rt(proj1 M)Rh Mh Fr Gap I Ih Th At Hc En)as(key&Addr&Rk&_).
destruct(Yi6O start h y ev rec c' args(proj1 M)Rh Mh Fr Gap I At Hc)as((Outer&_) &Ay).
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Bg:bodyof(strlit "get_account")=Yh guestFn_get_account)by(vm_compute;reflexivity).
rewrite Bg in Eb;subst b.
set(en:=set_locals ls(dec_clock y))in*.
pose proof Outer as(Dy&By&Ky&Wy).
pose proof(YFQ ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h y(conj Ah Ih)Ky(eq_trans Ay(eq_sym Ah))Dy By(fun q H=>Wy q(or_introl H)))as Iy.
pose proof(Yfg y en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj2 Iy))as Ie.
apply both_reads.
- apply YlIM;[exact(proj1 My)|].
exact(YlIQ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key(proj1 Ie)(proj2(proj2 Ie))Rk Addr).
- refine(get_account_seen en(proj1 My)_).
refine(seen_move s en b2 w2 ch nb ki li Gb Fo(dispatch_keys s en _(proj1(path_mapped _ _ _ _ M Site)) (Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))Here En))_).
intros a L1 U1;change(memory y a=memory s a);rewrite<-(f_equal memory Eq:memory h=memory s);apply Wy;left.
pose proof(proj1 Fo)as(_&_&_&_&_&_&_&_&_&Li&_).
change(w2n Yy)with scratchStart in Li;lia.
Qed.
Example create_check:(let f:=strlit "op_create" in let fam:=YY8(bodyof f)in round_check f 240&&forallb(YqG[f](YlQ f)(YmW f))(functions guestAst) &&Qav.excludes_site(YlQ f)(YmW f)YR&&forallb(YaD(fun p=>Yj2 p(bodyof f))(Qoj.in_list fam))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Yj2 p(bodyof f))(Qoj.in_list fam))(YBP(bodyof f)) &&forallb(Qoj.in_list fam)(ep_callees(bodyof f)) &&YlQ f(bodyof f))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem create_getter_covered:covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h crb 240 ->ready_create h).
Proof.
unfold opcode_place.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(create_self_round input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem rounds_create:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall z,reached YR h crb z ->ready_create z).
Proof.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds create_getter_covered))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At z Rz.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof create_check as Ck;cbv zeta beta in Ck;set(f:=strlit "op_create")in*;set(k:=240)in*;change crb with(bodyof f)in*.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM(YY8(bodyof f)) (bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End Qefl.
Module Qefm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBv QbgL Qdl QT Qap QQ Qw7 QSU QWL QJ QN QG.
Open Scope N_scope.
Import ListNotations.
Import SourceSemantics Parameters.
Import extra.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QpG Qp2 Qdl QdM Qap QbJ QbD Qbu Qhb QhV QoY Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI QfJ Qfb Qpn QN QG QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qc5 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QAC QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qp2 Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn Qd6 QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI QfJ Qfb Qpn QN QG QkK QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qeag Qeaf QJe Qcs5.
Open Scope hol_string_scope.
Import QbaJ QbIl Qas QT Qca FirstDirectRows QCJ QwW QD2 Qap QgJ QQ Qhl Qbe Qac QJ Qab QaJ QN Qat SiteTracker QaT Qa9.
Import QC5.
Import SourceSemantics Parameters SourceAllocation.
Import Qas QCJ QD2 QpM QnC QgJ Qkm QjJ SiteTracker.
Import Q1K QC5.
Import QbV0 QT FirstDirectRows QwW Qap QQ Qhl Qec Qab QaJ QN Qat QaT.
Import Qk2 Qlc Qav.
Import Parameters.
Import QeG QaH FrameIterationWork.
Import ProtectedGlobal.
Import Qvw PlacedSites.
Import RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 CoreSites3.
Import QvR QkO QsI QxC Qdc QLM QhA QgV Qow QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaX QhI QbY Qa9 QMb Qr5 QLL.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QmU QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb QOo Qkz Qa2 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import LinRel LinDom.
Import QFt QBR Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qk2 Qke Qef.
Import QiN QbX Qe0 QC5 Qqb.
Import QaQ QD2 Qwr Qqf Qbe Qmz QpM QME QCJ Qfo QeC QM3 QbYl.
Import QtY IRBackCapBuilderShift QiA Qcg Qhf.
Import QdcM QSk QnC QSs QE4 QDe QAC QpG Qqv QpI Qdx QAL Qwz QiK Qby QGk QGl QDs Qil QGL Qy3 QIC QID QIz QIK QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QD3 QFj QH8 Qca QcK Qxd QCp QjJ Qzv QCi.
Import QJC QJu Qf1 QAM QlM Q76 Qoj QhE QbdR QSf QbdT QcLW QCO QbdS QcLY QcLZ QbSV QcLa.
Import QcM8 QbSU ReachKey Q1c.
Import QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QkF QZO QUq QYe QXG QZw QWj QiM Q0b Q1l QO0 Qhl QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QHf Qpf QbF QX7 QlZ Q09 QaJ QWb QyE QoQ QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m QyF QLQ QaM QJg Qsz QYH QXF QSU QKi Qav QcMS QMw QQv QCC QXN Q0n QcMU QOk QdcN.
Import QbVo FirstDirectRows QcKS Qaj QcKU.
Import QcKR QbUy QwW.
Import QcKD QcKF Q7c QTD.
Import QT QdE SiteTracker.
Import Qap QcL3 Qec Qat QcL7 QgJ QbUv QbUw QcLJ QcKY Qdl Qas Qgp QdM QaF QbJ QaG QbD Qah QQ Qbu Qac QhV Qai QJ Qab QiV QcKZ Qk4 QjV QfJ Qi4 QN QG QoX Qcp QY.
Import Qfb QcKW QbaP QbUO QcLG Qdfj QcLK QcLH Qdfk Qdfm QWE QdhJ QbaM QbIl QcML QKE Qeag Qeah Qeaf Qdj9 QBv QbdG Qkm QWL.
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
Import QpG Qp2 Qdl QdM Qap QbJ QbD Qbu Qhb QhV QoY Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI QfJ Qfb Qpn QN QG QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qc5 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QAC QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qp2 Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn Qd6 QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI QfJ Qfb Qpn QN QG QkK QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qeag Qeaf QJe Qcs5 QpG.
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
Import Qp2 Qdl Qas QdM QaF Qa3 Qap QbJ QaG QbD Qah Qbp QaP QQ QaH Qbu Qac Qhb QhV Qai QoY QJ Qab Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ Qk4 QfI QfJ Qfb QY QN QG QkK Qi4 QjV QT QaJ QuQ QrQ Qcp QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 Qefl QecD.
Import panSem.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Theorem destruct_set_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->reached Yz s opcode h ->Yj h=Yj s ->Ylqm h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Fetch Late Hit Eq.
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
pose proof(Yta x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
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
refine(Ylqn input ctxt s0 k s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak lower D U Prior Site(path_mapped _ _ _ _ M Site)Fetch(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))Ta(proj1 Layout) (proj1(proj2 Layout))_ Indexed Jn Log h Hit Eq).
destruct(evaluate(Yz,s))as[r u]eqn:Rn;exact(Late _ _ Rn).
Qed.
Example destruct_table_check:(let f:=strlit "op_selfdestruct" in let fam:=YY8(bodyof f)in round_check f 255&&forallb(YqG[f](YlQ f)(YmW f))(functions guestAst) &&Qav.excludes_site(YlQ f)(YmW f)YR&&forallb(YaD(fun p=>Yj2 p(bodyof f))(Qoj.in_list fam))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Yj2 p(bodyof f))(Qoj.in_list fam))(YBP(bodyof f)) &&forallb(Qoj.in_list fam)(ep_callees(bodyof f)) &&YlQ f(bodyof f))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem destruct_getter_covered:covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h opcode 255 ->Ylqm h).
Proof.
unfold opcode_place.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(destruct_set_round input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Fetch _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem rounds_destruct_table:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall z,reached YR h opcode z ->Ylqm z).
Proof.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds destruct_getter_covered))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At z Rz.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof destruct_table_check as Ck;cbv zeta beta in Ck;set(f:=strlit "op_selfdestruct")in*;set(k:=255)in*;change opcode with(bodyof f)in*.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM(YY8(bodyof f)) (bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End Qefm.
Module Qefn.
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
Import QG Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import QJ.
Import Qjq QeC FrameIterationWork.
Import Qhf Qoq Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QrL QIL.
Import QBd Qds Qfo Qcg QF2 Qcl Qcn Qsa Qxq QDg QFL QUc QpU.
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
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr QeW QcJ QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 Qjq Qdx Qcg Qoq.
Import QrL QGP QeW Qsa QKA QLy QFL QUc.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ.
Import QeaY.
Import QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QFL Qeap QlM Qca QnC QM3.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qcl Qcn Qfl Qjq Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QBd QyD QebJ QlQ QXN.
Import QebM.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QiA QlQ QyD QwW QJ QeC Qfo Qeaf QeaZ QebM.
Import panSem.
  Local Opaque evaluate Yi guestAst source_work.
Import QebF QebD QecD Qefm QedX.
  Theorem destruct_in_rounds:YmP YR(Yh guestFn_destroy_storage)YiL ->YkR Yfd ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybs lean_rate YR s) [destruct_row]).
Proof.
intros Sm Given;apply(YTs 3).
refine(Ya8 _ _ _(Yab _ _(Yab _ _ rounds_destruct_table(Yab _ _ rounds_slab(Yab _ _ QebL.rounds_destruct_sets QebL.rounds_no_code))) (Yab _ _(Yab _ _(Yab _ _ Given Qeaw.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds))Q9E.environment))).
intros input ctxt s0 k((Rd&Rs&Rx&Rn) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
constructor;[|constructor].
refine(destruct_alive YR s(conj Gm(conj(pre_entry _ _ _(Qeaa.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)))_).
intros z Rz.
assert(Eb:Qca.bodyof(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity).
pose proof(Rs Late s At(strlit "op_selfdestruct",255)ltac:(unfold YFw;cbn[List.In];tauto)z)as Sl.
pose proof(Rx Late s At(strlit "op_selfdestruct",255) (or_introl eq_refl)z)as Se.
pose proof(Rn s At z)as Co.
cbn[fst]in Sl,Se;rewrite Eb in Sl,Se,Co.
refine(conj(Sl Rz)(conj(Se Rz)(conj _(Rd Late s At z Rz)))).
intros e Ce;destruct(Co Rz e Ce).
Qed.
End Qefn.
Module Qefo.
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
Import QG Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import QJ Qff.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qoq Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QrL QIL.
Import QBd Qds Qfo Qcg QF2 Qcl Qcn Qsa Qxq QDg QFL QUc QpU QU3.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import QxV.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 QjS Qjq Qdx Qcg Qff Qoq.
Import QrL QGP QeW Qff Qsa QKA QLy QFL QUc QeaW.
Import QU3 QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ.
Import QeaY.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QjS Qcl Qcn Qfl Qjq Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QBd QyD Qeda Qedb QlQ Qeae QXN QFL Qeaa Qeab.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qeb4 QebD Qeb5 QebE Qeb6 QebF QedZ.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk YbL low_opcodes.
  Lemma extras_from {F} (s:state 64 F):List.Forall(YaW YR s)Yfd ->YbZ YR s(Yh guestFn_destroy_storage)YiL ->List.Forall(YaW YR s)extras.
Proof.
intros G Site;unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdK _ _ "destroy_storage" _ _ _ Site);vm_compute;reflexivity|exact(List.Forall_inv_tail G)].
- constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]].
Qed.
Lemma more_from {F} (s:state 64 F):List.Forall(YaW YR s)Yfd ->YbZ YR s(Yh guestFn_destroy_storage)YiL ->List.Forall(YaW YR s)more_extras.
Proof. intros G Site;exact(more_given _ _(extras_from s G Site)). Qed.
Lemma hot_inside {F} root(start s:state 64 F):reached root start YR s ->QdzB.YoS Q9E.rate root start(Qff.Ybh Q9E.rows) ->QdzB.YoS Q9E.rate YR s(Qff.Ybh Q9E.rows).
Proof. intros At E f ps body rt n D Q;exact(QdzB.hot_inside _ _ _ _ _ _ _ At(E f ps body rt n D Q)). Qed.
Section Premises.
Hypothesis Sm:YmP YR(Yh guestFn_destroy_storage)YiL.
Hypothesis Given:YkR Yfd.
Lemma op_code f:List.In f op_names ->exists c,List.In c YFw/\fst c=f.
Proof.
intro I;unfold op_names in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)|exists(strlit "op_selfbalance",71)|exists(strlit "op_selfdestruct",255)];(split;[unfold YFw;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma set_op_code f:List.In f set_ops ->exists c,List.In c Q7c.YMA/\fst c=f.
Proof.
intro I;unfold set_ops in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)];(split;[unfold Q7c.YMA;cbn[List.In];tauto|reflexivity]).
Qed.
Theorem calls_in_rounds:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybs lean_rate YR s)open_rows).
Proof.
apply(YTs 3).
refine(Ya8 _ _ _(Yab _ _ Qebk.scan_in_rounds(Yab _ _(Yab _ _(Yab _ _(Yab _ _ rounds_slab rounds_read)Q7c.YlK8) (Yab _ _ rounds_read_sets(Yab _ _(Yab _ _ QebL.rounds_destruct_sets QebL.rounds_no_code) (Yab _ _ QebK.rounds_call_codes QebK.rounds_read_codes)))) (Yab _ _(Yab _ _(Yab _ _ Given Qeaw.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds))Q9E.environment)) )).
intros input ctxt s0 k(Scan& (((Rd&Rr) &Rs) & (Rt& (Rx&Rn) &Rc&Re)) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
assert(Slab:forall f,List.In f op_names ->forall z,reached YR s(Qca.bodyof f)z ->Qeaf.slab_reads(Qca.bodyof f)z)by(intros f I z Rz;destruct(op_code f I)as(c&Ic& <-);exact(Rd Late s At c Ic z Rz)).
assert(Sets:forall f,List.In f set_ops ->forall z,reached YR s(Qca.bodyof f)z ->Q7c.YkI(Qca.bodyof f)z)by(intros f I z Rz;destruct(set_op_code f I)as(c&Ic& <-);exact(Rs Late s At c Ic z Rz)).
rewrite open_rows_split;apply List.Forall_app;split.
- refine(read_set_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (List.Forall_inv(Scan s t At Run))_);intros f I z Rz.
change(List.In f(List.app reader_names(List.app set_ops[strlit "op_selfdestruct"])))in I;apply List.in_app_iff in I as[I|I];[|apply List.in_app_iff in I as[I|[<-|[]]]].
+apply List.in_map_iff in I as(c& <- &Ic);exact(conj(Rr Late s At c Ic z Rz)(conj(Rt Late s At c Ic z Rz)(Re Late s At c Ic z Rz))).
+refine(conj(Slab f _ z Rz)(conj(Sets f I z Rz)_));[|destruct(set_op_code f I)as(c&Ic& <-);exact(Rc Late s At c Ic z Rz)].
cbn[set_ops List.map List.In]in I;unfold op_names;cbn[List.map List.In];tauto.
+refine(conj(Slab _ _ z Rz)(conj(Rx Late s At(strlit "op_selfdestruct",255) (or_introl eq_refl)z Rz)_));[unfold op_names;cbn[List.map List.In];tauto|].
intros e Ce;destruct(Rn s At z Rz e Ce).
- exact(rest_rows_alive _ _(slab_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)Slab Sets)).
Qed.
End Premises.
Import Q7c QebK Qdlq.
Theorem call_tests_in_rounds:YmP YR(Yh guestFn_destroy_storage)YiL ->YkR Yfd ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybs lean_rate YR s)call_test_rows).
Proof.
intros Sm Given;apply(YTs 3).
refine(Ya8 _ _ _(Yab _ _ Qebk.scan_in_rounds(Yab _ _(Yab _ _ rounds_slab(Yab _ _ YlK8(Yab _ _ rounds_call_codes YlUs))) (Yab _ _(Yab _ _(Yab _ _ Given Qeaw.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds))Q9E.environment)))).
intros input ctxt s0 k(Scan& (Rs&Rx&Rn&Rt) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
refine(call_test_rows_alive YR s(conj Gm(conj(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))) (List.Forall_inv(Scan s t At Run))_).
intros f I z Rz.
assert(Code:exists k0,List.In(f,k0)YMA)by(cbn in I;repeat destruct I as[<-|I];try contradiction;eexists;cbn;eauto 6).
destruct Code as(k0&Ic).
exact(conj(Rs Late s At(f,k0) (YlK6 _ Ic)z Rz)(conj(Rx Late s At(f,k0)Ic z Rz)(conj(Rn Late s At(f,k0)Ic z Rz)(Rt Late s At(f,k0)Ic z Rz)))).
Qed.
Section TestPremises.
Hypothesis Sm:YmP YR(Yh guestFn_destroy_storage)YiL.
Hypothesis Given:YkR Yfd.
Theorem low_quick_given:covered_starts(fun _ _ s0 k=>QedN.focused_split QG.entry_call(set_clock k s0)lean_rate low_quick_price).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Given Qeaw.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ Q9E.environment(Yab _ _(Qefn.destruct_in_rounds Sm Given) (Yab _ _(calls_in_rounds Sm Given) (call_tests_in_rounds Sm Given)))))).
intros input ctxt s0 k(((G&Pair) &Site&_) &E&Kill&Calls&Test)s t j b i At M Heap Run W NC Seen Op.
pose proof(more_from s(G s At) (Site s At))as Gm.
exact(low_opcodes YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (proj2(List.Forall_app _ _ _)(conj(Test s t At Run) (List.Forall_cons _(List.Forall_inv(Kill s t At Run)) (Calls s t At Run))))s t j(reached_root _ _)M Heap Run W NC b i Seen Op).
Qed.
End TestPremises.
End Qefo.
Module Qefp.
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
Import QbT QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Open Scope N_scope.
Import Qhf.
Import QdMP.
Local Opaque evaluate Yi source_work.
  Import Qddf.
  Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(Ywm T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
Definition bound f args x(l:renv):renv:=match T f(List.map(range l)args)with Some(_,ret)=>setr x ret l|None=>rdrop x l end.
Fixpoint trace fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with|Dec x _ e q=>plus(Some(YA p)) (trace fuel(setr x(YlLS l e)l)q) |Seq a b=>plus(Some 1) (plus(flat_at l a) (trace fuel(behind a l)b)) |DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YA p)) (plus(call_part f args l) (match args with[e]=>if andb(Ydc f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C*fst(flat(range l e))) (flat_at(rdrop x l)q)else trace fuel(bound f args x l)q|_=>trace fuel(bound f args x l)q end))else None|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YtU root start f args out.
Hypothesis Xs:YAs root start X.
Theorem trace_ok fuel:forall p l n(s:state 64 F),trace fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YdR C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->YdR C s q m).
{ intros q m Qm Rq;destruct(YJN T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(Yyv C s q m Ok M H B). }
destruct p;cbn[trace]in Q;try exact(Fl _ _ Q Re).
- apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(YlLU s l K _ v V)).
- apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YI _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-YdR C s(DecCall y sh f args ?q)_=>assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->QbT.Ybq(set_locals ls(dec_clock s))body a); [intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;exact(proj1(YEH root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];assert(Pl:trace fuel(bound f args y l)q=Some b ->YdR C s(DecCall y sh f args q) (YA(DecCall y sh f args q)+(a+b))); [intro Qp;apply(YlLR C(fun v=>forall n0 ret,T f(List.map(range l)args)=Some(n0,ret) ->ranged ret v));[exact M|exact H|exact Cal|exact Fo| |]; [intros body ls rt v z En E n0 ret Tq;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];exact(proj2(YEH root start T Ts _ _ n0 ret _ vs body ls rt s l _ z j Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E ltac:(discriminate)J)v eq_refl) |intros en Step Me He Oth(v&Lk&Rg);refine(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He _);unfold bound;destruct(T f _)as[[n0 ret]|];[|exact(other_locals l y s en K Oth)];intros z c u A V;unfold setr in A;cbn[rassoc]in A;destruct(Yc8 z y)as[->|Dz]; [injection A as<-;rewrite Lk in V;injection V as<-;exact(Rg n0 ret eq_refl)|exact(other_locals l y s en K Oth z c u A V)]]|]end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with Ydc ?f _=_=>destruct(Yc8 f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply(QpU.at_grow C(fst(flat(range l e))));[exact M|exact H|exact Cal|exact Fo| |].
+intros body ls rt v z En E;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as<-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w& ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(QpU.alloc_less _ s e w body ls rt v z M H Ex _ En E);lia.
+intros en Step Me He Oth;destruct(YJN T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(Yyv C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End Qefp.
Module Qefq.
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
Import Qefp.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi guestAst source_work.
  Definition blake_quote:=trace lean_rate base_rows no_loops 100[] (Yh guestFn_pre_blake2f).
Definition Yly5:=Eval vm_compute in blake_quote.
Definition blake_short:N:=Eval vm_compute in match Yly5 with Some n=>n|None=>0 end.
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
End Qefq.
Module Qefr.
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
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbT QbM.
Import QJ.
Import QeC FrameIterationWork Qa8.
Import Qhf Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h Qa6f QFL QdbL.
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
Import Qay QbM QT QN QQ.
Open Scope N_scope.
Import QbT Qa8 QJ QsH Qa6f QSS Qa2t QaM Qa6n QFy Qds QeC QrN Qddf.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi source_work.
  Local Abbreviation few_check_price:=Qddj.YlLf.
Local Abbreviation few_check_work:=Qddj.YlLj.
Import QdzW.
  Definition dry_check {F}(s:state 64 F):Prop:=forall u,caller_path Y7c YvH u Ylw s ->False.
Theorem dry_wrapper_work {F} root(start s:state 64 F):reached root start Ylw s ->mapped s ->dry_check s ->Ybq s Ylw YJn.
Proof.
intros R M Dry r t k E NT W.
pose proof(Yb4A _ _ _ _ YJn 1 s r t k checker_cut(@YdY F _ YXR _ _ prefix_price)ltac:(lia) (fun u Path _=>False_ind _(Dry u Path))M E NT W).
lia.
Qed.
Theorem dry_pair_holds {F} (root:prog 64) (start:state 64 F):(forall s,reached root start Ylw s ->mapped s ->dry_check s) ->Yb2 lean_rate root start(strlit "pre_alt_bn128_pairing_check",([],YJn)).
Proof.
intro V;refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yyv lean_rate s _ _ pair_floor M H(dry_wrapper_work root start s Re M(V s Re M))).
Qed.
Eval vm_compute in YJn.
End Qefr.
Module Qefs.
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
Import Qddf.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi guestAst source_work.
  Import QdzU.
Definition Yly6:=Qefp.trace lean_rate(modexp_rows digits)no_loops 100[] (Yh guestFn_pre_modexp).
Definition Yly7:N:=Eval vm_compute in match Yly6 with Some n=>n|None=>0 end.
Lemma check_modexp:Yly6=Some Yly7.
Proof. vm_cast_no_check(eq_refl(Some Yly7)). Qed.
Print Yly7.
Local Opaque Qefp.trace digits known fits.
Theorem Yly8 {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)Yfd ->Yb2 lean_rate root start(strlit "pre_modexp",([],Yly7)).
Proof.
intro Given;refine(row_from root start _ _ _ decl_modexp _);intros s Re M H.
exact(Qefp.trace_ok lean_rate(modexp_rows digits)no_loops root start(modexp_rows_hold root start digits(digits_hold root start Given)) (no_loops_hold root start)100%nat _[]_ s check_modexp Re M H(knows_none F s)).
Qed.
End Qefs.
Module Qeft.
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
Import Qgr Qao QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import Qwb QJ.
Import QjS Qjq QeC FrameIterationWork Qa8.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h QdMN QdaO.
Import QFL Qds QeC Qv8 QyR Qhc Qfo QmY QlU Qkw QdaL QdaO.
Open Scope N_scope. Open Scope hol_string_scope. Import ListNotations.
  Import Qa8 Qbn.
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition phases:list rng:=[(0,15);(16,31);(32,47);(48,63);(64,79)].
Definition Yly9:list order:=(List.map(fun a=>Do(Row 10 "rmd_f" [a;top;top;top]))phases++List.map(fun a=>Do(Row 10 "rmd_k" [a]))phases++List.map(fun a=>Do(Row 10 "rmd_kp" [a]))phases++[Do(Sink 300 "ripemd160_block")])%list.
Definition YlyA:state2:=List.fold_left(YkVp trial_text)Yly9(YkVV repriced,sharp_rows).
Definition rmd_fine:N:=Eval vm_compute in match QSF.YaOM(YaI(fst YlyA))with Some n=>n|None=>0 end.
Lemma rmd_fine_checked:YdF(QSF.YaOM(YaI(fst YlyA)))rmd_fine=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ripemd_rows:=least base_rows(known(fst YlyA|+ (strlit "ripemd160",rmd_fine))(List.app YkVb(snd YlyA))).
Definition ripemd_short:N:=Eval vm_compute in match grown ripemd_rows(Yh guestFn_pre_ripemd160)with Some n=>n|None=>0 end.
Lemma check_ripemd:YdF(grown ripemd_rows(Yh guestFn_pre_ripemd160))ripemd_short=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlyB F:good F YlyA.
Proof.
unfold YlyA;apply(YkVr F _ _ _(trial_text_ok F));split;[exact(YkVX _(YlF2 F))|exact(YSl F)].
Qed.
Lemma YlyC F c n:@Ydq F c ->QSF.YaOM c=Some n ->@Yb1 F YA Qa1w.YaO8 n.
Proof.
intros E Q;unfold QSF.YaOM in Q.
exact(@QSF.YaOK _ _ F c E(fun s u w=>Qa1w.YaO6 s u _ _ w)_ _ _ Q).
Qed.
Local Opaque QSF.YaOM YlyA rmd_fine YaI.
Lemma rmd_named F:@YN9 F(strlit "ripemd160",rmd_fine).
Proof.
assert(B:@Yb1 F YA Qa1w.YaO8 rmd_fine).
{ refine(YlyC F(YaI(fst YlyA))rmd_fine _ _);[exact(proj1(YlyB F))|exact(YdT _ _ rmd_fine_checked)]. }
refine(named "ripemd160" Qa1w.YaO8 rmd_fine _ B);vm_compute;reflexivity.
Qed.
Local Opaque tier base_rows YkVb.
Theorem ripemd_short_holds {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)Yfd ->Yb2 lean_rate root start(strlit "pre_ripemd160",([],ripemd_short)).
Proof.
intro Given;refine(grown_holds root start ripemd_rows _ _ _ decl_ripemd _(YdT _ _ check_ripemd)).
refine(least_holds root start _ _(base_hold root start Given) (fine_rows root start _ _)).
refine(known_ok F _ _(YsB _ _ _(proj1(YlyB F)) (rmd_named F))_).
apply List.Forall_app;split;[exact YkVk|exact(proj2(YlyB F))].
Qed.
End Qeft.
Module Qefu.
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
Import Qgr QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import Qwb QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h QdMN QdaO.
Import QFL Qds QeC Qv8 QyR Qhc Qfo QmY QlU Qkw QdaO.
Open Scope N_scope. Open Scope hol_string_scope. Import ListNotations.
  Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition modded:list(mlstring*N):=(strlit "u256_mulmod",Qt1.YLo)::repriced.
Definition YlyD:state2:=List.fold_left(YkVp trial_text) [Do(Sink 300 "p256_fp_reduce");Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify");Do(Sink 300 "secp256k1_ecrecover")] (YkVV modded,sharp_rows).
Definition short_rows:=least base_rows(known(fst YlyD)(List.app YkVb(snd YlyD))).
Definition YlyE:N:=Eval vm_compute in match grown short_rows(Yh guestFn_pre_p256verify)with Some n=>n|None=>0 end.
Definition YlyF:N:=Eval vm_compute in match grown short_rows(Yh guestFn_pre_ecrecover)with Some n=>n|None=>0 end.
Lemma check_p256:YdF(grown short_rows(Yh guestFn_pre_p256verify))YlyE=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_ecrecover:YdF(grown short_rows(Yh guestFn_pre_ecrecover))YlyF=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlyG F:List.Forall(@YN9 F)modded.
Proof.
constructor;[|exact(YlF2 F)].
refine(named "u256_mulmod" (Yh guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(Qt1.Yl3y F)].
Qed.
Lemma YlyH F:good F YlyD.
Proof.
unfold YlyD;apply(YkVr F _ _ _(trial_text_ok F));split;[exact(YkVX _(YlyG F))|exact(YSl F)].
Qed.
Definition YlyI:list YbJ:=[(strlit "pre_modexp",([],Qefs.Yly7));(strlit "pre_p256verify",([],YlyE));(strlit "pre_ecrecover",([],YlyF));(strlit "pre_ripemd160",([],Qeft.ripemd_short))].
Local Opaque tier base_rows YlyD YkVb.
Lemma YlyJ {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)Yfd ->holds root start short_rows.
Proof.
intro Given;refine(least_holds root start _ _(base_hold root start Given) (fine_rows root start _ _)).
refine(known_ok F _ _(proj1(YlyH F))_).
apply List.Forall_app;split;[exact YkVk|exact(proj2(YlyH F))].
Qed.
Theorem YlyK {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)Yfd ->List.Forall(Yb2 lean_rate root start)YlyI.
Proof.
intro Given;pose proof(YlyJ root start Given)as H;unfold YlyI.
constructor;[exact(Qefs.Yly8 root start Given)|].
constructor;[exact(grown_holds root start _ _ _ _ decl_p256 H(YdT _ _ check_p256))|].
constructor;[exact(grown_holds root start _ _ _ _ decl_ecrecover H(YdT _ _ check_ecrecover))|].
constructor;[exact(Qeft.ripemd_short_holds root start Given)|constructor].
Qed.
End Qefu.
Module Qefv.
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
Import Qgr Qao QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import QJ.
Import QjS Qjq QeC FrameIterationWork Qa8.
Import Qhf Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h QdMN.
Import QFL Qds QeC Qv8 QyR Qhc Qfo QmY QlU QdaL.
Open Scope N_scope. Open Scope hol_string_scope. Import ListNotations.
  Import Qa8 Qbn.
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Import Qeft.
Definition light:=fst YlyA|+ (strlit "memcpy",QdVN.copy) |+ (strlit "memzero",QdVN.zero).
Lemma YlyL F:@Ydq F(YaI light).
Proof.
exact(YsB _ _ _(YsB _ _ _(proj1(YlyB F)) (QdVN.YZS F)) (QdVN.zero_bound F)).
Qed.
Eval vm_compute in(QdVN.copy,QdVN.zero).
Definition rmd_fine:N:=Eval vm_compute in match QSF.YaOM(YaI light)with Some n=>n|None=>0 end.
Lemma rmd_fine_checked:YdF(QSF.YaOM(YaI light))rmd_fine=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ripemd_rows:=least base_rows(known(fst YlyA|+ (strlit "ripemd160",rmd_fine))(List.app YkVb(snd YlyA))).
Definition ripemd_short:N:=Eval vm_compute in match grown ripemd_rows(Yh guestFn_pre_ripemd160)with Some n=>n|None=>0 end.
Lemma check_ripemd:YdF(grown ripemd_rows(Yh guestFn_pre_ripemd160))ripemd_short=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Print rmd_fine.
Print ripemd_short.
Local Opaque QSF.YaOM YlyA rmd_fine YaI.
Lemma rmd_named F:@YN9 F(strlit "ripemd160",rmd_fine).
Proof.
assert(B:@Yb1 F YA Qa1w.YaO8 rmd_fine).
{ refine(YlyC F(YaI light)rmd_fine _ _);[exact(YlyL F)|exact(YdT _ _ rmd_fine_checked)]. }
refine(named "ripemd160" Qa1w.YaO8 rmd_fine _ B);vm_compute;reflexivity.
Qed.
Local Opaque tier base_rows YkVb.
Theorem ripemd_short_holds {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)Yfd ->Yb2 lean_rate root start(strlit "pre_ripemd160",([],ripemd_short)).
Proof.
intro Given;refine(grown_holds root start ripemd_rows _ _ _ decl_ripemd _(YdT _ _ check_ripemd)).
refine(least_holds root start _ _(base_hold root start Given) (fine_rows root start _ _)).
refine(known_ok F _ _(YsB _ _ _(proj1(YlyB F)) (rmd_named F))_).
apply List.Forall_app;split;[exact YkVk|exact(proj2(YlyB F))].
Qed.
End Qefv.
Module Qefw.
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
Import Qgr QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h QdMN.
Import QFL Qds QeC Qv8 QyR Qhc Qfo QmY QlU.
Open Scope N_scope. Open Scope hol_string_scope. Import ListNotations.
  Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Import Qefu.
Local Abbreviation recover:=(strlit "secp256k1_recover",QdYU.YlAv).
Definition YlyM:list order:=[Do(Row 400 "keccak256" [top;(64,64);top]);Do(Row 300 "memcpy" [top;top;(0,32)]);Do(Sink 300 "secp256k1_address_of_point");Do(Sink 300 "secp256k1_ecrecover")].
Definition YlyN:state2:=List.fold_left(YkVp trial_text)YlyM(fst YlyD|+recover,snd YlyD).
Lemma light_good F:good F YlyN.
Proof.
unfold YlyN;apply(YkVr F _ _ _(trial_text_ok F));split;[|exact(proj2(YlyH F))].
refine(YsB _ _ _(proj1(YlyH F))_).
refine(named "secp256k1_recover" (Yh guestFn_secp256k1_recover)_ _ _);[vm_compute;reflexivity|exact(QdYU.YlAw F)].
Qed.
Definition YlyO:=least base_rows(known(fst YlyN)(List.app YkVb(snd YlyN))).
Eval vm_compute in(QdYU.YlAv,YlyF).
Definition light_fee:N:=Eval vm_compute in match grown YlyO(Yh guestFn_pre_ecrecover)with Some n=>n|None=>0 end.
Print light_fee.
Lemma YlyP:YdF(grown YlyO(Yh guestFn_pre_ecrecover))light_fee=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque tier base_rows YlyN YkVb.
Lemma YlyQ {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)Yfd ->holds root start YlyO.
Proof.
intro Given;refine(least_holds root start _ _(base_hold root start Given) (fine_rows root start _ _)).
refine(known_ok F _ _(proj1(light_good F))_).
apply List.Forall_app;split;[exact YkVk|exact(proj2(light_good F))].
Qed.
Theorem YlyR {F} root(start:state 64 F):List.Forall(YaW root start)Yfd ->Yb2 lean_rate root start(strlit "pre_ecrecover",([],light_fee)).
Proof. intro G;exact(grown_holds root start _ _ _ _ decl_ecrecover(YlyQ root start G) (YdT _ _ YlyP)). Qed.
End Qefw.
