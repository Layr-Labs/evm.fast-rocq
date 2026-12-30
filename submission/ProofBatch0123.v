From Candidate Require Import ProofBatch0096 ProofBatch0100 ProofBatch0006 ProofBatch0067 ProofBatch0014 ProofBatch0122 ProofBatch0058 ProofBatch0001 ProofBatch0000 ProofBatch0066 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0002 ProofBatch0046 ProofBatch0013 ProofBatch0054 ProofBatch0095 ProofBatch0064 ProofBatch0084 ProofBatch0092 ProofBatch0018 ProofBatch0003 ProofBatch0091 ProofBatch0062 ProofBatch0004 ProofBatch0077 ProofBatch0120 ProofBatch0089 ProofBatch0085 ProofBatch0121 ProofBatch0056 ProofBatch0055 ProofBatch0028 ProofBatch0021 ProofBatch0086 ProofBatch0045 ProofBatch0090 ProofBatch0082 ProofBatch0053 ProofBatch0065 ProofBatch0044 ProofBatch0035 ProofBatch0081 ProofBatch0116 ProofBatch0119 ProofBatch0057 ProofBatch0083 ProofBatch0063 ProofBatch0036 ProofBatch0012 ProofBatch0023 ProofBatch0043 ProofBatch0040 ProofBatch0047 ProofBatch0010 ProofBatch0011 ProofBatch0080 ProofBatch0093 ProofBatch0034 ProofBatch0117 ProofBatch0118 ProofBatch0097 ProofBatch0025 ProofBatch0022 ProofBatch0069 ProofBatch0103 ProofBatch0108 ProofBatch0059 ProofBatch0072 ProofBatch0009 ProofBatch0070 ProofBatch0073 ProofBatch0098 ProofBatch0051 ProofBatch0078 ProofBatch0099 ProofBatch0088 ProofBatch0032 ProofBatch0038 ProofBatch0075 ProofBatch0026 ProofBatch0107 ProofBatch0110 ProofBatch0037 ProofBatch0076 ProofBatch0101 ProofBatch0087 ProofBatch0008 ProofBatch0074 ProofBatch0019 ProofBatch0005 ProofBatch0041 ProofBatch0052 ProofBatch0029 ProofBatch0068 ProofBatch0042 ProofBatch0020 ProofBatch0049 ProofBatch0030 ProofBatch0061 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0071 ProofBatch0102 ProofBatch0060.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Arith.Wf_nat.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QcNZ.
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
Import QTF QbfQ QY Qgq Qb0 QaJ QcNS QcNR QbK Qaj Qta QQ QbO Qab Qai Qpa QJ Qah Qzh Qaa QN QG Qks QcNP QcNT QcNU QcNY QaF QPy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
 
Definition YiAr {F}(d u:state 64 F)(v:N):=exists en mid child cm,reached YA d Ybo en/\
evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yy u=Yy mid/\YF u child/\
Yj u child 112=panSem.Word cm/\w2n child+280<=w2n(cm+n2w 32)%w/\
transfer_arguments en u cm/\
(forall ev rec,YF d ev ->FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord rec) ->Yd1 d en ev rec/\Yj u ev 112=Yj en ev 112/\
((v=244 \/v=250) ->YiAP d en u/\YiAY d en ev) /\
(~(v=244 \/v=250) ->YiAV d en ev)).
 
Definition YiAs {F}(d u:state 64 F)(v:N):=forall fresh,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) ->
(Yj u fresh 16=panSem.Word(n2w 2) ->(v=240 \/v=245) /\YiAq d u) /\
((v=240 \/v=245) ->Yj u fresh 16=panSem.Word(n2w 2)) /\
(~(v=240 \/v=245) ->YiAr d u v).
Theorem YiAt v input ctxt s0 k lower(d s t u:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->reached YA d Ybo s ->nested_frames root stack((ev,rec)::tail) ->Yaz s ev rec ->Yad s ev ->Yiw s ev ->Yd1 d s ev rec ->
(Ymd s \/YAb s) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->lower<=clock t ->Yy u=Yy t ->~(v=240 \/v=245) ->Yaz d ev rec ->
((v=244 \/v=250) ->Ymd s/\quiet_path d s/\YiAY d s ev) ->
(~(v=244 \/v=250) ->YiAV d s ev) ->YUX start d d u ev rec tail lower/\YiAs d u v.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq NotCreate Entry Quiet Paid.
split;[exact(YiAU input ctxt s0 k lower d s t u ev rec tail root stack D U P Site At N St Pl Fits Obs Mode Run Time Eq)|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(Ywe input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(YiAT input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)as(child&cr&msg&Act&C&Fc&G&L& (_&_&Tag&_) & (Ptr&Top&Args) &Hold&Parent&B).
intros fresh Cur;split;[intro Kind|].
2:{ split;[intro Create;contradiction|intros _].
exists s,t,child,msg;refine(conj At(conj Run(conj Eq _))).
refine(conj _(conj _(conj Top(conj _ _)))).
- unfold YF;rewrite(f_equal snd Eq:globals u=globals t);exact Act.
- unfold Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Ptr.
- unfold transfer_arguments,Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Args.
- intros e r A R.
destruct Entry as((E&Old&_) &_).
unfold YF in A,E;rewrite E in A;injection A as<-.
rewrite Old in R;injection R as<-;refine(conj Obs(conj _(conj _ Paid))).
{ unfold Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Parent. }
intro Op;destruct(Quiet Op)as(Q&Origin&Recipient);split;[|exact Recipient].
intros bs tx msg0 fence first owns Rt;unfold Yj;rewrite(f_equal fst Eq:memory u=memory t).
exact(Hold Q d(proj1(path_mapped _ _ _ _ M Site))Site Origin bs tx msg0 fence first owns Rt). }
rewrite(f_equal snd Eq:globals u=globals t),C in Cur;injection Cur as<-.
unfold Yj in Kind,Tag;rewrite(f_equal fst Eq:memory u=memory t),Tag in Kind;discriminate Kind.
Qed.
End QcNZ.
Module QeZ.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QKv QbRu QaJ QcW FrameIterationWork QbZ Qak QP3 QN QAa.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Definition YiAu:list N:=YfUb++[81;86;87;243;253;32;84;93;59;63;49;71].
Definition YiAv:list N:=[60;55;57;62;94;82;83].
Definition Ym5:list N:=[160;161;162;163;164].
Definition Yn2:list N:=[240;241;242;244;245;250].
Definition YiAw:list N:=YiAv++Ym5++[85;255]++Yn2.
Definition YiAx(i:N):=negb(List.existsb(N.eqb i)YiAu).
Lemma YiAy:List.filter YiAx YfUq=
[55;57;60;62;82;83;85;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.
Lemma YiAz {F}(s y:state 64 F)j pc(op:word 8):Yq2 s y j ->~YbP s y j ->eval s(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w op)) ->w2n op<>243 ->w2n op<>253 ->w2n op<>32 ->~List.In(w2n op)[84;93;59;63;49;71] ->List.In(w2n op)YiAw.
Proof.
intros((((Ar&Ml) &_) &_) &_)NC Pc Fetch N1 N2 NK Done.
destruct Ar as[Bad|[J Na]];[contradiction|].
destruct J as[Bad|(p&b&Pos&Get&Out&N6&N7)];[contradiction|].
rewrite Pc in Pos;injection Pos as<-;rewrite Fetch in Get;injection Get as W.
assert(E:w2n op=w2n b).
{
pose proof(w2n_lt op)as X;pose proof(w2n_lt b)as Y;change(w2n op<256)in X;change(w2n b<256)in Y.
change(dimword 64)with 18446744073709551616 in W;rewrite !N.mod_small in W by lia;exact W. }
rewrite<-E in N6,N7.
assert(Not:~List.In(w2n op)YiAu).
{ unfold YiAu;rewrite List.in_app_iff;intros[A|[H|[H|[H|[H|[H|[H|H]]]]]]].
- apply Na;exists pc,op;auto.
- destruct Ml as[Bad|M];[contradiction|];apply M;exists pc;split;[exact Pc|rewrite Fetch,H;reflexivity].
- exact(N6(eq_sym H)).
- exact(N7(eq_sym H)).
- exact(N1(eq_sym H)).
- exact(N2(eq_sym H)).
- exact(NK(eq_sym H)).
- exact(Done H). }
assert(K:List.In(w2n op)(List.filter YiAx YfUq)).
{ apply List.filter_In;split;[rewrite E;exact(YgDV b Out)|].
unfold YiAx;apply Bool.negb_true_iff.
destruct(List.existsb _ _)eqn:B;[|reflexivity].
apply List.existsb_exists in B as(q&I&EQ);apply N.eqb_eq in EQ;subst q;contradiction. }
rewrite YiAy in K.
repeat(destruct K as[H|K];[rewrite<-H;cbn;solve[repeat(first[left;reflexivity|right])]|]).
contradiction.
Qed.
End QeZ.
Module Q7L.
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
Import Qpi QU QaJ QbK QQ Qbk Qil Qd3 Q9f QjX QGf QbRL Qap Qb0 Qj2 QJ Qac Qah QT QN QG QrR QaF Quu QZm QL9 Qee QVS Q6i QBm Qdv Q1y QkP QbgQ Qg2 Qa2 QbNM QkC Qab Qai QbS Qaa QpP QgB Qaj QY QaI Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiB0(s mid en:S)ev:mapped s ->YF s ev ->YH ev ->evaluate(YtF,s)=(None,mid) ->Yl en=Yl mid ->Y77 s en ev.
Proof.
intros M A Fr Run Eq.
refine(Yi5V s mid en ev _(YRf mid en ev(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj D(conj B(conj _ _))).
- intros key In.
refine(YbI key _(YmU key)YtF _ s mid _(proj1 M)Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros a Range;refine(Y9o s mid ev None a M A _ Run).
intros i L;apply(Yi5X ev Fr a i Range);destruct L as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Theorem YiB1 input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(Yhyv a u ev rec 71(or_introl eq_refl)Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
destruct(YfP bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(YgnD YA a h t ev cm target r(qbb a ev rec)At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj1 Q)))) (fun x y=>Yg6 a x y ev rec)_ _ I Body Good).
- intros stmt x y o fuel Check Mx(Bw&Buf)Step Flow.
exact(conj(YMK x y a ev rec stmt fuel o Check Mx Fr Gap Bw Step Flow)
(proj2(Ysz stmt x y ev rec fuel o Check Mx Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiB0 h mid en ev Mh(proj1(proj1(proj1(proj1 I))))Fr Fee Eq)as Outer.
pose proof(Yi5V a h en ev(YRf a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YFg ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YBT h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfp a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:YGz true en tx target).
{ destruct(Ywn bs tx msg fence first en target(Ylu bs tx msg fence first h en target Pass Key)Reads)as[[L|H]|[R _]].
- left;right;exact(Yi3u en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeX en ev rec(proj1(proj1 Q)))as(sp&Sp&Bound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Get)as Time.
exact(Yi3q input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root Site)U P Get ltac:(lia)Fr Gap Live target Phase Arg Sp Bound Cap Q).
Qed.
End Q7L.
Module Qt3.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qey BBCall QbRS Qfr BBCopy QtP Qqm QkF Qee Qb2 Qdb Qvp Qjd QbRM Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak QbK Qaj QgB Qet QjX Qbx Qch Qa1 QQ QaK Qje Qjv Qai QaE Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm Q7L QwX QAa QG Qat QvN QmX Qu9 QlA QCj QtY Qau.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Local Abbreviation S104:=(state 64 HostMemory.HostMemory).
Definition dispatch_ready(byte:N)(pre:S104->word 64->word 64->Prop)(start:S104)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->w2n op=byte ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->pre a ev rec.
Definition YiB2(a:S104)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\YcB bs tx msg fence first a ev.
End Qt3.
Module QMD.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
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
Import Qei Qbe QhN Qjt Qar QT QU Qap QaU QjX QrR QRZ QdV Qyw Qyh QQ QVG QP7 Qfq Qab Qih QpY QJ Qac Qah Qkx QN Qam QLP QY QZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Definition YnE {F}(o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):=
(YH ev/\w2n rec+104<=w2n ev) /\qbb o ev rec x/\
Yg5 x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yet x bs pl rows n bo arr tx log builder msg fence first.
Lemma YiB3 {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r base off:YL1 ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t base off=Yj s base off) \/exists u last,reached body start q u/\mapped u/\YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u base off=Yj s base off/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yh1 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:Yj z base off=Yj s base off).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y1S s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact Safe. }
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YVV body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yg6 o z t ev rec Ft Iz)|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxF s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrO(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YX6 s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZZ s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRS _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(Yg6 o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiB4 {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t ev 112=Yj s ev 112) \/exists u last,reached body start q u/\mapped u/\YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ev 112=Yj s ev 112/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YiB3 body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
Lemma YiB5 {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r base off:YL1 ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->exists u last,reached body start q u/\mapped u/\YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u base off=Yj s base off/\
Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yh1 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Ynd 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdFi(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
assert(Slot:Yj z base off=Yj s base off).
{ apply Mem;left;pose proof(proj2 Safe);lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
assert(Iz:qbb o ev rec z).
{ apply(YfzR s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YxF s u key(strlit "to_address_masked")es).
{ exists vs,(Yi guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrO(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YX6 s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZZ s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRS _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(Yfg5 s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yg6 o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiB6 {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->exists u last,reached body start q u/\mapped u/\YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ev 112=Yj s ev 112/\
Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YiB5 body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
Lemma YiB7 {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N&Ix&LF&LH);split;[exact N|split;[exact(Ypi o x y ev rec E Ix)|split]].
- exact(YdDJ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma YSq {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yl y=Yl x ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply YiB7;[unfold Yy;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.
Lemma YiB8 {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r base off:YL1 ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t base off=Yj s base off) \/exists u last w,reached body start q u/\mapped u/\YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u base off=Yj s base off/\
locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh1 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(YiB7 o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:Yj z base off=Yj s base off).
{ refine(reader_invocation body start(fun u=>Yj u base off=Yj s base off)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(proj1(proj2(YSq o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yi guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeb _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:YxF s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRS _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YSq o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.
Lemma YiB9 {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t ev 112=Yj s ev 112) \/exists u last w,reached body start q u/\mapped u/\YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ev 112=Yj s ev 112/\
locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YiB8 body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
 
End QMD.
Module Q4S.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qmf QaB Qar QY QT QU QC1 Qfa Qcx Qap QjX QrR Qsi QQ QgH Qbl QeI Qgl Qac Qby Qbm QaI QTb QN Qas QaQ QcY QhO QuY Qae Qa3 Qcp QWV Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Theorem YiBA {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first r hp addr ret:w2n rec+104<=w2n ev ->YH ev ->qbb o ev rec s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yau r=20 ->w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->YbZ s bs tx ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t/\Yao t bs pl rows n bo arr tx log builder msg fence first/\YbZ t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
pose proof(Yfzf s t o ev rec r hp addr ret Fr N(YcE s ev rec(proj1(proj1 Ix)))M Ev S168 Row Hp Lim Addr Ix Run)as Q.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:YJX tab(array_order(table_arrays_at r))(YcX(table_arrays_at r))addr hp(Yau r))by(right;rewrite Bytes;exact(conj Hi Fit)).
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YdGI en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
RMen(or_introl eq_refl)S152(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)as(stop&target&_&_&_&_&_&RMfin&_).
pose proof(Ydep en fin bs pl rows n bo arr tx log builder msg fence first(Yx r)addr(n2w 1)rv RMen(YdO s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Q)|split].
- exact(Ycm fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(YdO fin t _ _ FrT Ifn).
Qed.
 
Theorem YiBB {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first r hp addr c ret:w2n rec+104<=w2n ev ->YH ev ->qbb o ev rec s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yau r=20 ->w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->YbZ s bs tx ->evaluate(Yi guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t/\Yao t bs pl rows n bo arr tx log builder msg fence first/\YbZ t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If YJj YY5 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YJj YY5 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
enough(G:qbb o ev rec u/\Yao u bs pl rows n bo arr tx log builder msg fence first/\YbZ u bs tx).
{ destruct G as(G1&G2&G3);split;[exact(Yg6 o u t ev rec EndFrame G1)|split];
[exact(Ycm u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(YdO u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJj eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc5 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YiBA en fin o ev rec bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr(Yg6 o s en ev rec eq_refl Ix)
(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(YdO s en _ _ eq_refl Idx)WCall)as(I1&I2&I3).
split;[exact(Yg6 o fin u ev rec Inner I1)|split];
[exact(Ycm fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(YdO fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Ix(conj RM Idx)).
Qed.
End Q4S.
Module Q1P.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qei Qjt Qpi Qar Qe0 QY QT QU Qnm Qcx QZ Qap QcA Qaj QnW QgB QaU Qbn QMD Q4S QjX QrR QpP Qsi QdV QQ QbS QeF Qab Qai QJ QeI Qgl Qbm Qaa QaI Ql9 QN QkC Qas QG Qcp Qad Qac QGC QVx Qgv Qjh Qfa.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Lemma YiBC {F}(s t o:state 64 F)ev rec stmt fuel r:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap(Bw&Buf)Step Flow.
exact(conj(YMK s t o ev rec stmt fuel r Check M Fr Gap Bw Step Flow)
(proj2(Ysz stmt s t ev rec fuel r Check M Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
Qed.
Lemma YiBD {F}(o s t:state 64 F)ev rec:Yl t=Yl s ->qbb o ev rec s/\Yj s ev 112=Yj o ev 112 ->qbb o ev rec t/\Yj t ev 112=Yj o ev 112.
Proof.
intros Frame(Q&Eq);split;[exact(Yg6 o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiBE {F}(s t o:state 64 F)ev rec stmt fuel r:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->Yj s ev 112=Yj o ev 112 ->qbb o ev rec t/\Yj t ev 112=Yj o ev 112.
Proof.
intros Check M Fr Gap Q Run Flow Ptr.
split;[exact(YiBC s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(Y6F s ev rec Fr Gap(proj1(proj1 Q)))as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(Y1Y stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.
Lemma YiBF {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c:mapped s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxE,s)=(None,t) ->qbb o ev rec t/\Yao t bs pl rows n bo arr tx log builder msg fence first/\
YbZ t bs tx/\locals t=locals s/\Yj t ev 112=Yj s ev 112.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc5 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yi guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YiBB en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr(Yg6 o s en ev rec eq_refl Ix)
(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(YhF s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(YdO s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
assert(Slot:Yj t ev 112=Yj s ev 112).
{ unfold Yj;rewrite(f_equal memory Ft:memory t=memory z).
refine(YgGB en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(YhF s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body _ _).
change(w2n Yz)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(Yg6 o z t ev rec Ft I1)|split;[exact(Ycm z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(YdO z t _ _ Ft I3)|exact(conj Loc Slot)]]].
Qed.
Theorem YiBG input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq Yj7(panLang.Seq YxE(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->reached QG.entry_call start fb h ->YnE h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->qbb h ev rec t/\Yj t ev 112=Yj h ev 112.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiB4 _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiBD h l1 t ev rec F1)].
destruct(YiB6 _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiBD h l2 l1 ev rec F2).
destruct(YiB9 _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiBD h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yeh(effect_function YcH 2)Yj7=true/\
keeps_local(strlit "addr")Yj7=true/\keeps_local(strlit "c")Yj7=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiBE u3 l3 h ev rec Yj7 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiBE u3 u4 h ev rec Yj7 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YqR Yj7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr Yj7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yj7,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(Yj7,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YUK u4 l3 o M4 E5 Good). }
destruct(YiBF u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiBD h last l3 ev rec Ft).
pose proof(Yg6 h u5 en ev rec eq_refl I5)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd6 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Yf5 en bs tx _(YdO u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfzg input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycm u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Kept:Yj z ev 112=Yj en ev 112).
{ refine(Y3i input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Root In)(Ycm u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen _ _ U P Body ltac:(lia));rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YiBE u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(Yg6 h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End Q1P.
Module QRe.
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
Import Qh8 Qjt Qb0 QaJ Qap QaF QbK Qaj Q1P QMD QjX QdV QQ QbS Qbk Qfq Qab Qku Qai QJ Qaa QN QZm QGf QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YRM(a:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first aa ak,Yg5 a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak/\
Yet a bs pl rows n bo arr tx log builder msg fence first.
Lemma YiBH(a:S)ev rec bs pl rows n bo arr tx log builder msg fence first:Yl3 bs pl rows n bo arr tx log builder msg fence first a ->Yaz a ev rec ->Yom a ->YRM a ev rec.
Proof.
intros(e&r&aa&ak&_&_&_&L)St Core.
pose proof L as((E&R&_) &T&_).
pose proof St as((A&B&_) &_).
unfold YF in E,A;rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak.
exact(conj L(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)).
Qed.
Theorem YiBI input ctxt s0 k lower(a u:S)ev rec op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->(op=49 \/op=63) ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YRM a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YA5)by(destruct Which as[->| ->];cbn;tauto).
refine(Yhyv a u ev rec op Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:YnE h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YSq h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct Which as[->| ->].
- exact(proj1(YiBG input ctxt s0 k _ YCF h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia))).
- exact(proj1(YiBG input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia))). }
destruct Final as((Stack&Obs) &Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QRe.
Module QcNa.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qei Qjt Qar Qe0 QT QU Qnm Qan QZ QcA Qaj QnW QgB QaU Qbn Q1P QMD QjX QrR Q7x QdV QQ QbS Qa6 QeF Qab Qai QJ QeI Qgl Qaa QN QkC QG Qad QY.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Theorem YiBJ input ctxt s0 k fb chg T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxE(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->Yeh(effect_function YcH 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->Yak bs tx ->reached QG.entry_call start fb h ->YnE h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->qbb h ev rec t/\Yj t ev 112=Yj h ev 112.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiB4 _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiBD h l1 t ev rec F1)].
destruct(YiB6 _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiBD h l2 l1 ev rec F2).
destruct(YiB9 _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiBD h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiBE u3 l3 h ev rec chg 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiBE u3 u4 h ev rec chg 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YqR chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YUK u4 l3 o M4 E5 Good). }
destruct(YiBF u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiBD h last l3 ev rec Ft).
pose proof(Yg6 h u5 en ev rec eq_refl I5)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd6 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yi3Q input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Fr Gap Ien(Ycm u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YdO u5 en _ _ eq_refl Idx5)Order Kaddr Key Body)as(Iz&Kept).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YiBE u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(Yg6 h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End QcNa.
Module QcNb.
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
Import Qb0 QUU QaJ Qap QbK Qaj Qwo QbEN QRe QMD QjX QcNa QQ QbS Qbk Qab Qai QJ Qaa QN QZm QGf QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiBK input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 59)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YRM a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 59 YA5)by(cbn;tauto).
refine(Yhyv a u ev rec 59 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:YnE h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YSq h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(proj1(YiBJ input ctxt s0 k _ YBz size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D
op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia))). }
destruct Final as((Stack&Obs) &Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QcNb.
Module QpF.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qh8 QbRW Qey Qi8 Qfr BBCopy QkF Qb2 Qdb Qvp Qjd QaJ QcW FrameIterationWork Qba QbZ Qak QaM QcM QcE3 Q0u Qet QRe Qr1 Qbx Qch Qa1 QaK Qje Qjv Qku Qai QaE Qjj Qej Qer QdF QJ QeI Qv5 Qia Qct QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX Qu9 Qt3 QlA QCj QtY QbRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Definition YiBL(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->Yom(dec_clock x).
Lemma YiBM start lower:YiBL start lower ->Yi89 start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Eop))).
Qed.
Lemma YiBN start lower byte:Ymg start lower ->YiBL start lower ->
(byte=49 \/byte=63) ->dispatch_ready byte YRM start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YiBH a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs&tx&B&T&L&I).
exists bs,tx;exact(conj B(conj T(conj(Yxf(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl)
(YdO(dec_clock x)a _ _ eq_refl I)))).
Qed.
End QpF.
Module Qh9.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qh8 QbRW Qey Qi8 Qfr BBCopy QkF Qb2 Qdb Qvp Qjd QaJ QcW FrameIterationWork Qba QbZ Qak QaM QcM QcE3 Q0u Qet QRe QcNb Qr1 Qbx Qch Qa1 QaK Qje Qjv Qku Qai QaE Qjj Qej Qer QdF QJ QeI Qv5 Qia Qct QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX Qu9 Qt3 QpF QlA QCj QtY QbRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Definition YSc(extra:list N)(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(List.In(w2n op)extra \/w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->Yom(dec_clock x).
Lemma YiBO extra start lower:YSc extra start lower ->YiBL start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror Eop)).
Qed.
Lemma YiBP extra start lower byte:Ymg start lower ->YSc extra start lower ->List.In byte extra ->dispatch_ready byte YRM start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YiBH a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs&tx&B&T&L&I).
exists bs,tx;exact(conj B(conj T(conj(Yxf(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl)
(YdO(dec_clock x)a _ _ eq_refl I)))).
Qed.
End Qh9.
Module QcNc.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qjh Qh8 Qei Qjt QbXi QIx QbXh QLP QbHN QbXl Qar Qe0 QY QT QU Qnm Qfa Qb0 Qan Qcx QaJ QZ Qap QaF QcA QbK Qaj QnW QgB QaU Qgv Qbn Q1P QMD QjX QrR Qsi QdV QQ QbS QeF Qab Qku Qai QJ QeI Qgl Qac QTG QUV Qbm Qaa QaI QN QkC Qas QGf QG QaQ Qbq Qad QbHS Q7x QUU Qr1 QwN Qaz Qwo Qa6 Qba6.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Lemma YiBQ {F}(o s t:state 64 F)ev rec msg:Yl t=Yl s ->qbb o ev rec s/\Yj s msg 32=Yj o msg 32 ->qbb o ev rec t/\Yj t msg 32=Yj o msg 32.
Proof.
intros Frame(Q&Eq);split;[exact(Yg6 o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiBR {F}(s t o:state 64 F)ev rec stmt fuel r msg:w2n(msg+n2w 32)%w+8<=scratchStart ->Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->Yj s msg 32=Yj o msg 32 ->qbb o ev rec t/\Yj t msg 32=Yj o msg 32.
Proof.
intros Low Check M Fr Gap Q Run Flow Ptr.
split;[exact(YiBC s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(YUL s ev rec _ Fr Gap(proj1(proj1 Q))Low)as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(Y1Y stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.
Lemma YiBS {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:mapped s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YEe ck,s)=(None,t) ->Yao t bs pl rows n bo arr tx log builder msg fence first ->YfR t tx(YE bs) /\Yfx s t tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr C E Post.
destruct N as(Fr&_).
pose proof LF as((Act&_) & (hp&old&fresh&warm&Lay) & (fl&Rows) &Links).
pose proof Rows as(TA&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(Yc5 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yi guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
split.
{ apply(Yi9 z t _ _ Ft).
refine(Yfgf en z ev bs pl rows n bo arr tx log builder msg fence first _ a(ev+n2w 240)%w c rv Fr(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj2 LF)))
(Yi9 s en _ _ eq_refl(proj1(proj2(proj1 LH))))M Act S168 S152 eq_refl eq_refl Body). }
destruct(YgS2 s t en z _ _ eq_refl Ft(YgS4 en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(Ygw s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybn _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yj s msg 152=Word(Yx item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgRn s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
Theorem YiBT input ctxt s0 k fb T chg(ext:bool)h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxE(panLang.DecCall(if ext then strlit "code" else strlit "a")(YQp ext)(YwP ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->
(Yeh(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->Yak bs tx ->reached QG.entry_call start fb h ->YnE h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->w2n YG<=w2n bs ->qbb h ev rec t/\Yj t msg 32=Yj h msg 32.
Proof.
intros D start Shape Ct(Cc&Ka&Kc)Order Root Bh U P Run Good Low Sponge.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhz6 h msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj(proj1(proj1(proj2(proj2(proj2 Bh)))))Sponge). }
assert(Safe:YL1 ev(msg+n2w 32)%w).
{ pose proof(proj1(proj1 Bh))as(Floor&Top&_);change scratchEnd with 2965299200 in Top.
split;[intro Same;rewrite Same,Yq in Below by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiB3 _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r msg 32 Safe Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiBQ h l1 t ev rec msg F1)].
destruct(YiB5 _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiBQ h l2 l1 ev rec msg F2).
destruct(YiB8 _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiBQ h l3 l2 ev rec msg F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiBR u3 l3 h ev rec chg 2 _ msg Below Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiBR u3 u4 h ev rec chg 2 None msg Below Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YqR chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YUK u4 l3 o M4 E5 Good). }
destruct(YiBF u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&_).
destruct(YiBS u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as(Cache&Slot5&_).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(YwP ext)=Some([(strlit "addr",One)],(YA7 ext,YQp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(YwP ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhT(YwP ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiBQ h last l3 ev rec msg Ft).
pose proof(Yg6 h u5 en ev rec eq_refl I5)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd6 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Yf5 en bs tx _(YdO u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct ext.
{ assert(RmEn:=Ycm u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5).
pose proof(Qaa.Yn _ _ _ _ _ _ Root In)as Visit.
pose proof(YdO u5 en _ _ eq_refl Idx5)as Reads.
pose proof(Yi3R input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
Visit U P ltac:(lia)Sponge Fr Gap Ien RmEn Reads Order Kaddr Key Body)as Iz.
pose proof(proj1(YgWa input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
Visit U P ltac:(lia)Sponge RmEn(Yi9 u5 en _ _ eq_refl Cache)Reads Order Kaddr
ltac:(rewrite Off;change(w2n Yz)with scratchStart;lia)ltac:(rewrite Off;change(dimword 64)with 18446744073709551616;lia)Body))as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YiBR u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(Yg6 h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))). }
pose proof(Yfzg input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycm u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(YgRv input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge _ Kp Kb Kaddr(Ycm u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5))as Records.
pose proof(proj1(proj2 Records))as Kept.
exact(YiBR u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(Yg6 h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
Theorem YiBU input ctxt s0 k lower(a u:S)ev rec op
bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->(op=49 \/op=63 \/op=59) ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first a ->Yom a ->w2n YG<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(e&rr&aa&ak&_&_&_&L)Core Sponge.
pose proof L as((E0&R0&_) &Rm&_).
pose proof St as((A&B&_) &_).
unfold YF in E0,A;rewrite A in E0;injection E0 as<-;rewrite B in R0;injection R0 as<-.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhz6 a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YA5)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(YUL a ev rec _ Fr Gap St Below)as(_&Hand&_).
pose proof(YcE a ev rec St)as Floor0.
refine(YVP YA a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:YnE h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YSq h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yj t msg 32=Yj h msg 32).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof Rm as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Ch:Yeh(effect_function YcH 2)Yj7=true/\
keeps_local(strlit "addr")Yj7=true/\keeps_local(strlit "c")Yj7=true)by(vm_compute;repeat split;reflexivity).
destruct Which as[->|[->| ->]].
- exact(YiBT input ctxt s0 k _ YCF Yj7 false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- exact(YiBT input ctxt s0 k _ hash_tail Yj7 false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YiBT input ctxt s0 k _ size_tail YBz true h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodesize_shape Ct(conj Cc(conj Ka Kc))Order Site Bh U P Body Good ltac:(lia)Sponge). }
destruct Final as(((Stack&Obs) &Buf) &Slot).
refine(YXw t ev rec _ _ Below Stack _).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
exact Slot.
Qed.
End QcNc.
Module QcNd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QZI Q8z Qo3 Qe0 QT Qnj Qap QbK QbNM QaU Qbn Q1P QjX QrR QQ Qab Qao QJ Qbu Qah QN QkC Qam QY QZ QcNc QLP Qac Qei QeF.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
 
Definition YiBV(ev msg ptr:word 64)off:=
(ptr=ev/\off=112) \/ (ptr=msg/\off=32/\w2n(msg+n2w 32)%w+8<=scratchStart).
Lemma YiBW ev msg ptr off:YH ev ->YiBV ev msg ptr off ->YL1 ev(ptr+n2w off)%w.
Proof.
intros(Floor&Top&_)Which;change scratchEnd with 2965299200 in Top.
assert(E:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Which as[(-> & ->)|(-> & -> &Low)].
- split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !E in Same by lia|rewrite E by lia];lia.
- split;[intro Same;rewrite Same,E in Low by lia|];lia.
Qed.
Lemma YiBX {F}(o s t:state 64 F)ev rec ptr off:Yl t=Yl s ->qbb o ev rec s/\Yj s ptr off=Yj o ptr off ->qbb o ev rec t/\Yj t ptr off=Yj o ptr off.
Proof.
intros Frame(Q&Eq);split;[exact(Yg6 o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiBY {F}(s t o:state 64 F)ev rec stmt fuel r msg ptr off:YiBV ev msg ptr off ->Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->Yj s ptr off=Yj o ptr off ->qbb o ev rec t/\Yj t ptr off=Yj o ptr off.
Proof.
intros[(-> & ->)|(-> & -> &Low)].
- exact(YiBE s t o ev rec stmt fuel r).
- exact(YiBR s t o ev rec stmt fuel r msg Low).
Qed.
End QcNd.
Module QcNe.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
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
Import Qei Qbe Qjt QbHT Qar QU QaU QMD QjX QrR QRZ Qyw QQ QP7 Qfq Qab QpY QJ Qac Qah QN Q1P QLP QY Qap QZ QcNd.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Lemma YiBZ {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r ptr ofs:YiBV ev msg ptr ofs ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t ptr ofs=Yj s ptr ofs) \/exists u last w,reached body start q u/\mapped u/\YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ptr ofs=Yj s ptr ofs/\locals u=locals s|+ (key,w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yh1 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:Yj z ptr ofs=Yj s ptr ofs).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y1S s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(YiBW ev msg ptr ofs Fr Watch). }
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YVV body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yg6 o z t ev rec Ft Iz)|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxF s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrO(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YX6 s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZZ s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YRS _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj eq_refl(conj Tail Ft)))]]].
exact(conj N(conj(Yg6 o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiBa {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh f es q r ptr ofs:YiBV ev msg ptr ofs ->arithmetic_reader 5 f=true ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t ptr ofs=Yj s ptr ofs) \/exists u last w,reached body start q u/\mapped u/\YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ptr ofs=Yj s ptr ofs/\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(Yh1 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=fun y:state 64 F=>YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b y/\Yj y ptr ofs=Yj s ptr ofs).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx(B&P);split;[exact(YiB7 o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx B)|unfold Yj;rewrite(f_equal(@fst _ _)Ex:memory y=memory x);exact P]).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Bs eq_refl)Entry Body Fl0)as(Qz&Slot).
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
- right;exists(set_var key v(set_locals(locals s)z)),last,v.
exact(conj Next(conj(path_mapped _ _ _ _ Mst Next)(conj(YSq o z(set_var key v(set_locals(locals s)z))ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)(conj Slot(conj eq_refl(conj Tail Ft)))))).
- left;split;[exact(Yg6 o z t ev rec Ft(proj1(proj2 Qz)))|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot].
Qed.
Theorem YiBb {F}(h t:state 64 F)q r ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ptr ofs:YiBV ev msg ptr ofs ->mapped h ->YnE h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(copy_bindings q,h)=(r,t) ->Yaf r ->
(qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\YnE h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ptr ofs=Yj h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Ms Bh Run Good.
pose proof(YiBW ev msg ptr ofs(proj1(proj1 Bh))Watch)as Safe.
set(Post:=fun t:state 64 F=> (qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\YnE h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ptr ofs=Yj h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[Done|(u&last&c&A&M&I&Ptr&D&C&E&Eq)].
- left;exact(YiBX h x y ev rec ptr ofs Frame Done).
- right;exists u,last,c;exact(conj A(conj M(conj I(conj Ptr(conj D(conj C(conj E(eq_trans Frame Eq)))))))). }
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YiBZ _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S0 Bh Run Good)as[Done|(u1&l1&v1&S1&M1&B1&P1&L1&R1&F1)];[left;exact Done|].
apply(Back _ _ F1).
destruct(YiB5 _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&P2&A2&_&R2&F2).
apply(Back _ _ F2).
rewrite P1 in P2.
destruct(YiBZ _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S2 B2 R2 Good)as[Done|(u3&l3&v3&S3&M3&B3&P3&L3&R3&F3)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P2))|].
apply(Back _ _ F3).
rewrite P2 in P3.
destruct(YiBZ _ h u3 l3 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S3 B3 R3 Good)as[Done|(u4&l4&v4&S4&M4&B4&P4&L4&R4&F4)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P3))|].
apply(Back _ _ F4).
rewrite P3 in P4.
destruct(YiBZ _ h u4 l4 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S4 B4 R4 Good)as[Done|(u5&l5&v5&S5&M5&B5&P5&L5&R5&F5)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P4))|].
apply(Back _ _ F5).
rewrite P4 in P5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YiBa _ h u5 l5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r ptr ofs Watch Ar6 Ms S5 B5 R5 Good)as[Done|(u6&l6&v6&S6&M6&B6&P6&L6&R6&F6)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P5))|].
apply(Back _ _ F6).
rewrite P5 in P6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YiBa _ h u6 l6 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r ptr ofs Watch Ar7 Ms S6 B6 R6 Good)as[Done|(u7&l7&v7&S7&M7&B7&P7&L7&R7&F7)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P6))|].
apply(Back _ _ F7).
rewrite P6 in P7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YiBa _ h u7 l7 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r ptr ofs Watch Ar8 Ms S7 B7 R7 Good)as[Done|(u8&l8&v8&S8&M8&B8&P8&L8&R8&F8)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P7))|].
apply(Back _ _ F8).
rewrite P7 in P8.
destruct(YiB8 _ h u8 l8 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S8 B8 R8 Good)as[Done|(u9&l9&v9&S9&M9&B9&P9&L9&R9&F9)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P8))|].
apply(Back _ _ F9).
rewrite P8 in P9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YiBa _ h u9 l9 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r ptr ofs Watch Ar10 Ms S9 B9 R9 Good)as[Done|(u10&l10&v10&S10&M10&B10&P10&L10&R10&F10)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P9))|].
apply(Back _ _ F10).
rewrite P9 in P10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact B10|split;[exact P10|]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QcNe.
Module QcNf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbHN Qar QY QT Qpg QU Qcx QZ QbK QMD Q4S QrR QdV Qyh QQ QeI Qgl Qah Qbm Ql9 QN QkC Qas Qcp Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Lemma YiBc {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:Y8 s ->mapped s ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YEe ck,s)=(None,t) ->locals t=locals s/\Y8 t/\(forall i,i<280 ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev) /\exists aa ak,YnE o ev rec bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N&Ix&LF&LH).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Setup:YfV s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(YeX s ev rec(proj1(proj1 Ix)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp&top&_&_&_&_&_&_&_&T&Fp&_&Le&_).
rewrite T in Top;injection Top as<-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc5 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yi guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(YiBB en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr(Yg6 o s en ev rec eq_refl Ix)
(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(YhF s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(YdO s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact Loc|].
pose proof(Yg6 o z t ev rec Ft I1)as Jt.
pose proof(YnU s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(YfgS en z ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w c rv Fr M Se(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl)Hi Fit eq_refl eq_refl Body)as(Sz&High&Buf&Hz).
split;[exact(proj1(YnU z t ev rec ev bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)Sz))|].
split.
{ intros i Small;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;lia. }
split;[intros b0;exact(proj2 Jt)|].
destruct Sz as(_&_&St&_&aa&ak&Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(Yik z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft(conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz(f_equal(@Yy _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)).
Qed.
End QcNf.
Module QcNg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QZI QbHN Qar Qe0 QY QU Qav QcA Qaj QnW QaU Qbn Q1P QMD QjX QcNe QcNf QrR QdV QQ QbS QeF Qab Qai QJ Qac Qbm Qaa QN QG Qau QcNd QcNc.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YiBd input ctxt s0 k q h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ptr ofs:YiBV ev msg ptr ofs ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->YnE h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
(qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/YzX(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Y8 u/\
YnE h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak u/\
Yj u ptr ofs=Yj h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros Watch D start Root Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YiBb h t _ r ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch Ms Bh Run0 Good)as[Done|(u3&l3&c&S3&M3&B3&Ptr3&A3&C3&R3&F3)];[left;exact Done|].
assert(Ch:Yeh(effect_function YcH 2)Yfe=true/\
keeps_local(strlit "addr")Yfe=true/\keeps_local(strlit "acc")Yfe=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;exact(YiBX h l3 t ev rec ptr ofs F3(YiBY u3 l3 h ev rec Yfe 2 _ msg ptr ofs Watch Cc M3 Fr Gap I3 E Lf Ptr3)). }
destruct(YiBY u3 u4 h ev rec Yfe 2 None msg ptr ofs Watch Cc M3 Fr Gap I3 E Logic.I Ptr3)as(I4&Ptr4).
pose proof(YqR Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YfhA u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGV u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YiBc u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
right;split.
{ destruct(Yc5 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGV,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Keep:Yj u5 ptr ofs=Yj u4 ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> &_)].
- exact(High5 112 ltac:(lia)).
- exact(proj1(proj2(YiBS u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5))). }
exists u5,l3,aa,ak;exact(conj S5(conj M5(conj Arena5(conj B5(conj(eq_trans Keep Ptr4)(conj A5(conj R5 F3))))))).
Qed.
End QcNg.
Module QcNh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QY Qh7 QZ QbK Qye QMD QpP QdE Qk9 QQ Qi2 QJ QN Qdv QG Qau QcNd.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Lemma YiBe {F}(start x t o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ptr ofs:YiBV ev msg ptr ofs ->let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yh ->reached QG.entry_call start site x ->mapped x ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args Yda ls rt ->evaluate(Yda,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->YnE o ev rec bs pl rows n bo arr tx log builder msg fence first a b t/\
Yad t ev/\Y8 t/\Yj t ptr ofs=Yj x ptr ofs.
Proof.
intros Watch site Cs Root M(N& (Xx&Bf0) & (_&Links) &Handles)Bf Ba Enter Body.
destruct N as(Fe&Gap);pose proof(conj Fe Gap)as N.
destruct(YFA start x t o site ev rec args Yda ls rt _ Cs Root(conj eq_refl eq_refl)M Fe Gap(conj Xx(conj Bf Ba))Enter Body Logic.I)as(Xt&Bt&At).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
split.
2:{ split;[exact Bt|split;[exact At|]].
destruct Watch as[(-> & ->)|(-> & -> &Below)];[|exact(Low _ Below)].
unfold Yj;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(conj Xt Bt)|]].
- split;[split;[exact(proj1 Sz)|]|exact(YSu x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(YyR x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold Yj;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcNh.
Module QcNi.
Import asm.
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
Import Qjh QwN Qjt Qar QT QU QbHP QbHQ Qan Qaj QgB QjX QrR Qr1 QQ QbS Qa6 Qbk Qab Qai QJ QeI Qgl Qaa QajA QaI QN QkC QG Qaz Qam Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Import alignment.
Theorem YiBf input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YfR ex tx(YE bs) ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Gap Ix RM C Idx Order Addr High Fit Run addr Above.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Yg6 o ex en ev rec eq_refl Ix)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target)by(left;exact(conj High Fit)).
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y3i input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(Yfgb input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi9 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yao en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Ydds en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yz)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End QcNi.
Module QcNj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QZI QbSJ Qar QY QT QU Qnm Qh7 Qan QZ Qaj QaU QMD QjX QcNg QcNh QrR QcNi Q7x QQ QbS Qa6 Qab Qai QJ Qac Qah Qbm Qaa QN QG Qd3 Qam Qau Qad QcNd Qba6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YiBg input ctxt s0 k h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ptr ofs:YiBV ev msg ptr ofs ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yi guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->Yak bs tx ->YnE h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
(qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/YzX fb h ev(strlit "warm_after_charge") /\YzX fb h ev(strlit "ext_code_of") /\
(exists u last,reached fb h Yz2 u/\mapped u/\qbb h ev rec u/\Yj u ptr ofs=Yj h ptr ofs/\
evaluate(Yz2,u)=(r,last) /\Yl t=Yl last).
Proof.
intros Watch D start fb Root Order Bh Sponge U P Run Good Low.
pose proof Bh as(N&_).
destruct N as(Fr&Gap).
destruct(YiBd input ctxt s0 k YxI h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch
D Root Bh U P Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Ba&Bx&Ptrx&Addr&Rx&F)].
{ left;exact Done. }
unfold YxI in S,Rx.
destruct(YkV _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y9A x last o M E Good). }
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBL x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc5 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(YiBe start x y h ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ptr ofs Watch
C Hit M Bx(proj2(proj1(proj2 Bx)))Ba Ent Eval)as(By&Bfy&Bay&Ptry).
pose proof(YSq h y u5 ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaK in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh1 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YSq h u5 en ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&Ien&_& (RMen&Cache&Idx) &_).
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Yn _ _ _ _ _ _ Root In)as HitCode.
destruct(Yi3Q input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia)Sponge Fr Gap Ien RMen Idx Order Kaddr(or_introl(conj Hi Fit))Body)as(Iz&Upper).
assert(Ptrz:Yj z ptr ofs=Yj en ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> &_)];[exact Upper|].
exact(proj1(YgWa input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _
D HitCode U P ltac:(lia)Sponge RMen Cache Idx Order Kaddr Hi Fit Body)). }
pose proof(YiBf input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia)Sponge Gap Ien RMen Cache Idx Order Kaddr Hi Fit Body)as Cells.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yi guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply Cells.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
assert(Ptr5:Yj u5 ptr ofs=Yj h ptr ofs).
{ unfold Yj;rewrite(f_equal memory Frame:memory u5=memory y);exact(eq_trans Ptry Ptrx). }
exists u,fin;exact(conj Next(conj(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)
(conj(Yg6 h z u ev rec eq_refl Iz)(conj(eq_trans Ptrz Ptr5)(conj Tail(eq_trans F Ft)))))).
Qed.
End QcNj.
Module QcNk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QZI Q8z Qo3 Qe0 QT Qnj Qap QbK QbNM QaU Qbn Q1P QjX QrR QQ Qab Qao QJ Qbu Qah QN QkC Qam QY QZ QcNd.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Lemma YiBh {F}(x z h:state 64 F)ev rec args p ls rt r msg ptr ofs:YiBV ev msg ptr ofs ->panSem.code x=Yh ->YH ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->qbb h ev rec z/\Yj z ptr ofs=Yj x ptr ofs.
Proof.
intros Watch Cy Fr Gap(Bank&Buf)Span En Body Flow.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yh(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yi guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ykm _(YjV 6)(Yi guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPt x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(YeX x ev rec(proj1 Bank))as(sp&Top&_&Bound).
destruct(proj1(proj1 Bank))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
split.
2:{ unfold Yj;apply W;destruct Watch as[(-> & ->)|(-> & -> &Low)];[right|left;lia].
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YCh h x z ev rec Fr Gap _ _ Bank Buf).
- intros k _;rewrite G;reflexivity.
- intros addr A;apply W;right;lia.
Qed.
Lemma YiBi {F}(x z h:state 64 F)ev rec r msg ptr ofs:YiBV ev msg ptr ofs ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->Yj x ptr ofs=Yj h ptr ofs ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(Yz2,x)=(r,z) ->Yaf r ->qbb h ev rec z/\Yj z ptr ofs=Yj h ptr ofs.
Proof.
intros Watch M Fr Gap B Ptr0 Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun y:state 64 F=>qbb h ev rec y/\Yj y ptr ofs=Yj h ptr ofs).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t)by(intros s t E _ _(H&Ptr);split;[exact(Ypi h s t ev rec E H)|unfold Yj;rewrite(f_equal(@fst _ _)E:memory t=memory s);exact Ptr]).
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcF copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Ptr)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YiBh u y h ev rec args p ls rt o msg ptr ofs Watch(proj1(path_mapped _ _ _ _ M At))Fr Gap I(Span site args u At Here(proj2 I))Entry Body Flow)as(Q&Eq);exact(conj Q(eq_trans Eq Ptr)). }
pose proof(Yux copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkV _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)(conj B Ptr0)E Lf).
- destruct(Guard _ _(reached_root _ _)(conj B Ptr0)E Logic.I)as(Q&Ptr).
exact(YiBY y z h ev rec copy_pc 3 r msg ptr ofs Watch ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)Fr Gap Q R Lf Ptr).
Qed.
End QcNk.
Module QcNl.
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
Import BBCopy QbSO QbSP Qb0 QaJ Qap QbK Qaj Qwo QbEN QRe QMD QjX QcNj QcNk QrR QQ QbS Qbk Qab Qai QJ Qaa QN QZm QGf QG.
Import QT Q1P QY QaU QUV QVx Qfa Qac Qd2 Qan QcNd Qh8 Qku QTG QdV Qfq QaF.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiBj input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yd9 a ->Yg5 a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ->Yet a bs pl rows n bo arr tx log builder msg fence first ->YiBV ev msg ptr ofs ->qbb a ev rec u/\Yj u ptr ofs=Yj a ptr ofs.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready L LH Watch.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 60 YA5)by(cbn;tauto).
assert(Handler:forall h t r,reached YA a(Yi(Yt7 60))h ->Yl h=Yl a ->evaluate(Yi(Yt7 60),h)=(r,t) ->Yaf r ->qbb a ev rec t/\Yj t ptr ofs=Yj a ptr ofs).
{ intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Bh:YnE h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YSq h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct(YiBg input ctxt s0 k h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs Watch
D Site Order Bh Floor U P Body Good ltac:(lia))as[Done|(Warm&Code&x&last&Visit&Mx&Ix&Ptr&Tail&Frame)].
- exact Done.
- apply(YiBX h last t ev rec ptr ofs Frame).
destruct(YiBi x last h ev rec r msg ptr ofs Watch Mx Fr Gap Ix Ptr(Y66 a ev rec M Fr Gap St Pb Ready h E(Y8E h ev(proj1 Mh)Warm Code)x Visit)Tail Good)as(Q&Slot);exact(conj Q Slot). }
destruct Final as(((Stack&Obs) &Buf) &Slot);split.
2:{ unfold Yj;rewrite<-(f_equal memory E:memory h=memory a);exact Slot. }
refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
}
split.
- refine(Yhyv a u ev rec 60 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good;exact(proj1(Handler h t r At E Body Good)).
- assert(Hand:YeF ev rec(ptr+n2w ofs)%w).
{ destruct Watch as[(-> & ->)|(-> & -> &Lo)].
- exact(proj1(proj2(Y6F a ev rec Fr Gap St))).
- exact(proj1(proj2(YUL a ev rec _ Fr Gap St Lo))). }
refine(YVP YA a a u ev rec 60 _ Byte(reached_root _ _)Fetch M Fr Gap(YcE a ev rec St)Hand _ Run).
intros h t r At E Body Good.
destruct(Handler h t r At E Body Good)as(((Stack&Obs) &Buf) &Slot).
unfold Yj in Slot;rewrite<-Slot.
destruct Watch as[(-> & ->)|(-> & -> &Lo)].
+exact(proj2(proj2(Y6F t ev rec Fr Gap Stack))).
+exact(YXw t ev rec _ _ Lo Stack eq_refl).
Qed.
Theorem YiBk input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yd9 a ->YRM a ev rec ->qbb a ev rec u/\Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
exact(YiBj input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ev 112
D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_introl(conj eq_refl eq_refl))).
Qed.
Theorem YiBl input ctxt s0 k lower(a u:S)ev rec
bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->Yd9 a ->eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first a ->Yom a ->w2n YG<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Ready Fetch Run Low St Pb Fr Gap(e&rr&aa&ak&_&_&_&L)Core Sponge.
pose proof L as((E0&R0&_) &Rm&_).
pose proof St as((A&B&_) &_).
unfold YF in E0,A;rewrite A in E0;injection E0 as<-;rewrite B in R0;injection R0 as<-.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhz6 a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
exact(proj2(YiBj input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak msg 32
D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_intror(conj eq_refl(conj eq_refl Below))))).
Qed.
Theorem YiBm input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yd9 a ->YRM a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready Head.
exact(proj1(YiBk input ctxt s0 k lower a u ev rec D U P Root Fetch Run Low St Pb Fr Gap Ready Head)).
Qed.
End QcNl.
Module QcNm.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qey Qfr QkF Qb2 Qvp Qjd Qet QcJv Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX Qu9 Qt3 Qh9 QlA QCj QtY.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
End QcNm.
Module QcNn.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qh8 QbRW Qey Qi8 Qfr QkF Qb2 Qvp Qjd QaF QaM QcM QcE3 Q0u Qet QcKL QcJv QdE Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN QZK Qwm QcG3 QwX QG QvN QmX Qu9 Qt3 Qh9 QcNm QlA QCj QtY QbRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
End QcNn.
Module QcNo.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qey Qfr QkF Qb2 Qvp Qjd QcKM Qet QcJv Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX Qu9 Qt3 Qh9 QcNn QlA QCj QtY.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
End QcNo.
Module QcNp.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qey Qfr QkF Qb2 Qvp Qjd QcKM Qet QcJv Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX Qu9 Qt3 Qh9 QcNn QlA QCj QtY QuH QcNo.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
End QcNp.
Module QcNq.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qey BBCall QbRS Qfr BBCopy QtP Qqm QkF Qb2 Qdb Qvp Qjd QbRM QuH QaJ QcW FrameIterationWork Qba QbZ Qak QcE3 Q0u Qet QcNl QcJv Qbx Qch Qa1 QaK Qje Qjv Qai QaE Qjj Qej Qer QdF QJ Qv5 Qia Qct QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX Qu9 Qt3 Qh9 QcNp QlA QCj QtY QbRX Qau.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
End QcNq.
Module QcNr.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QeZ Qey BBCall QbRS Qfr BBCopy QtP QkF Qb2 Qdb Qvp Qjd QbRM QuH QaJ QcW FrameIterationWork Qba QbZ Qak Qet QcJv Qbx Qch Qa1 QaK Qje Qjv Qai QaE Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QAa QG Qat QvN QmX Qu9 Qt3 Qh9 QcNq QlA QCj QtY Qau.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
End QcNr.
Module Qi4.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QeZ Qey BBCall QbRS Qfr BBCopy QtP QkF Qb2 Qdb Qvp Qjd QbRM QuH QaJ QcW FrameIterationWork Qba QbZ Qak Qet QcJv Qbx Qch Qa1 QaK Qje Qjv Qai QaE Qjj Qej Qer QdF Qv5 Qia Qct Qwm QwX QAa QG Qat QvN QmX Qu9 Qt3 Qh9 QcNq QlA QCj QtY Qau.
Import Qab QQ Qaj QN QJ QcNr QcL4 QbNt Qqm Qac Qb0 Qap.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Definition YiBn(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBV a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBm a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBq a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y8(dec_clock x) ->List.In(w2n op)(YiAv++Ym5) ->~Yd9(dec_clock x) ->YbS start y.
Definition YiBo(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=Yd9 s ->exists l,YMl(Yl s)ev rec l.
End Qi4.
Module QcNs.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QeZ Qey BBCall QbRS Qfr BBCopy QtP QkF Qb2 Qdb Qvp Qjd QbRM QuH QaJ QcW FrameIterationWork Qba QbZ Qak Qet QcJv Qbx Qch Qa1 QaK Qje Qjv Qai QaE Qjj Qej Qer QdF Qv5 Qia Qct Qwm QwX QAa QG Qat QvN QmX Qu9 Qt3 Qh9 QcNq QlA QCj QtY Qau.
Import Qab QQ Qaj QN QJ QcNr QcL4 QbNt Qqm Qac Qb0 Qap Qi4 QjB.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
End QcNs.
Module QcNt.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QeZ Qey BBCall QbRS Qfr BBCopy QtP QkF Qb2 Qdb Qvp Qjd QbRM QuH QaJ QcW FrameIterationWork Qba QbZ Qak Qet QcJv Qbx Qch Qa1 QaK Qje Qjv Qai QaE Qjj Qej Qer QdF Qv5 Qia Qct Qwm QwX QAa QG Qat QvN QmX Qu9 Qt3 Qh9 QcNq QlA QCj QtY Qau.
Import Qab QQ Qaj QN QJ QcNr QcL4 QbNt Qqm Qac Qb0 Qap Qi4 QjB QcNs QcK1.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
End QcNt.
Module QcNu.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QeZ Qh8 QbRW Qey Qfr QkF Qb2 Qvp Qjd QuH QaF QaM QcM QcE3 Q0u Qet QjB QcJv Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN QZK Qwm QcG3 QwX QG Qqu QvN QmX Qu9 Qt3 Qh9 QcNr Qi4 QcNt QlA QCj QtY QbRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
End QcNu.
Module Quj.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QeZ Qey BBCall QbRS Qfr BBCopy QtP QkF Qb2 Qdb Qvp Qjd QbRM QuH QaJ QcW FrameIterationWork Qba QbZ Qak Qet QcJv Qbx Qch Qa1 QaK Qje Qjv Qai QaE Qjj Qej Qer QdF Qv5 Qia Qct Qwm QwX QAa QG Qat QvN QmX Qu9 Qt3 Qh9 QcNq QlA QCj QtY Qau.
Import Qab QQ Qaj QN QJ QcNr QcL4 QbNt Qqm Qac Qb0 Qap Qi4 QjB QcNs QcK1 QcNZ QcNY.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Import QcNu Qqu QbK Qta QbV QbO QjX Qav Qqm.
Definition YiBp(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBV a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBm a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBq a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y8(dec_clock x) ->List.In(w2n op)Yn2 ->forall ev rec tail root stack,YaM x ev rec tail ->Yaz a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->qbb a ev rec u \/YUX start a a u ev rec tail lower/\YiAs a u(w2n op).
End Quj.
Module QcNv.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK QcNZ QcNY.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import Qey BBCall QbRS Qfr BBCopy QtP QkF Qb2 Qdb Qvp Qjd QbRM QuH QaJ QcW FrameIterationWork Qba QbZ Qak Qet QcJv Qbx Qch Qa1 QaK Qje Qjv Qai QaE Qjj Qej Qer QdF Qv5 Qia Qct Qwm QwX QAa QG Qat QvN QmX Qu9 Qt3 Qh9 QcNq QlA QCj QtY Qau.
Import Qab QQ Qaj QN QJ QcNr QcL4 QbNt Qac Qb0 Qap Qi4 QjB QcNs QcK1 QeZ QbK Quj Qta QbV QbO QjX Qav Qqm Qzh QcNS QbS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiBq(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBV a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBm a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBq a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y8(dec_clock x) ->List.In(w2n op)[240;241;242;245] ->forall ev rec tail root stack,YaM x ev rec tail ->Yaz a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->qbb a ev rec u \/YUX start a a u ev rec tail lower/\YiAs a u(w2n op).
End QcNv.
Module QcNw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QhN QblG Qbvt QJb QyR QY QT Qot Qcx QZ Qap QbU Qqv QpP Qyw QQ QjI Qfb QeF Qab QDM Qao Qbu Qah Qby Qkx Qk7 Qzh QN Qam Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Entry:=(rjbL o ev rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yiw x ev).
Lemma entry_transfer:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof. intros x z E _ _;exact(rjbL_data o x z ev rec E). Qed.
Theorem YiBr(e:state 64 F)stmt bnd extra special suffix:Yj9 special(effect_function bnd 5)suffix=true ->
(forall f,bnd f=true ->YwA f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e ->
(forall site f args,bnd f=true ->(Ydx Yh4 f=true \/extra f=true) ->YN site f args ->YcF stmt e Inv site f args) ->
(forall q,special q=true ->YpH q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yd0 stmt e Inv q) ->Yd0 stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(YZv x z ev Fits);intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
refine(YAp _ e Inv T0 _(Yo1 _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Fits).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(conj Ix Fits)as Full.
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold YwA in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split.
2:{ subst f;apply(YZv x z ev Fits);intros i I;unfold Yj.
apply(YeT4 x z args p ls rt r0 ev(proj1 Mx)Ev Enter Body Fl);intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
subst f;split.
*exact(Ykf _ e o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YvA _ e ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
2:{ subst f;exact(YgwE x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
subst f;split.
*exact(Ykf _ e o ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YvA _ e ev rec M Fr site _ args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(YZv x z ev Fits);intros i I;unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(YpH q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix&Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split;[exact(Yfyz x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl)|].
exact(YhH1 ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj1 Ix))))Body Fl Fits).
Qed.
Theorem YiBs(e y:state 64 F)stmt bnd extra special:
(exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix/\
Yj9 special(effect_function bnd 5)suffix=true) ->
(forall f,bnd f=true ->YwA f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e ->
(forall site f args,bnd f=true ->(Ydx Yh4 f=true \/extra f=true) ->YN site f args ->YcF stmt e Inv site f args) ->
(forall q,special q=true ->YpH q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yd0 stmt e Inv q) ->Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros(key&sh&es&tail& -> &Check)Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
pose proof(proj1(proj1 Seed))as St.
refine(YgwF e y key sh es tail ev rec Entry M Fr St entry_transfer _(YiBr e stmt bnd extra special tail Check Class M Writers Special)Seed Run).
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx&Ox) &Bf&Ga).
split.
- exact(Ykf _ e o ev rec stmt(strlit "stack_pop")es M Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(YvA _ e ev rec M Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.
Theorem YiBt(e y:state 64 F)f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydx Yh4 f=true ->YN site f args ->YcF(YdM(Yi f0))e Inv site f args) ->Entry e ->evaluate(YdM(Yi f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(YiBs e y _ YwA(fun _=>false)YpH _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _[W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End QcNw.
Module QcNx.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QblG Qbvu QbDL Qpi QY QT QU Qkh QbRM QbRL Qj2 Qb0 QaJ Qap QbU QbK QEr Q8y QjX QpP QcNw QaN QQ QjI Qbk Qab Qpa QbES Qao QJ Qbu Qac Qah Qk7 Qzh Qil Qaa QN QG Qd3 Qau QcNU QcNP.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Theorem YiBu(start e t:S)f0 ev rec ret:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yh ->reached QG.entry_call start(Yi f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args) ->
(forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(fun x=>rjbL e ev rec x/\Yiw x ev)site f args) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi f0,e)=(Some(panSem.Return ret),t) ->exists en mid flag,reached(Yi f0)e(Yi guestFn_generic_call)en/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Ymd en/\
rjbL e ev rec en/\Yiw en ev/\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(flag<>ValWord(n2w 1) ->YdA e t ev rec/\Yad t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Rooms Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(YkC(Yi f0))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target Yhd[] (Yi f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f0)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfSq op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Fit:rjbL e ev rec pre/\Yiw pre ev).
{ refine(YiBt e ev rec Fe Gap e pre f0 Kind M _ Ie Pre).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YFA start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhH6 start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
destruct Fit as(Ipre&Fpre).
assert(Fen:Yiw en ev).
{ apply(YZv pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst Data:memory pre=memory en). }
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact Fen|split;[exact One|]]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen&Oen) &Ben&_).
destruct(Yfyx en mid ev rec flag Men Fe Gap Sen Call Rej)as(_&Bm).
assert(Im:YdA e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:YdA e post ev rec).
{ apply(Yrp e mid post ev rec);[|exact Im].
unfold Yy;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(YMK post fin e ev rec QEr.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(YfSo en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_&Bmid).
assert(Bpost:YiQ post ev rec).
{ apply(YsA mid post ev rec);[|exact Bmid].
unfold Yy;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(Ysz QEr.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yy t=Yy fin)by(unfold Yy;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),(f_equal(@globals 64 _)End:globals t=globals fin);reflexivity).
split;[exact(Yrp e fin t ev rec Et Ifin)|exact(proj2(YsA fin t ev rec Et Bfin))].
Qed.
Definition YiBv {F}(s z:state 64 F)ev rec:=exists en mid,reached YA s(Yi guestFn_generic_call)en/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Ymd en/\quiet_path s en/\YiAY s en ev/\qbb s ev rec en/\Yiw en ev/\Yy z=Yy mid.
Theorem YiBw(start s t:S)ev rec op:
(op=244 \/op=250) ->panSem.code start=Yh ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA s(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ s(n2w op)) ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args) ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA s(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ s(n2w op)) ->
(forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(fun x=>rjbL e ev rec x/\Yiw x ev)site f args)) ->evaluate(YA,s)=(None,t) ->
(YdA s t ev rec/\Yad t ev) \/(exists z,YiBv s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Op Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Call.
pose proof(YiN YA s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ s(n2w op))=Yh)by exact(proj1 M).
apply(YgBT s t ev rec(n2w op)(fun z=>YiBv s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
destruct(YgBU op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yl h=Yl(YaZ s(n2w op)) ->Yy h=Yy s/\mapped h/\Yaz h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yep s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold Y8,YaK in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YetB _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiBu start h t' f0 ev rec value Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)(RR h f0 Kind AtH AtG En)Sh Bh Ah HRun)as(en&mid&flag&Inner&CallG&Qg&Ien&Fits&One&Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;exists rv;split;[reflexivity|].
rewrite F1 in CallG.
exists en,mid;split;[exact(Yn _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Qg|split]].
{ exists f0,h;exact(conj Kind(conj AtH Inner)). }
split.
{ exact(YiAZ op _ s h t' en ev value Op Fb Mh Fe(proj1(proj1 Sx))MGh HRun Inner). }
split.
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yy HostMemory.HostMemory)(eq_trans HEnd(One F1)))].
+left.
destruct(Rej F1)as((St&Ot) &Pt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yep t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfZJ _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfz6 start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yep t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(YsA t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcNx.
Module QcNy.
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
Import QT QEB Qnm QcLX QaJ Qap Qbp Qaj Q88 QQY QpP Qsi QQ Qab Qai QcLY Qao QJ Qbu Qaa QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yi guestFn_ext_code_of).
Lemma YiBx input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3X(set_locals ls(dec_clock x))) ->YcF(before_mark mark body)e(has_room o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At(Ix&Fits)Enter Body Fl.
split;[exact(Yi3a input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(Ysb a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Qaa.Yn _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yh)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4S en z ev Fe Fits(Yi4R input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(YhT(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4U input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body Fits).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3U en z ex C Body).
Qed.
End QcNy.
Module QcNz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb5 QT Qpg Qkh Q8d QPi Qb0 QaJ Qap QbU QAU Qrs QQ QbS QjI Qai QcLY Qao QJ Qbu Qac Qah QcNy Qk7 Qaa QN QG QEs QPe QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiBy input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yid op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(YdM(Yi f0))e(Yog op)z ->YrM(Yog op)z P) ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcF(YdM(Yi f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQV f W Ne Nw)as Kind.
refine(YiBx input ctxt s0 k lower a u e e ev rec Yhd _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6c input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcNz.
Module QcO0.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QKJ QaB QY QT QU QC1 Qcx Qap QaU QjX QrR Qsi QQ Qbk Qab Qbl QcLY Qao QJ Qac Qby Qzh Qbm QN Qas QcY QhO Qae Qam Qcp Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Theorem warm_address_above {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yz<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YeYy en fin hp r addr(n2w 1)rv(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal(@memory 64 _)FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiBz {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfzh rec(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->forall a,w2n ev<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypi o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_address_above(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2y(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma YiC0 {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfzh rec(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yiw x ev ->Yiw z ev.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl Fits.
apply(Yi4S x z ev Fe Fits).
exact(YiBz root start o ev rec site args M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl).
Qed.
End QcO0.
Module QcO1.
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
Import QY QT QZ Qap QaU QQY QpP QcLY QJ Qbu QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yi guestFn_ext_code_of).
Definition YiC1 root(e o:S)ev rec site f args:=forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->rjbL o ev rec z/\forall addr,w2n ev<=w2n addr ->memory z addr=memory x addr.
Lemma YiC2 root(e o:S)ev rec site f args:YH ev ->YiC1 root e o ev rec site f args ->YcF root e(has_room o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz&High).
exact(conj Iz(Yi4S x z ev Fe Fits High)).
Qed.
Lemma YiC3 root(e o:S)ev rec site f args:YH ev ->YiC1 root e o ev rec site f args ->YcF root e(Yi3Y o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix&Slot)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz&High).
split;[exact Iz|rewrite<-Slot;unfold Yj;apply High].
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcO1.
Module QcO2.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLP Qbe QT QU Qnm QaJ Qap QbEa Qbp Qaj QcLQ QjX QrR Qsi QQ QbS Qbk Qab Qai QcLY Qao QJ Qbu Qzh Qaa QXZ QaI QN Qb9P QkC QG Qam QcO1.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Theorem YiC4 input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yao en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->forall a,w2n ev<=w2n a ->memory z a=memory en a.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YRx en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi42 x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YfaB input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
intros addr Bnd;apply High;lia.
Qed.
Lemma YiC5 input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YiC1(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi47 input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysb a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(YeX x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiC4 input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(Ypi o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yh)in Look.
exact(YhT(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QcO2.
Module QcO3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcO2 Q3h Qxo Qx7 Qb5 QT Qpg Qkh QPi Qb0 QaJ QZ Qap QbU QAU Qbp Qf1 Quu Qrs QQ QbS QjI Q7V QVk Qai QcLY Qaf Qao QJ Qbu Qac Qah QcNy Qaa QN QG QPe QiK Qau Qad QQY QpP QY QcO1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiC6(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YaA 241=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC 241)e P ->YN site(strlit "is_account_alive")args ->YiC1(before_mark Yb0(Yi f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YiC5 input ctxt s0 k lower a u e o ev rec Yb0 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7E input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YV8
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7F _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfp z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YWz 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma YiC7 input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YaA 241=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC 241)e P ->YN site(strlit "is_account_alive")args ->YcF(before_mark Yb0(Yi f0))e(has_room e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Here.
apply YiC2;[exact Fe|].
exact(YiC6 e input ctxt s0 k lower a u e f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb Here).
Qed.
Lemma YiC8 input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcF(before_mark Yb0(Yi f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQV f W Ne Nw)as Kind.
refine(YiBx input ctxt s0 k lower a u e e ev rec Yb0 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6l input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma YiC9(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcF(before_mark Yb0(Yi f0))e(Yi3Y o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQV f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0(Ix0&Slot)Enter0 Body Fl.
assert(Result:rjbL o ev rec z0/\Yj z0 ev 112=Yj x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)). }
refine(Yi3Z input ctxt s0 k lower a u e o ev rec Yb0 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
intros x p ls rt At Enter.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6l input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcO3.
Module QcO4.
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
Import QT Qnm QaJ Qap Qbp Qaj QVD Qsi QQ Qab QVS Qai QcLY Qao QJ Qbu Qaa QN QkC QG Qam QcO0 QcO1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yi guestFn_ext_code_of).
Lemma YiCA input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfzh rec(set_locals ls(dec_clock x))) ->YiC1(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YgBa input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
exact(YiBz _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma YiCB input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfzh rec(set_locals ls(dec_clock x))) ->YcF(before_mark mark body)e(has_room o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply YiC2;[exact Fe|].
exact(YiCA input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
Lemma YiCC input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y6g(set_locals ls(dec_clock x))) ->YiC1(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi3s input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysb a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(YeX x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YIW input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yh)in Look.
exact(YhT(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma YiCD input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y6g(set_locals ls(dec_clock x))) ->YcF(before_mark mark body)e(has_room o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply YiC2;[exact Fe|].
exact(YiCC input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
End QcO4.
Module QcO5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QblG QbXv Qx7 QY QT Qap QbU Qbp QUH QEe Qqv QbNL QpP QcNw QQ QjI Qab Q4s QcLY Qao Qbu QN Qam Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Theorem YiCE {F}(e y:state 64 F)ev rec f0 bnd:
((f0=guestFn_op_call/\bnd=YNy) \/ (f0=guestFn_op_callcode/\bnd=cc_bnd)) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,bnd f=true ->(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->YcF(before_mark Yb0(Yi f0))e(has_room e ev rec)site f args) ->rjbL e ev rec e ->evaluate(before_mark Yb0(Yi f0),e)=(None,y) ->has_room e ev rec y.
Proof.
intros Kind M Fr Gap Writers.
refine(YiBs e ev rec Fr Gap e y _ bnd funds_extra YpH _ _ M _ _).
- destruct Kind as[(-> & ->)|(-> & ->)];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;assert(C:YNy f=true).
{ destruct Kind as[(_& ->)|(_& ->)];[exact B|unfold YNy;rewrite B;reflexivity]. }
clear B;rename C into B;unfold YNy,cc_bnd in B;unfold funds_extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args B[Wr|Ext]Here;[exact(Writers site f args B(or_introl Wr)Here)|].
unfold funds_extra in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+exact(Writers site f args B(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+exact(Writers site f args B(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&Fits)En Body Flow.
split;[exact(YfzE _ e e ev rec site args M Fr Gap Here x p ls rt r0 z At Ix En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YGH(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
apply(YZv x z ev Fits);intros i I;unfold Yj;apply Keep;intros j J Eq.
apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
- intros;congruence.
Qed.
End QcO5.
Module QcO6.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QaB QblG Q7E QbfI QbfQ Qbvu Qcf QbDL Qpi Qx7 QjF QY QT QU Qkh Qj2 Qb0 Qap QbU Qbp QbK QEr QUH QJc QEe QRl QbNL QjX QpP QaN QQ QjI Qbk Qab QcO5 QcLY Qao QJ Qbu Qac Qah QN QG Qau QcNT.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Definition paid_ready(h:S)f0:=forall pre u tgt,evaluate(before_mark Yb0(Yi f0),h)=(None,pre) ->caller_path Yb0 tgt u(Yi f0)h ->Yy pre=Yy u ->YgjR pre u.
Theorem YiCF(start e t:S)ev rec ret:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_callcode))e(has_room e ev rec)site f args) ->paid_ready e guestFn_op_callcode ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi guestFn_op_callcode,e)=(Some(panSem.Return ret),t) ->
(YdA e t ev rec/\Yad t ev) \/
(exists en mid,reached(Yi guestFn_op_callcode)e(Yi guestFn_generic_call)en/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid/\
has_room e ev rec en/\YiAV e en ev/\YAb en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
destruct(YgK _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YiCE e pre ev rec guestFn_op_callcode cc_bnd(or_intror(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YFA start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhH6 start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre&Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaD _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdA e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YMK m last e ev rec QEr.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ysz QEr.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yy t=Yy last)by exact(f_equal(@Yy _)Exit).
exact(conj(Yrp e last t ev rec Et Bl)(proj2(YsA last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfz9 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(Yg0R cc_pay _ _ _ _(or_introl eq_refl)(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QEr.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yy en=Yy pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(YiAX e u en ev 242 _(or_intror eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y3j _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(YZv pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst MGp:memory en=memory pre).
+left.
destruct(Yfyx en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSo en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy _)SFm).
apply Tail;split.
*apply(Yrp e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(YsA mid m ev rec Em Pm)).
Qed.
Theorem YiCG(start e t:S)ev rec ret:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_call))e(has_room e ev rec)site f args) ->paid_ready e guestFn_op_call ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi guestFn_op_call,e)=(Some(panSem.Return ret),t) ->
(YdA e t ev rec/\Yad t ev) \/
(exists en mid,reached(Yi guestFn_op_call)e(Yi guestFn_generic_call)en/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid/\
has_room e ev rec en/\YiAV e en ev/\YAb en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct call_cut as(Cut0&Sh&FT).
destruct(YgK _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YiCE e pre ev rec guestFn_op_call YNy(or_introl(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YFA start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhH6 start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre&Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaD _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdA e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YMK m last e ev rec QEr.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ysz QEr.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yy t=Yy last)by exact(f_equal(@Yy _)Exit).
exact(conj(Yrp e last t ev rec Et Bl)(proj2(YsA last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(YfzK u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(Yg0R Yu1 _ _ _ _(or_intror eq_refl)(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QEr.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yy en=Yy pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(YiAX e u en ev 241 _(or_introl eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y3j _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(YZv pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst MGp:memory en=memory pre).
+left.
destruct(Yfyx en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSo en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy _)SFm).
apply Tail;split.
*apply(Yrp e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(YsA mid m ev rec Em Pm)).
Qed.
End QcO6.
Module QcO7.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QbfQ Qpi Qx7 QT QU QbRL Qj2 Qb0 QaJ Qap QbU Qbp Qf1 QbK QbEV QbNL QjX QpP QQ QjI Qbk QcO6 QcLY Qao QJ Qbu Qac Qah Qzh Qil Qaa QN QG Qd3 Qau QcNT.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Definition YiCH(s z:S)ev rec:=exists en mid,reached YA s(Yi guestFn_generic_call)en/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
YAb en/\YiAV s en ev/\qbb s ev rec en/\Yiw en ev/\Yy z=Yy mid.
Theorem YiCI(start s t:S)ev rec:panSem.code start=Yh ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yi guestFn_op_callcode)e ->reached QG.entry_call start(Yi guestFn_op_callcode)e ->Yl e=Yl(YaZ s(n2w 242)) ->forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_callcode))e(rjbL e ev rec)site f args) ->
(forall e,reached YA s(Yi guestFn_op_callcode)e ->reached QG.entry_call start(Yi guestFn_op_callcode)e ->Yl e=Yl(YaZ s(n2w 242)) ->forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_callcode))e(has_room e ev rec)site f args) ->
(forall e,reached YA s(Yi guestFn_op_callcode)e ->reached QG.entry_call start(Yi guestFn_op_callcode)e ->Yl e=Yl(YaZ s(n2w 242)) ->paid_ready e guestFn_op_callcode) ->evaluate(YA,s)=(None,t) ->
(YdA s t ev rec/\Yad t ev) \/(exists z,YiCH s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(YiN YA s s t(n2w 242)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ s(n2w 242))=Yh)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(YgBT s t ev rec(n2w 242)(fun z=>YiCH s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaZ s(n2w 242)) ->Yy h=Yy s/\mapped h/\Yaz h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy _)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yep s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold Y8,YaK in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfZi _ s _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(YaA 242)with guestFn_op_callcode in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiCF start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm& (Ien&Fits) &Operand&Rows)].
+left.
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy _)HEnd).
pose proof(Yep t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(Yn _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(YiAW s h en ev MGh Operand)|split]]].
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yy _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfZj _ s _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(YaA 242)with guestFn_op_callcode in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfzC start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy _)HEnd).
pose proof(Yep t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(YsA t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
Theorem YiCJ(start s t:S)ev rec:panSem.code start=Yh ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yi guestFn_op_call)e ->reached QG.entry_call start(Yi guestFn_op_call)e ->Yl e=Yl(YaZ s(n2w 241)) ->forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_call))e(rjbL e ev rec)site f args) ->
(forall e,reached YA s(Yi guestFn_op_call)e ->reached QG.entry_call start(Yi guestFn_op_call)e ->Yl e=Yl(YaZ s(n2w 241)) ->forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_call))e(has_room e ev rec)site f args) ->
(forall e,reached YA s(Yi guestFn_op_call)e ->reached QG.entry_call start(Yi guestFn_op_call)e ->Yl e=Yl(YaZ s(n2w 241)) ->paid_ready e guestFn_op_call) ->evaluate(YA,s)=(None,t) ->
(YdA s t ev rec/\Yad t ev) \/(exists z,YiCH s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(YiN YA s s t(n2w 241)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ s(n2w 241))=Yh)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(YgBT s t ev rec(n2w 241)(fun z=>YiCH s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaZ s(n2w 241)) ->Yy h=Yy s/\mapped h/\Yaz h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy _)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yep s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold Y8,YaK in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfZi _ s _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(YaA 241)with guestFn_op_call in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiCG start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm& (Ien&Fits) &Operand&Rows)].
+left.
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy _)HEnd).
pose proof(Yep t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(Yn _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(YiAW s h en ev MGh Operand)|split]]].
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yy _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfZj _ s _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(YaA 241)with guestFn_op_call in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfzN start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy _)HEnd).
pose proof(Yep t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(YsA t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcO7.
Module QcO8.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK QcNv QcNx QcNz QcLY QcO0 Qsi QcNZ QcNY.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import Qey BBCall QbRS Qfr BBCopy QtP QkF Qb2 Qdb Qvp Qjd QbRM QuH QaJ QcW FrameIterationWork Qba QbZ Qak Qet QcJv Qbx Qch Qa1 QaK Qje Qjv Qai QaE Qjj Qej Qer QdF Qv5 Qia Qct Qwm QwX QAa QG Qat QvN QmX Qu9 Qt3 Qh9 QcNq QlA QCj QtY Qau.
Import Qab QQ Qaj QN QJ QcNr QcL4 QbNt Qac Qb0 Qap Qi4 QjB QcNs QcK1 QeZ QbK Quj Qta QbV QbO QjX Qav Qqm Qzh QcNS QbS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbRS BBCall Qbp Qx7 Qvn Q0I QVk.
Import Qve QcME Qsi QcMG QPD QcMH QcMI QcMN Q7o Qxo Qf1 QaF QgB QVS QZd QbW5 Qee QY Qgl Q7W QcMO QkL.
Import Qku.
 
Import Qj2 QtY QcO3 QcO4 QcO6 QcO7 QbfQ.
Definition YiCK(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBV a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBm a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBq a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y8(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaM x ev rec tail ->Yaz a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->qbb a ev rec u \/YUX start a a u ev rec tail lower/\YiAq a u.
Definition YiCL(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBV a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBm a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBq a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y8(dec_clock x) ->List.In(w2n op)[241;242] ->forall ev rec tail root stack,YaM x ev rec tail ->Yaz a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->forall h,reached YA a(Yi(YaA(w2n op)))h ->Yl h=Yl(YaZ a(n2w(w2n op))) ->QcO6.paid_ready h(YaA(w2n op)).
Theorem YiCM input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yi89 start lower ->Ymg start lower ->Yi8C start lower ->YiCL start lower ->YiCK start lower ->YiBq start lower.
Proof.
intros D start U P B AWH GS Ready Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(List.In(w2n op)[241;242]))as[Two|No].
2:{ assert(Cr:List.In(w2n op)[240;245])by(cbn[List.In]in I,No|-*;tauto).
destruct(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena Cr ev rec tail root stack Chain Ex Nest Pb)as[Keep|Pub].
- left;exact Keep.
- right;split;[exact(proj1 Pub)|intros fresh Cur;split].
+intro Tag;split;[|exact(proj2 Pub)];destruct Cr as[Eq|[Eq|[]]];[left|right];symmetry;exact Eq.
+split.
2:{ intro Other;exfalso;apply Other;destruct Cr as[Eq|[Eq|[]]];[left|right];symmetry;exact Eq. }
intros _;destruct(proj2 Pub)as(ch&cr&cm&key&_&C&Tag&_).
rewrite Cur in C;injection C as<-;exact Tag. }
pose proof(Ready head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena Two ev rec tail root stack Chain Ex Nest Pb)as Fund.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Use:(YdA a u ev rec/\Yad u ev) \/(exists z,YiCH a z ev rec/\u=set_locals(locals a)z) ->qbb a ev rec u \/YUX start a a u ev rec tail lower/\YiAs a u(w2n op)).
{ intros[Ok|(z& (en&mid&Reach&ReturnG&Rows&Operand&Live&Fits&End) &Exit)].
- left;exact Ok.
- right.
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(YiAt(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest(proj1(proj1 Live))(proj2 Live)Fits(proj2(proj1 Live))(or_intror Rows)ReturnG(N.le_trans _ _ _ Low Time)ltac:(rewrite Exit;exact End)ltac:(cbn[List.In]in Two;intuition congruence)Ex ltac:(cbn[List.In]in Two;intuition congruence) (fun _=>Operand)). }
apply Use.
cbn[List.In]in Two;destruct Two as[E241|[E242|[]]].
- symmetry in E241.
assert(Fa:eval a Yaq=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_introl E241)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8B a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(Yic(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycm a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YKV(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiCJ start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YRh input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBa input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6x input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3s input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi88 input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5k 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YKy 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycm a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5i _(Yi7B input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(Yi7G input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6m input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YRh input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiCB input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6x input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiCD input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi88 input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5k 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YKy 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycm a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5i _(Yi7B input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(YiC7 input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YiC8 input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E241 in Fund;intros h AtH _ En;exact(Fund h AtH En).
- symmetry in E242.
assert(Fa:eval a Yaq=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_intror E242)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8B a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(Yic(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycm a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YKV(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiCI start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YRh input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBa input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6x input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3s input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi88 input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5k 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YKy 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycm a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5i _(Yi7B input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6m input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YRh input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiCB input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6x input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiCD input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi88 input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5k 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YKy 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycm a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5i _(Yi7B input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YiC8 input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E242 in Fund;intros h AtH _ En;exact(Fund h AtH En).
Qed.
End QcO8.
Module QcO9.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLP Qbe QT QU QcLR QcLV Qnm QaJ Qap QFy Qbp Qaj QbNM QrR Qsi QQ QbS Qbk Qab QVS Qai QcLY Qao QJ QhC Qaa QXZ QaI QN QkC SiteTracker QG Qam.
Import QcLZ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Import alignment.
Theorem YiCN saved input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yao en bs pl rows n bo arr tx log builder msg fence first ->forall key,YGz true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->Yi4V saved o ev rec en ->Yi4V saved o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec((Bs&Ps) &Fits).
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YRx en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi42 x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3p input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y5M en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y5M en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y5M en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y5M en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|apply(Yi4W saved en _ ev Fe Fits);intros addr Bnd;apply High;lia].
exact(Ypi o last _ ev rec eq_refl(YCh o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma YiCO saved input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->YTy(before_mark mark body)h(strlit "is_account_alive")Y6g ->Yhn(before_mark mark body)h(Yi4V saved o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:Yi4V saved o ev rec(set_locals ls(dec_clock x)))by exact(Yi4X saved o x _ ev rec eq_refl Ix).
destruct(YeX _ ev rec(proj1(proj1(proj1 Ien))))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCN saved input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcO9.
Module QcOA.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qbbv Qbc6 Qbc4 QbcA Qb9I Qb9N QT Qa2 QU QcLV QcLf Qap QFy Qaj QbNM QQ QbS Qab Qai Qg2 QcLY QJ Qgl Qac Qah Qaa QaI QN QkC QnQ QG Qae Qad QcLZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCP saved(o x z:S)ev rec:Yl z=Yl x ->Yi4V saved o ev rec x ->Yi4V saved o ev rec z.
Proof. intros E;exact(Yi4X saved o x z ev rec(f_equal Yy E)). Qed.
Theorem YiCQ saved input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yi4V saved o ev rec s ->Yi4V saved o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(YiCP saved o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycm s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf62 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YiCP saved o s x ev rec Ex I)as Ix.
destruct(YeX x ev rec(proj1(proj1(proj1 Ix))))as(sp&Sp&Floor&Cap).
assert(Iy:Yi4V saved o ev rec y).
{ destruct Ix as(Ix&Fits).
split.
2:{ refine(Yi4W saved x y ev Fr Fits _);intros addr Hi.
apply(Yf5X x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yz)with scratchStart;lia. }
refine(YCh o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold Yw1,frame_keys in*;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(Yf5X x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yz)with scratchStart;lia. }
pose proof(YiCP saved o y a ev rec Ea Iy)as Ia.
apply(YiCP saved o b t ev rec Et).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4m input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yw1 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold Yw1;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct Ia as(Ia&Fits).
split.
2:{ refine(Yi4W saved a b ev Fr Fits _);intros addr Hi.
refine(YgbL input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yz)with scratchStart in Lim;lia. }
refine(YCh o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name YgbU \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold YgbU;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbI _ _(@YmU _ name) (Yi guestFn_ws_storage_root_of) (All name InK)a b _(proj1 Ma)Read).
+rewrite Spa;exact(YgbT a b sp q Ma Spa Read).
- intros addr Hi;refine(YgbL input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yz)with scratchStart in Lim;lia.
Qed.
End QcOA.
Module QcOB.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbbv QT QU QcLi QcLR QcLh QcLV QcOA QaJ Qap Qbp QrR Qsi QQ QbS Qfb Qab QVS Qai QcLY Qaf Qao QJ Qgl QhC Qzh Qfc QnS Qaa QN QkC SiteTracker QG Qam.
Import QcLZ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yi guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YiCR saved input ctxt s0 k(en z o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_account_deployable)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->Yi4V saved o ev rec en ->Yi4V saved o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr) (I&Fits).
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycm en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YnK en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi4o input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia)Sponge Re Te(YnK en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(YeX en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi3q input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(Yg6 o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Fit:parent_watch saved mid ev).
{ refine(Yi4W saved en mid ev Fr Fits _);intros addr H.
exact(YIW input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Root Re target(or_intror Te)eq_refl Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia)). }
apply(YiCP saved o last z ev rec Frame).
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(YiCQ saved input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key(Ycm mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YiCP saved o mid x ev rec eq_refl(conj Im Fit))).
Qed.
Lemma YiCS saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "account_deployable")args ->YTy(before_mark mark body)h(strlit "account_deployable")deploy_seed ->Yhn(before_mark mark body)h(Yi4V saved o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(YiCR saved input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yi4X saved o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QcOB.
Module QcOC.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qbe QyR Qe0 Qkd Q9f QcLV QyZ QcLW Qap QbU Qbp QEe Qbn QpQ Qyw QQ Qab Qao Qah QhC QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YiCT(writers:funname->bool)f:=bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "charge_state_gas") ||writers f.
Definition YiCU(p:prog 64):=YfZU p||match p with panLang.Store a e=>Yvv[64;72;184]a e|_=>false end.
Definition YiCV writers:=Yj9 YiCU(YiCT writers).
Example room_segments:YiCV YZc(before_mark gc_m1 YbF)=true/\
YiCV YND(before_mark gc_m2 YgO)=true/\
YiCV YS4(before_mark Ysu YcT)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YiCW {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=forall site f args,writers f=true ->YN site f args ->Yhn q s(qroom o ev rec)site f args.
Lemma YiCX {F}(s t o:state 64 F)ev rec stmt r writers:YiCV writers stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiCW o ev rec stmt s writers ->qroom o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->qroom o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qroom o ev rec).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Yi4K o x y ev rec E)).
assert(Calls:forall site f args,YEP(YiCT writers)f=true ->YN site f args ->Yhn stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Ytu;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YiCT in B;rewrite !Bool.orb_true_iff in B;destruct B as[[Lt|Cg]|Wg].
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytu;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Ytu;exact(Yi4L stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(YevR stmt s Q(fun x y=>Yi4K o x y ev rec) (fun p=>YiCU p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Yi4K o x z ev rec(Ydq _(YbV 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold YiCU in Sp;apply orb_true_iff in Sp as[Rc|Sp].
- apply YfZV in Rc;subst q.
exact(Yi4M x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
exact(Yi4N x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
End QcOC.
Module QcOD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbW QZc QbbV QbdW Qcf Q6h Qkd QcMd Qb3D Qbp QaN QQ Qbk QJ Qah QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import ListNotations.
Lemma YiCY(s w:S)k sh f args b:caller_path Yi8T YgO w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh/\shape_of v=rt/\
caller_path Yi8T YgO w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|split;[reflexivity|eassumption]]]]. Qed.
Lemma YiCZ(en w:S):mapped en ->reached YbF en YgO w ->exists pre,evaluate(before_mark gc_m1 YbF,en)=(None,pre) /\Yy pre=Yy w.
Proof.
intros M At.
pose proof(sequence_spine_path Yi8T Yi8V warming_closed YbF warming_spine en w YgO(proj1 M)At eq_refl)as Path.
rewrite YgZr in Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfS4 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfS4 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3D.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfS4 _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfS4 _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in*.
rewrite sender_binding in Last.
destruct(YiCY _ _ _ _ _ _ _ Last)as(p&ls&rt&rv&z&Enter&Run&Sh&Ty&Next).
rewrite YgZv in Next.
destruct(YiCY _ _ _ _ _ _ _ Next)as(b&l&ty&val&t&E&Call&Sh2&Ty2&Tail).
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in*.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qb3D.path_seq _ _ _ _ _ _ Tail eq_refl)as(q&Branch&End).
pose proof(Qb3D.YSE _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YgZz _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
refine(YfJ gc_m1 gc_t1(set_var(strlit "insufficient")val(set_locals(locals post)t))_ _ _).
rewrite YgZr;unfold post,x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
rewrite sender_binding.
eapply after_bind;[reflexivity|exact Enter|exact Run|exact Sh|exact Ty|].
rewrite YgZv.
eapply after_bind;[reflexivity|exact E|exact Call|exact Sh2|exact Ty2|].
apply at_mark;reflexivity.
Qed.
End QcOD.
Module QcOE.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import HostMemory.
Import Qcf Qkd Q9f QcMi QcLV QcOC QR2 QyZ QcLW QcOD Qap Qbp QQ Qab QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCa(en h w o:S)ev rec:mapped en ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec en ->reached YbF en YcT h ->reached YcT h YhV w ->YiCW o ev rec(before_mark gc_m1 YbF)en YZc ->
(forall x,reached YbF en YgO x ->YiCW o ev rec(before_mark gc_m2 YgO)x YND) ->YiCW o ev rec(before_mark Ysu YcT)h YS4 ->qroom o ev rec w.
Proof.
intros M Fe Gap I Reach Site First Middle Last.
destruct room_segments as(K1&K2&K3).
destruct(Yi8n en h YcT(proj1 M)Reach(or_intror eq_refl))as(x&Enter&Path).
destruct(YiCZ en x M Enter)as(pre&Run&Data).
pose proof(Yi4K o pre x ev rec(eq_sym Data)
(YiCX en pre o ev rec _ None YZc K1 M Fe Gap First I Run Logic.I))as Ix.
destruct(YfJ _ _ _ _ _ Path)as(mid&Run2&Data2).
pose proof(Yi4K o mid h ev rec(eq_sym Data2)
(YiCX x mid o ev rec _ None YND K2(path_mapped _ _ _ _ M Enter)Fe Gap(Middle x Enter)Ix Run2 Logic.I))as Ih.
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
destruct(YfJ _ _ _ _ _(Yi9M _ _ _ start_spine_checked(proj1 Mh)Site))as(stop&Run3&Data3).
exact(Yi4K o stop w ev rec(eq_sym Data3)
(YiCX h stop o ev rec _ None YS4 K3 Mh Fe Gap Last Ih Run3 Logic.I)).
Qed.
End QcOE.
Module QcOF.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT QcLR QcLV Qnm QaJ Qap Qbp QjX QrR Qsi QQ Qab QVS Qai QcLY Qao QJ QhC Qaa QN QkC SiteTracker QG Qam QcO0.
Import QcLZ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCb saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->YTy(before_mark mark body)h(strlit "get_account")Y6g ->Yhn(before_mark mark body)h(Yi4V saved o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi48 input ctxt s0 k lower a u h o ev rec mark body site args
D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypi o x _ ev rec eq_refl Ix).
destruct(YeX _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(Yi4W saved x z ev Fe Fits);intros addr A.
exact(YIW input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Re RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Low).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcOF.
Module QcOG.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QXo QbI QaB QY QT QU Qkd QcLV QcLm Qcx Qap Qbp QbNM QjX QrR Qsi QQ Qbl Qj0 QcLY Qao Qac Qby QhC Qzh Qbm QzI Qjq QaI QN QkC Qas SiteTracker QcY QhO Qae Q68 Qad.
Import QcLZ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
 
Theorem YiCc {F} saved(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yz<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->Ybd s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YLl en fin hp r addr(n2w 1)rv(YBu s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YWB en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YCh o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
intros Fit;apply(Yi4W saved s t ev Fr Fit).
intros a A;rewrite(f_equal memory FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiCd saved(s o:S)ev rec site args:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi50 s ev ->YN site(strlit "warm_address")args ->Yhn(before_mark gc_m2 YgO)s(Yi4V saved o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp&row&Cell&Ready&Hp&Lim)Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi52 s o ev rec site args M Fe Gap(ex_intro _ hp(ex_intro _ row(conj Cell(conj Ready(conj Hp Lim)))))Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])YV7)s site x)in Route.
assert(E:x=s).
{ destruct(YeD _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeQJ _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1(proj1 Ix))as Ex.
destruct(YeX s ev rec Ex)as(sp&_&Low&High).
assert(HL:w2n Yz<=w2n rec)by(change(w2n Yz)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCc saved en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell(YBu s en hp row eq_refl Ready)Hp Lim Addr(Ypi o s en ev rec eq_refl Ix)Body Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2y en z ex(proj1 M)Body).
Qed.
End QcOG.
Module QcOH.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qkd Q9f QcMj QcLV QyZ QcLW QcO9 QcOB QcLa QcOE QcOF QcOG QaJ Qap Qaj QQ Qab Qai QJ Qaa QN QG Qt7 QcN1.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma YiCe input ctxt s0 k lower(a u e:RunState)ev rec d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->reached YA a(Yfj d)e ->inputs92 d e ev rec ->
(forall en,reached(Yfj d)e YbF en ->qroom e ev rec en) ->forall h w,reached(Yfj d)e YcT h ->reached YcT h YhV w ->qroom e ev rec w.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G&T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros Seed h w Rh Rw.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rd))as Map.
destruct(Yi8o d e h(proj1 Map)Rh)as(en&At&Path).
destruct(G en At)as(Get&Inc&Others).
pose proof(Yn _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site R))as Me.
refine(YiCa en h w e ev rec Me Fr Gap(Seed en At)Path Rw _ _ _).
- intros site f args Name Here;unfold YZc in Name;apply bool_decide_spec in Name;subst f.
exact(YiCb None input ctxt s0 k lower a u en e ev rec gc_m1 YbF site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YND in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(YiCd None s e ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(YiCO None input ctxt s0 k lower a u s e ev rec gc_m2 YgO site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(YiCS None input ctxt s0 k lower a u s e ev rec gc_m2 YgO site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
- intros site f args Name Here;unfold YS4,YPs in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
+exact(Yi4Z None input ctxt s0 k lower a u h e ev rec site args D U P Site(Yn _ _ _ _ _ _ Rd Rh)Body Low(path_mapped _ _ _ _ Map Rh)Fr Gap Here(proj1(T h Rh))).
+exact(Yi4a None input ctxt s0 k lower a u h e ev rec Ysu YcT site args D U P Site(Yn _ _ _ _ _ _ Rd Rh)Body Low Fr Gap Here).
Qed.
End QcOH.
Module QcOI.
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
Import alist.
Import extra.
Import Qbcb QHs QblG QSa QbcI QbcH QbcD QcM6 Qan QZ Qap Qcd QpP QQ Qab Qzh QN Qae Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Lemma YiCf(x y o:S)ev rec hp stop:YH ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->rjbL o ev rec x/\Yiw x ev ->rjbL o ev rec y/\Yiw y ev.
Proof.
intros Fe Gap H(I&Fits).
split;[exact(Yi6M x y o ev rec hp stop Fe Gap H I)|].
refine(YZv x y ev Fits _).
intros i[-> | ->];apply(fresh_high _ _ _ _ H);destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiCg(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y3Q(creation_prefix second)h(fun x=>rjbL h ev rec x/\Yiw x ev).
Proof.
intros M Layout Fe Gap.
apply Ygbw;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(YiCf x z h ev rec hp(Yab hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygck h en second _ M Layout Visit)as ScratchE.
destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(Ygbx x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi6K e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6L e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End QcOI.
Module QcOJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QbcC QbwG QblG QbcD QJb QyR QbEX Qap QpP QcNw Qyw QQ QeF Qab Qao QJ Qbu Qzh Qaa QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Entry:=(rjbL o ev rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yiw x ev).
Lemma YiCh(h y:state 64 F)early second:mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false/\f=strlit "get_account") ->YN site f args ->YcF(creation_cut early second)h Inv site f args) ->Y3Q(creation_cut early second)h Inv ->Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,Yj9(pair_store second n)(effect_function(Ygbh second)5)q=true ->Yd0(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(YiBr o ev rec Fr Gap h(creation_cut early second) (Ygbh second)
(fun f=>negb second&&bool_decide(f=strlit "get_account"))_ _ Check _ M _ _).
all:try solve[intros f B;unfold Ygbh in B;rewrite !orb_true_iff in B;destruct B as[[Core|Rd]|[Ex|Wr]];
[left;apply andb_true_iff in Core;exact(proj1 Core)
|right;left;unfold YfZt in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity|apply bool_decide_spec in Ex;subst f;left;reflexivity|now right;right]].
all:try solve[intros site f args B W Here x p ls rt v z Visit;refine(Writers site f args _ Here x p ls rt v z Visit);unfold Ygbh in B;destruct W as[W|Extra];
[rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;apply orb_true_iff in B as[R|R];
[unfold YfZt in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]]
|];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(Ygbj _ _ _ Sp Off)as(fuel&k&size&f&args&tail&Bad&_);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(Ygbj _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
injection E as<-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(YhHa early second)as(key&sh&es&tail&Shape&Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YhHZ,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ydq _(YbV 8)YhHZ ltac:(vm_compute;reflexivity)h e _(proj1 M)Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D&_&Bt&_).
pose proof(QcNw.entry_transfer o ev rec)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj1 Ie))as St.
refine(YgwF e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z(Yn _ _ _ _ _ _ Visit At)). }
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx&Ox) &Bf&Ga).
split.
- exact(Ykf _ e o ev rec stmt(strlit "stack_pop")es Me Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(YvA _ e ev rec Me Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.
End Prefix.
End QcOJ.
Module QcOK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbvu QT QcM0 Qkd QcMZ QcM9 QcOI Qkh Qan QaJ Qap Qcd QYH QcOJ QpP QQ Qa6 Qab QcO4 Qai QJ Qac Qzh Qaa QN QG Qt7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiCi input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->Yb5 e Yc9 Yc8 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall en,reached(Yfj d)e YbF en ->Yiw en ev.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed en At.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
destruct(YXS d e en(proj1 M)At)as(pre&Run&Frame).
assert(Full:rjbL e ev rec pre/\Yiw pre ev).
{ refine(YiCh e ev rec Fr Gap e pre false d M _(YiCg e ev rec d M Scratch Fr Gap) (proj1 Seed)Run).
intros site f args[-> | (-> & ->)]Here.
- intros x p ls rt r z At0(Ix&Fits)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At0)as Mx.
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Root At0 Here)as(site' &Root' &Here').
split;[exact(YFA start x z e site' ev rec args p ls rt r C Root' Here' Mx Fr Gap Ix Enter Body Fl)|].
exact(YhH6 start x z site' ev rec args p ls rt r C Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits).
- refine(YiCD input ctxt s0 k lower a u e e ev rec Yjk(Yi guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5s start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target Hit Here Enter). }
change(Yiw(Yl en)ev);rewrite Frame;exact(proj2 Full).
Qed.
End QcOK.
Module QcOL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QhN QblG Qbvt QJb QyR QY QT Qot Qcx QZ Qap QbU Qqv QpP Qyw QQ QjI Qfb QeF Qab QDM Qao Qbu Qah Qby Qkx Qk7 Qzh QN Qam Qa5 Qkh QQY QrR Qbn Qye Qi2 Qh7 Qo3 QaG QJ QU QkJ QVx QG Qac Qfa QaU Qbp QTG Qd2 Qb0 Qgv.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
 
Definition launch_cell {F}(o:state 64 F)ev rec base off(x:state 64 F):=rjbL o ev rec x/\Yj x base off=Yj o base off.
Definition YQ7(ev base:word 64)off:=
(base=ev/\off=112) \/w2n(base+n2w off)%w+8<=scratchStart.
Lemma YiCj {F}(x:state 64 F)ev rec base off:YH ev ->w2n rec+104<=w2n ev ->Yaz x ev rec ->YQ7 ev base off ->let a:=(base+n2w off)%w in
YlY ev rec a/\YeF ev rec a/\cellP x ev rec a(memory x a).
Proof.
intros Fe Gap Live[(-> & ->)|Low].
- exact(Y6F x ev rec Fe Gap Live).
- exact(YUL x ev rec _ Fe Gap Live Low).
Qed.
Lemma YiCk {F} base off(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yj z base off=Yj x base off.
Proof.
intros Cs Root Here Mx Fe Gap Loc((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
destruct Loc as[(-> & ->)|Low];[|exact(Heap _ Low)].
unfold Yj;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiCl {F} base off(x z o:state 64 F)ev rec a e r:Yvv[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->Yj z base off=Yj x base off.
Proof.
intros Sq Fe Gap Loc Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
unfold Yj;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run))).
change(scratchStart<=w2n ev)in Pf.
intro Same;apply(f_equal(@w2n 64))in Same.
destruct Loc as[(-> & ->)|Low];rewrite !Off in Same by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.
Theorem YiCm base off(start e o:state 64 HostMemory.HostMemory)f0 ev rec mark bound special q:Yj9 special(effect_function bound 5)q=true ->panSem.code start=Yh ->reached QG.entry_call start(Yi f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->
(forall site f args,bound f=true ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark mark(Yi f0))e(launch_cell o ev rec base off)site f args) ->
(forall site f args,bound f=true ->YwA f=false ->YN site f args ->YcF(before_mark mark(Yi f0))e(launch_cell o ev rec base off)site f args) ->
(forall p,special p=true ->YpH p=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->launch_cell o ev rec base off x ->launch_cell o ev rec base off z) ->Yd0(before_mark mark(Yi f0))e(launch_cell o ev rec base off)p) ->Yd0(before_mark mark(Yi f0))e(launch_cell o ev rec base off)q.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Extra.
set(Q:=launch_cell o ev rec base off).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
refine(YAp _ e Q T _(Yo1 _ _ Q T bound _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct(YwA f)eqn:BaseCase.
2:{ exact(Other site f args B BaseCase Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Registered;rename BaseCase into B.
pose proof Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YwA in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YiCj x ev rec base off Fe Gap Sx Loc)as(Clear&_&S).
exact(eq_trans(proj2(proj2(YCq _ e ev rec _ _ M Fe Gap Clear site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YiCj x ev rec base off Fe Gap Sx Loc)as(Clear&_&S).
exact(eq_trans(proj2(proj2(YCq _ e ev rec _ _ M Fe Gap Clear site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ rewrite<-Slot;unfold Yj;apply Mem;left;change(scratchStart<=w2n ev)in Pf.
destruct Loc as[(-> & ->)|Low];[rewrite Yq by lia;lia|lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Registered Wr Ne Here x p ls rt r0 z At Full Enter Body Fl)].
destruct(YgQ mark _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
split.
2:{ exact(eq_trans(YiCk base off start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Loc Ix Enter Body Fl)Slot). }
exact(YFA start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros part CheckPart;destruct(YpH part)eqn:Sp;[|exact(Extra part CheckPart Sp T)].
intros x r0 z At(Ix&Slot)Body Fl;destruct part;try discriminate Sp.
split;[|exact(eq_trans(YiCl base off x z o ev rec _ _ r0 Sp Fe Gap Loc Ix Body Fl)Slot)].
exact(Yfyz x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Theorem YiCn base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r mark bound:Yj9 YpH(effect_function bound 5)(before_mark mark(Yi f0))=true ->panSem.code start=Yh ->reached QG.entry_call start(Yi f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->
(forall site f args,bound f=true ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark mark(Yi f0))e(launch_cell o ev rec base off)site f args) ->
(forall site f args,bound f=true ->YwA f=false ->YN site f args ->YcF(before_mark mark(Yi f0))e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(before_mark mark(Yi f0),e)=(r,y) ->YaX r ->launch_cell o ev rec base off y.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Ie Run Flow.
refine(YiCm base off start e o f0 ev rec mark bound YpH _ Check Cs Root M Fe Gap Loc Writers Other _
e r y(reached_root _ _)Ie Run Flow).
intros part On Off;congruence.
Qed.
Theorem YiCo base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yh ->reached QG.entry_call start(Yi f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->
(forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(YdM(Yi f0),e)=(r,y) ->YaX r ->launch_cell o ev rec base off y.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yj9 YpH(effect_function YwA 5)(YdM(Yi f0))=true)by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YiCn base off start e y o f0 ev rec r Yhd YwA Check Cs Root M Fe Gap Loc(fun site f args _=>Writers site f args)_ Ie Run Flow).
intros site f args Yes No;rewrite Yes in No;discriminate No.
Qed.
End QcOL.
Module QcOM.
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
Import alist.
Import extra.
Import HostMemory.
Import Arith.Wf_nat.
Import Qbe Qbcb QbcC QHs QSa QbcI QbcH QbcD QyR QY QT QcM6 QbEX Qan QZ Qap Qcd QYH Qbn QQY QpP Qyw QQ QeF Qab Qao QJ Qbu QcOL QN QG Qae Qad QTG QaI Qax QcG Qc4 Qdx Qc1 Qeu.
Open Scope N_scope.
Definition YiCp(p:prog 64):bool:=match p with|panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "compute_contract_address") ||bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.
Lemma YiCq:forallb(YaG YiCp QcG.writer_family)(functions guestAst)=true/\
forall second,YC0(creation_prefix second)=true.
Proof. split;[vm_compute;reflexivity|intros[];vm_compute;reflexivity]. Qed.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Lemma YiCr(h en:S)second msg f args size b(hp:word 64):mapped h ->Yhz4 h msg ->output_callee f size b ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->Yo en(Yab hp size) ->w2n hp<=w2n Yz ->w2n YG<=w2n(msg+n2w 32)%w/\w2n(msg+n2w 32)%w+8<=w2n hp.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&R&Low)Kind Visit Ptr Top.
destruct R as(q&old&fresh&warm&P&_&Cap&A&B&C&D&E&_).
assert(Init:YjJ(Yky(w2n msg+176))h)by(exists q;split;[exact P|lia]).
assert(Obs:YiCp(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_& -> &_)|(_& [(-> &_)|(-> &_)])];vm_compute;reflexivity. }
destruct(Yph YiCp _ h en _ _(proj1 YiCq)
(proj1 M)(proj2 YiCq second)Init Visit Obs)as(stop&Hp&Floor&_).
unfold Yo in Ptr;rewrite Ptr in Hp;injection Hp as<-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> &_)|(-> &_)];vm_compute;discriminate).
change(w2n Yz)with 2952790016 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
unfold Yab in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.
End QcOM.
Module QcON.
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
Import alist.
Import extra.
Import HostMemory.
Import Arith.Wf_nat.
Import Qbe Qbcb QbcC QHs QSa QbcI QbcH QbcD QyR QY QT QcM6 QbEX Qan QZ Qap Qcd QYH Qbn QQY QpP Qyw QQ QeF Qab Qao QJ Qbu QcOL QN QG Qae Qad QcOM QTG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Definition YiCs(h:S)ev base off:=
(base=ev/\off=112) \/ (Yhz4 h base/\off=32).
Lemma YiCt(h:S)ev rec second base off:YiCs h ev base off ->mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y3Q(creation_prefix second)h(launch_cell h ev rec base off).
Proof.
intros Loc M Layout Fe Gap.
apply Ygbw;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygck h en second _ M Layout Visit)as ScratchE.
destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yab hp size)).
{ refine(Ygbx x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi6K e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6L e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run). }
split;[exact(Yi6M x z h ev rec hp(Yab hp size)Fe Gap Post(proj1 I))|].
rewrite<-(proj2 I);unfold Yj.
destruct Loc as[(-> & ->)|(Root& ->)].
- apply(fresh_high _ _ _ _ Post).
destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->.
destruct(YiCr h en second base f args size b _ M Root Kind Visit Ptr Top)as(Lo&Hi).
exact(fresh_low _ _ _ _ Post _ Lo Hi).
Qed.
Lemma YiCu(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y3Q(creation_prefix second)h(Yi3Y h ev rec).
Proof. exact(YiCt h ev rec second ev 112(or_introl(conj eq_refl eq_refl))). Qed.
Lemma YiCv base off(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:YQ7 ev base off ->panSem.code start=Yh ->reached QG.entry_call start(Yi(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,second=false/\f=strlit "get_account" ->YN site f args ->YcF(creation_prefix second)e(launch_cell o ev rec base off)site f args) ->Y3Q(creation_prefix second)e(launch_cell o ev rec base off) ->launch_cell o ev rec base off e ->evaluate(creation_prefix second,e)=(r,y) ->YaX r ->launch_cell o ev rec base off y.
Proof.
intros Loc Cs Root M Fe Gap Writers Pair Ie Run Flow.
assert(Scan:forall n q,Yj9(pair_store second n)(effect_function(Ygbh second)5)q=true ->Yd0(creation_prefix second)e(launch_cell o ev rec base off)q).
{ intros n;induction n using lt_wf_ind;intros q Check.
refine(YiCm base off start e o _ ev rec Yjk _ _ _ Check Cs Root M Fe Gap Loc _ _ _).
3:{ intros part Sp Off Same.
destruct(Ygbj _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill Same(H fuel ltac:(lia)tail Next)). }
all:intros site f args B;unfold Ygbh in B.
- intros W Ne Here;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
+unfold YfZt in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
+apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;contradiction|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
- intros No Here;rewrite No in B;cbn[andb]in B;rewrite orb_false_l in B.
apply orb_true_iff in B as[R|R].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YfZt in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity. }
refine(reader_invocation _ e(launch_cell o ev rec base off)f Ar _ M site args Here).
intros x z E _ _(Live&Slot);split;[exact(rjbL_data o x z ev rec E Live)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
+apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;subst f;discriminate No|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
}
exact(Scan 2%nat _(Ygbi second)e r y(reached_root _ _)Ie Run Flow).
Qed.
Lemma YiCw(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:panSem.code start=Yh ->reached QG.entry_call start(Yi(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,second=false/\f=strlit "get_account" ->YN site f args ->YcF(creation_prefix second)e(Yi3Y o ev rec)site f args) ->Y3Q(creation_prefix second)e(Yi3Y o ev rec) ->Yi3Y o ev rec e ->evaluate(creation_prefix second,e)=(r,y) ->YaX r ->Yi3Y o ev rec y.
Proof. exact(YiCv ev 112 start e y o second ev rec r(or_introl(conj eq_refl eq_refl))). Qed.
End QcON.
Module QcOO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHs QT QcM0 QcM9 Qan QaJ Qap Qcd QYH Qbn QQY QQ Qa6 QcO4 Qai QJ QcO1 QcON Qaa QN QG Qt7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiCx input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->Yb5 e Yc9 Yc8 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->Yi3Y e ev rec pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
refine(YiCw start e pre e d ev rec r C Root M Fr Gap _(YiCu e ev rec d M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here.
refine(YiC3 _ e e ev rec site _ args Fr _).
refine(YiCC input ctxt s0 k lower a u e e ev rec Yjk(Yi guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5s start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target Hit Here Enter).
Qed.
End QcOO.
Module QcOP.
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
Import asm.
Import QaB QGi QY QT QqV Qyj Qj2 Qb0 Qcx Qap QaL Qak QaF Q0E QbDI QaU QpP QQ Qrq Qab Qbl QcOL QZ QVx Qa61 QbDF QN QkJ Qks QbDM Qa5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Lemma YiCy ev base off i:YH ev ->YQ7 ev base off ->i<=232 ->i<>112 ->
(base+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros(Floor&Roof&_) [(-> & ->)|Low]I Ne E.
- apply Yds in E;change(dimword 64)with 18446744073709551616 in*;lia.
- change(scratchStart<=w2n ev)in Floor;change scratchEnd with 2965299200 in Roof.
rewrite E,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiCz {F} base off(s t:state 64 F)ev:mapped s ->YH ev ->YQ7 ev base off ->YF s ev ->evaluate(YpL,s)=(None,t) ->Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Ev Run.
rewrite evaluate_eqn in Run;cbn[YpL evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yi guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVZ s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycg s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay5 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybp entry ev 64)(Ybp entry ev 72)(Ybp entry ev 192)Call)as(_&_&_&Other).
unfold Yj;apply Other;apply(YiCy ev base off _ Fr Loc);lia.
Qed.
Lemma YiD0 {F} base off(s t:state 64 F)ev rec r:mapped s ->YH ev ->YQ7 ev base off ->w2n rec+104<=w2n ev ->Yaz s ev rec ->evaluate(YP7,s)=(r,t) ->Yaf r ->Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Gap Stack Run Flow.
assert(Is:YdA s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
assert(Parts:exists u v w,evaluate(YuF 64 "gas",s)=(None,u) /\
evaluate(YuF 72 "reservoir",u)=(None,v) /\evaluate(YpL,v)=(None,w) /\
evaluate(YIX,w)=(r,t)).
{ destruct r as[[| | | |rv|tag rv|evt]|];try contradiction Flow.
- destruct(YaD(YuF 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(YuF 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaD YpL _ _ _ _ eq_refl End)as(w&Cond&Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YFL(YuF 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFL(YuF 72 "reservoir")_ u t rv(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFL YpL _ v t rv(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))). }
destruct Parts as(u&v&w&A&B&Cond&Push).
pose proof(Yfyt s u s ev rec(Yfs(strlit "ev")64)(Op Add[Ya9(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfyt u v s ev rec(Yfs(strlit "ev")72)(Op Add[Ya9(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(Yfyu v w s ev rec Mv Fr Gap Iv Cond)as Iw.
destruct(YiCj w ev rec base off Fr Gap(proj1 Iw)Loc)as(Cls&_&Words&Apart&_).
assert(Ptr:Yj t base off=Yj w base off)by
exact(YfAr _ w t ev rec 2 _ _ reject_push_effect(YQ _ _ _ _ Cond Mv)Fr Gap Words Apart Cls Push ltac:(destruct r;exact Flow||contradiction)).
rewrite Ptr.
rewrite(YiCz base off v w ev Mv Fr Loc(proj1(proj1(proj1 Iv)))Cond).
destruct(Yaoa _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yaoa _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybl _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yj;rewrite Other,Keep by(apply(YiCy ev base off _ Fr Loc);lia);reflexivity.
Qed.
Theorem YiD1 {F} base off(s t:state 64 F)ev rec flag:mapped s ->YH ev ->YQ7 ev base off ->w2n rec+104<=w2n ev ->Yaz s ev rec ->evaluate(Ybo,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfSe s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdA s u ev rec).
{ apply(Yfys s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[YjD List.In]in*;tauto. }
pose proof(YiD0 base off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch Logic.I)as K.
unfold Yj in*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),K.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YiCy ev base off _ Fr Loc);lia.
Qed.
End QcOP.
Module QcOQ.
Import QcOL QcOP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbu QyR QY QT Qom QU QZ Qap QaG QbU QUH QJc QEe Qbn QbNL QjX QrR QQ QqJ QeF Qab QJ Qah QVx Qkx QN QkJ Qam Qay Qao.
Import Qyw Qbe Qei Qe0 QpQ QhC SiteTracker.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma YiD2 {F} base off(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->Yj z base off=Yj x base off.
Proof.
intros Mx Fe Gap Loc((Sx&Ox) &Bx)Run Flow.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDO F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YAt _(Ynd 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qay.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbE _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y65 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
unfold Yj;apply Keep;intros i In.
apply(YiCy ev base off i Fe Loc);cbn in In;intuition lia.
Qed.
Definition YKv(p:prog 64):bool:=YfZU p||match p with panLang.Store a e=>Yvv[64;72;184]a e|_=>false end.
Definition YZ8 {F} base off(s o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yj x base off=Yj s base off.
Lemma YiD3 {F} base off(s t o:state 64 F)ev rec stmt r bound:Yj9 YKv bound stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->qbb o ev rec s ->
(forall site f args,bound f=true ->YfZm f=false ->YN site f args ->Yhn stmt s(YZ8 base off s o ev rec)site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->YZ8 base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x/\Yj x base off=Yj s base off).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _(H&Slot);split;[exact(Ypi o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,Yy z=Yy x ->Q x ->Q z)by(intros x z E(H&Slot);split;[exact(Ypi o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,YEP bound f=true ->YN site f args ->Yhn stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytu;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(YfZm f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route(Ix&Slot)Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
unfold YfZm in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+split;[exact(YVV _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
destruct(YiCj x ev rec base off Fe Gap(proj1(proj1 Ix))Loc)as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(YCq _ s ev rec _ _ M Fe Gap Cls site f args Stack Here x p ls rt r0 z At Cell Enter Body Fl)))Slot).
+apply bool_decide_spec in Credit;subst f.
split;[exact(YfzF _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YfZd Look)as ->.
rewrite<-Slot;unfold Yj.
apply(YGH(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(YiCy ev base off i Fe Loc);cbn in I;intuition lia.
}
refine(YevR stmt s Q Same(fun p=>YKv p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(Ydq _(YbV 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YKv in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfZV in Rc;subst q.
exact(conj(YfzU x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(YiD2 base off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+destruct q;try discriminate Sp.
split;[exact(YfzV x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite<-Slot;unfold Yj.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbK _ _ _ _ _ _ A V Body)));apply(YiCy ev base off i Fe Loc);cbn in In;intuition lia.
Qed.
Lemma YiD4 {F} base off(s t o:state 64 F)ev rec stmt r:
(stmt=Yy5 \/stmt=YBI) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->Yj t base off=Yj s base off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:Yj9 YKv YfZm stmt=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(YiD3 base off s t o ev rec stmt r YfZm Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.
Definition YiD5 {F}(s o:state 64 F)ev rec:=YZ8 ev 112 s o ev rec.
End QcOQ.
Module QcOR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QyR QY Qkd QZ Qap Qbp QUH QJc Qbn QjX QrR Qyw QQ QeF Qab Q4s Qao Qbu QcOQ QN Qam.
Import QhC Q9f SiteTracker QcOL.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma YiD6:Yj9 YKv(YFs YZc)(before_mark gc_m1 YbF)=true/\
Yj9 YKv(YFs(fun _=>false))YfZy=true/\
Yj9 YKv(YFs YND)(before_mark gc_m2 YgO)=true/\
Yj9 YKv(YFs YPs)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiD7 {F} base off(s t o:state 64 F)ev rec stmt r writers:Yj9 YKv(YFs writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->qbb o ev rec s ->
(forall site f args,writers f=true ->YN site f args ->Yhn stmt s(YZ8 base off s o ev rec)site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->YZ8 base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Writers Run Flow.
refine(YiD3 base off s t o ev rec stmt r(YFs writers)Check M Fe Gap Loc Init _ Run Flow).
intros site f args B Ex Here.
unfold YfZm in Ex;apply orb_false_iff in Ex as[Stack Credit].
unfold YFs in B;rewrite Stack,Credit in B;rewrite !orb_true_iff in B.
destruct B as[[[[Bad|Lt]|Cg]|Bad]|Wr];try discriminate Bad.
- apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytu;refine(reader_invocation stmt s(YZ8 base off s o ev rec)_ Ar _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(Ypi o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- apply bool_decide_spec in Cg;subst f.
apply Ytu;intros x p ls rt r0 z At(Ix&Slot)Enter Body Fl.
split;[exact(YfzT _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.charge_lookup Look)as ->.
rewrite<-Slot;unfold Yj.
apply(YGH(set_locals ls(dec_clock x))z ev _ YbNz r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Loc as[(-> & ->)|Low].
+apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+assert(H:w2n ev<=w2n(ev+n2w i)%w)by(destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
apply(f_equal w2n)in E;lia.
- exact(Writers site f args Wr Here).
Qed.
End QcOR.
Module QcOS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qcf QjF QyR QY Qkd Qkh Qap Qbp QaU QCF Qbn QjX QrR QaN QQ QeF Qab Qao QJ Qbu Qac QcOR QcOQ Qaa QN QR9 QhC Q9f QcOL.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Creation.
Context {F:Type} (base:word 64) (off:N)(en o:state 64 F)(ev rec:word 64).
Local Abbreviation Inv:=(YZ8 base off en o ev rec).
Definition YiD8 p(s:state 64 F) (writers:mlstring->bool):=forall site f args,writers f=true ->YN site f args ->Yhn p s(YZ8 base off s o ev rec)site f args.
Definition YiD9:=YiD8(before_mark gc_m1 YbF)en YZc/\
(forall s,reached YbF en gc_col s ->YiD8 gc_col s YPs) /\
(forall s,reached YbF en YgO s ->YiD8(before_mark gc_m2 YgO)s YND).
Hypotheses(M:mapped en)(Fe:YH ev)(Gap:w2n rec+104<=w2n ev)(Loc:YQ7 ev base off).
Lemma YiDA s t p r writers:Yj9 YKv(YFs writers)p=true ->mapped s ->YiD8 p s writers ->Inv s ->evaluate(p,s)=(r,t) ->YaX r ->Inv t.
Proof.
intros Check Ms Sites(Bank&Slot)Run Flow.
destruct(YiD7 base off s t o ev rec p r writers Check Ms Fe Gap Loc Bank Sites Run Flow)as(Q&E).
exact(conj Q(eq_trans E Slot)).
Qed.
Lemma YiDB p mark c a b(s t:state 64 F)r first arm:prefix_target mark[]p=Some(Seq(If c a panLang.Skip)b) ->Yj9 YKv(YFs first)(before_mark mark p)=true ->Yj9 YKv(YFs arm)a=true ->YiD8(before_mark mark p)s first ->(forall u,reached YbF en a u ->YiD8 a u arm) ->reached YbF en p s ->Inv s ->evaluate(p,s)=(r,t) ->Yaf r ->Inv t \/exists m last,reached YbF en b m/\Inv m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros Cut K L Start ArmSites Root Is Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c a panLang.Skip)b)u p s/\
reached YbF en(Seq(If c a panLang.Skip)b)u/\evaluate(Seq(If c a panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgK _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDJ _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaX v ->Inv y).
{ intros y v E G;exact(YiDA s y _ v first K Ms Start Is E G). }
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
assert(Iu:Inv u).
{ split;[exact(Ypi o pre u ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory u);exact Slot. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c a panLang.Skip,u)=(v,m) ->YaX v ->Inv m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiDA u m _ v arm L(path_mapped _ _ _ _ M Site) (ArmSites u SiteB)Iu E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;destruct(Arm last r Test Go)as(Bank&E).
split;[exact(Yg6 o last t ev rec Exit Bank)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact E.
Qed.
Theorem YiDC t r:YiD9 ->qbb o ev rec en ->evaluate(YbF,en)=(r,t) ->Yaf r ->Inv t \/exists m last,reached YbF en YcT m/\Inv m/\
evaluate(YcT,m)=(r,last) /\Yl t=Yl last.
Proof.
intros(Get&Inc&Reads)Seed Run Flow.
destruct YiD6 as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct(YiDB _ _ _ _ _ en t r _(fun _=>false)C1 K1 K2 Get(fun x _ site f args N=>False_rect _(Bool.diff_false_true N)) (reached_root _ _)(conj Seed eq_refl)Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct(YiDB _ _ _ _ _ m last r _ _ C2 K3 K4(Reads m Visit)Inc Visit Im Rest Flow)as[(B&Slot)|(u&z&Hit&Iu&Body&Final)].
- left;split;[exact(Yg6 o last t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact Slot.
- right;exists u,z;exact(conj Hit(conj Iu(conj Body(eq_trans Exit Final)))).
Qed.
End Creation.
Definition YiDD {F}(en o:state 64 F)ev rec M Fe Gap:=YiDC ev 112 en o ev rec M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcOS.
Module QcOT.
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
Import QT Qkd Q9f QcLR QEJ QcLS QcO9 QcOB QcLa QcOF QcOG QaJ Qap QaU QjX QrR Qsi QQ QbS Qfb Qab Qai Qao QJ Qac QcOS QcOQ QhC Qaa QN SiteTracker QG QcN1 Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDE input ctxt s0 k lower(a u h o:S)ev rec body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->YTy(body)h(strlit "increment_nonce")Yi4D ->Yhn(body)h(YiD5 h o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Slot)Enter Body Fl.
split;[exact(Yi4F input ctxt s0 k lower a u h o ev rec body site args
D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yac _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd At)(YNA x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya6 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4Y(Some h)input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Ypi o x _ ev rec eq_refl Ix)Slot).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
Theorem YiDF input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yi9C ev en ->qbb o ev rec en ->evaluate(YbF,en)=(r,t) ->Yaf r ->YiD5 en o ev rec t \/exists m last,reached YbF en YcT m/\YiD5 en o ev rec m/\
evaluate(YcT,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R Body Low Me Fr Gap(Get&Inc&Others)Init Run Flow.
refine(YiDD en o ev rec Me Fr Gap t r _ Init Run Flow).
split;[|split].
- intros site f args Name Here;unfold YZc in Name;apply bool_decide_spec in Name;subst f.
exact(YiCb(Some en)input ctxt s0 k lower a u en o ev rec gc_m1 YbF site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YPs in Name;apply bool_decide_spec in Name;subst f.
exact(YiDE input ctxt s0 k lower a u s o ev rec gc_col site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YND in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(YiCd(Some s)s o ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(YiCO(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 YgO site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(YiCS(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 YgO site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QcOT.
Module QcOU.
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
Import Qcf QjF Qkg QyR QY Qkd Q9f QcLR QcLS QyZ QcLW QcLa QaJ Qap Qbp QaU QCF Qbn QjX QrR QaN QQ Qab Qai QJ Qac QcOR QcOT QcOQ Qaa QN QG QR9 QcN1 QcOL QcOS.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ysu YcT).
Lemma YiDG:Yj9 YKv(YFs YS4)prefix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiDH(w last:S)ret:evaluate(YhV,w)<>(Some(panSem.Return ret),last).
Proof.
unfold YhV;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate].
destruct(clock w=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[res|]z];[destruct res|];try discriminate.
destruct(negb _);discriminate.
Qed.
Definition YiDI base off(en o t:S)ev rec r:=exists h z w last v,reached YbF en YcT h/\qbb o ev rec h/\Yl t=Yl z/\
evaluate(YcT,h)=(r,z) /\reached YcT h YhV w/\YZ8 base off en o ev rec w/\
evaluate(YhV,w)=(v,last) /\Yl t=Yl last/\
((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Definition YiDJ(en o t:S)ev rec r:=YiDI ev 112 en o t ev rec r.
Theorem creation_launch_cell base off(en o t:S)ev rec r:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->
(YZ8 base off en o ev rec t \/exists h z,reached YbF en YcT h/\YZ8 base off en o ev rec h/\
evaluate(YcT,h)=(r,z) /\Yl t=Yl z) ->
(forall h,reached YbF en YcT h ->YiD8 base off o ev rec prefix h YS4) ->Yaf r ->YZ8 base off en o ev rec t \/YiDI base off en o t ev rec r.
Proof.
intros Me Fr Gap Loc Step0 Sites Flow.
destruct Step0 as[Done|(h&z&At& (Bank&Slot) &Rest&Exit)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaX v ->YZ8 base off en o ev rec pre).
{ intros pre v Prefix Good.
assert(Step:YZ8 base off h o ev rec pre).
{ refine(YiD7 base off h pre o ev rec _ v YS4 YiDG Mh Fr Gap Loc Bank(Sites h At)Prefix Good). }
exact(conj(proj1 Step)(eq_trans(proj2 Step)Slot)). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Ysu(Seq YhV(panLang.Return(panLang.Const(n2w 1))))w YcT h/\
reached YbF en(Seq YhV(panLang.Return(panLang.Const(n2w 1))))w/\
evaluate(Seq YhV(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgK _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDJ _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(Check z r Early Go)as(B&E);split;[exact(Yg6 o z t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory z);exact E. }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Check pre None Exec Logic.I)as(Ipre&Saved).
assert(Iw:YZ8 base off en o ev rec w).
{ split;[exact(Ypi o pre w ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory w);exact Saved. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;unfold YiDI;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiDH w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
Theorem YiDK input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yi9C ev en ->
(forall h,reached YbF en YcT h ->YTy prefix h(strlit "increment_nonce")Yi4D) ->qbb o ev rec en ->evaluate(YbF,en)=(r,t) ->Yaf r ->YiD5 en o ev rec t \/YiDJ en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Sources Tail Init Run Flow.
refine(creation_launch_cell ev 112 en o t ev rec r Me Fr Gap(or_introl(conj eq_refl eq_refl))
(YiDF input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low Me Fr Gap Sources Init Run Flow)_ Flow).
intros h At.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(path_mapped _ _ _ _ Me At)as Mh.
intros site f args Name Here;unfold YS4,YPs in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4Z(Some h)input ctxt s0 k lower a u h o ev rec site args D U P Site Rh Body Low Mh Fr Gap Here(Tail h At)).
- exact(Yi4a(Some h)input ctxt s0 k lower a u h o ev rec Ysu YcT site args D U P Site Rh Body Low Fr Gap Here).
Qed.
End QcOU.
Module QwO.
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
Import QHs QY Qkd QcMZ QcLc QyZ QcLW QaJ Qap QaU Qbn QrR QQY QQ Qab Qai QJ Qac QcOU QcOQ Qaa QN QG Qt7 QcN1 QjX.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YIJ(d:bool)(e:S)ev rec:=inputs92 d e ev rec/\
(forall h,reached(Yfj d)e YcT h ->forall w last ex,tail_active h ->reached YcT h YhV w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4e w) /\
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->Yi3Y e ev rec pre).
Definition YiDL d(e t:S)ev rec r:=r=Some(panSem.Return(ValWord(n2w 1))) /\
exists h z w last,reached(Yfj d)e YcT h/\qbb e ev rec h/\Yl t=Yl z/\
evaluate(YcT,h)=(r,z) /\reached YcT h YhV w/\YiD5 e e ev rec w/\
evaluate(YhV,w)=(None,last) /\Yl t=Yl last.
Theorem YiDM input ctxt s0 k lower(a u e en t:S)d ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->reached(Yfj d)e YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YIJ d e ev rec ->evaluate(YbF,en)=(r,t) ->Yaf r ->YiD5 e e ev rec t \/YiDL d e t ev rec r.
Proof.
intros D start U P Site Handler At Body Low Me Fr Gap((G&Tail) &Seeds&Setup)Run Flow.
destruct(YXS d e en(proj1 Me)At)as(pre&Exec&Eq).
destruct(Setup pre None Exec Logic.I)as((Banks&Buffer&_) &Entry).
pose proof(Yg6 e pre en ev rec Eq(conj Banks Buffer))as Init.
assert(Slot:Yj en ev 112=Yj e ev 112).
{ unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact Entry. }
pose proof(Yn _ _ _ _ _ _ Handler At)as R.
destruct(YiDK input ctxt s0 k lower a u en e t ev rec r D U P Site R Body Low(path_mapped _ _ _ _ Me At)Fr Gap(G en At)
(fun h V=>proj1(Tail h(Yn _ _ _ _ _ _ At V)))Init Run Flow)as[(Bt&End)|(h&z&w&last&v&V&Hbank&Zframe&Rest&Call& (Bw&Ptr) &Test&Exit&Cases)].
{ left;exact(conj Bt(eq_trans End Slot)). }
pose proof(Yn _ _ _ _ _ _ At V)as Rh.
destruct Cases as[(-> &Ret)|(-> &ex& ->)].
- right;split;[exact Ret|];exists h,z,w,last.
exact(conj Rh(conj Hbank(conj Zframe(conj Rest(conj Call(conj(conj Bw(eq_trans Ptr Slot))(conj Test Exit))))))).
- destruct(Yi4i input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ Rh Call))Body Low Fr Gap(Seeds h Rh w last ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Hbank))))Call Test)Bw Test)as(B&Keep).
left;split;[exact(Yg6 e last t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact(eq_trans Keep(eq_trans Ptr Slot)).
Qed.
End QwO.
Module QcOV.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QcLc QcLW.
Import Qh8 QbRW Qey Qi8 BBCall Qfr BBCopy Qqm QkF Qee QcLd Qb2 Qdb Qvp QY Qkd QcLx QcMh QcM1 QcMj QcMr QcMo QcMs QcMu QcMw QcMg QcLn QcMe QcLm Qjd Qav Qb0 Qan QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qaj QaM QcM Qwo QgB QcE3 Q0u QbEM QbEN Qcd Qet Quu QpP Qbx Qch Qa1 QQ QaK Qje Qjv Qab Qai QaE Qjj Qej Qer QdF QJ Qah Qv5 Qia Qct Qaa QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX QlA QCj Qvn Qve QtY Qt7 QcN1 QcN3 QcN4 QbRX.
Import QT Qbp Qf1 QcN5 QcLR QcLS QyZ Qac QjX Qau QbRM QbRS QtP QvK QkQ QcNN Qta QbV QbO QcO8 QbK QcN7 QB9 QcOH QcOK QcMZ QcLV Qzh QrR QcNY.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QDh QcNX QcOO QwO QY.
Definition YiDN(watch:option(word 64))(a w:RunState):=forall anchor,watch=Some anchor ->YvB w anchor/\Yj w anchor 32=Yj a anchor 32.
Definition YiDO(track:bool) (watch:option(word 64)) (a u:RunState)ev rec:=exists w mid,YiDN watch a w/\(track=true ->Yj w ev 112=Yj a ev 112) /\reached YA a YhV w/\qbb a ev rec w/\Yiw w ev/\
Yi9W w/\(forall anchor,YiAo a u anchor ->YvB w anchor) /\
(exists b,reached YA a(nonce_tail false)b/\
FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr")) /\
evaluate(YhV,w)=(None,mid) /\Yl u=Yl mid.
Definition YiDP:=YiDO false None.
Definition YiDQ(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBV a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBm a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBq a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y8(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaM x ev rec tail ->Yaz a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->forall z,YiAK a z ev rec(w2n op) ->u=set_locals(locals a)z ->YiDP a u ev rec ->YUX start a a u ev rec tail lower/\YiAq a u.
Theorem YiDR input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YzY start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->Y8 a ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yfj d)e ->reached QG.entry_call start(Yfj d)e ->Yl e=Yl a ->(pair_ready d e ev rec/\
forall h,reached(Yfj d)e YcT h ->YTy(before_mark Ysu YcT)h(strlit "increment_nonce")Yi4D/\
(forall w,reached YcT h YhV w ->Yiw w ev)) /\
YIJ d e ev rec/\
(forall h,reached(Yfj d)e YcT h ->tail_active h ->forall w last v,reached YcT h YhV w ->evaluate(YcT,h)=(Some(panSem.Return v),last) ->Yi9X h w).
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(YiAI input ctxt s0 k lower D M U P AWH Src)as H100.
pose proof(YiAH start lower M H100)as H99.
pose proof(YiAF input ctxt s0 k lower D M U P H99)as H98.
pose proof(YiAD start lower M H98)as GS.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9E a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
destruct(H100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(b1&p1&rows1&n1&bo1&arr1&tx1&log1&builder1&msg1&fence1&first1&_&_&_&Both).
intros d e Op Handler Root Ea.
assert(ScratchE:Yb5 e Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yi8b input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix&Sender).
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(Yfj d)e YbF en ->reached YbF en YgO w ->Yi50 w ev/\Yi53 w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0&Warm&Transport&ca&Arg&Owned).
destruct(Yi8Y input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y4H a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(Yfj d)e YbF en ->reached YbF en branch t ->
(branch=gc_col \/branch=YcT) ->Yi8u t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi92 input ctxt s0 k lower a u en t branch D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi93 w s ev(path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit(or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(Yn _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi58 w ev Mw Seed)|]].
exact(Yi5g input ctxt s0 k lower a u w ev D U P Site(Yn _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc&Seeds);split.
{ destruct(Yi8o d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h YcT AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi4j input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ AtH R))Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
split.
2:{ split;[|exact(proj2(Both d e Op Handler Ea))].
split;[exact Inputs|split].
- intros h AtH;exact(proj2(T h AtH)).
- exact(YiCx input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
split.
- split;[exact Prefix|exact(Yi9D input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs)].
- intros h AtH;split;[exact(proj1(proj2 Inputs h AtH))|].
intros w Sc.
refine(proj2(YiCe input ctxt s0 k lower a u e ev rec d
D U P Site Body Low Fr Gap Handler Inputs _ h w AtH Sc)).
intros en R.
destruct(YXS d e en(proj1 Me)R)as(pre&RunP&Eq).
pose proof(Prefix e None pre(reached_root _ _)I RunP Logic.I)as Ip.
split.
+exact(Yg6 e pre en ev rec Eq(conj(proj1 Ip)(proj1(proj2 Ip)))).
+exact(YiCi input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))en R).
Qed.
Theorem YiDS input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YzY start lower ->YiDQ start lower ->YiCK start lower.
Proof.
intros D start U P AWH Src Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eop:w2n op=240 \/w2n op=245)by(cbn[List.In]in I;intuition congruence).
clear I;assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)))by(intros[K V];exact(Skip(conj(or_intror K)V))).
pose proof(YiDR input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb)as Ready.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Start:forall d,w2n op=(if d:bool then 245 else 240) ->forall z,YiAK a z ev rec(if d then 245 else 240) ->u=set_locals(locals a)z ->YiDP a u ev rec).
{ intros d Op z(e&value&t&h&last&Handler&Ea&Hrun&Ez&AtH&Ih&Rlast&Et)Exit.
assert(Decl:Yi(YaA(if d then 245 else 240))=Yfj d)by(destruct d;reflexivity).
rewrite Decl in Handler,AtH.
pose proof(Yn _ _ _ _ _ _ Handler AtH)as Reach.
pose proof(proj2(proj1(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea))h AtH)as(SeedN&Fits).
destruct(Yi9G input ctxt s0 k lower a u h last a ev rec _ D U P Site Reach Body Low Fr Gap SeedN Ih Rlast)as(w&mid&Sc&Iw&Call&Last).
pose proof(proj2(proj2(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea))h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiAo a u anchor ->YvB w anchor).
{ intros anchor Seed.
assert(Final:Yl u=Yl last)by(rewrite Exit;change(Yl z=Yl last);now rewrite Ez).
pose proof(Seed d e h ev rec w last Handler Ea AtH Ih Sc Rlast Final)as Contract.
exact(YiAn anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Bad;discriminate Bad|];refine(conj(Yn _ _ _ _ _ _ Reach Sc)(conj Iw(conj(Fits w Sc)(conj Index(conj Row(conj _(conj Call _))))))).
{ exists b;exact(conj(Yn _ _ _ _ _ _ Reach Rb)Fb). }
rewrite Exit;change(Yl z=Yl mid);now rewrite Ez,Et. }
destruct Eop as[E|E].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(YiAL start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>proj1(proj1(Ready false e E Rl Re Fe)))Body)as[Ok|(z&Hit&Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start false E z Hit Exit))].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(YiAM start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>proj1(proj1(Ready true e E Rl Re Fe)))Body)as[Ok|(z&Hit&Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start true E z Hit Exit))].
Qed.
End QcOV.
Module QcOW.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Q0m Qpi QY QU QWN QaJ Qap QEr QaU QRl Qbn QrR QpP QQ Qbk Qab Qai QJ Qac QwO QcOQ QVx QN QG QkJ Qt7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Theorem YiDT input ctxt s0 k lower(a u e t:S)d ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YIJ d e ev rec ->evaluate(Yfj d,e)=(r,t) ->Yaf r ->YiD5 e e ev rec t \/
((exists v,r=Some(panSem.Return v)) /\YiDL d e t ev rec(Some(panSem.Return(ValWord(n2w 1))))).
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Ctx Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YPv e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ left;destruct(proj2(proj2 Ctx)t _ Early eq_refl)as((B&Pl&_) &Ptr);exact(conj(conj B Pl)Ptr). }
set(en:=set_locals ls(dec_clock caller))in*.
pose proof(fun result=>YiDM input ctxt s0 k lower a u e en mid d ev rec result D U P Site Handler At Body Low Me Fe Gap Ctx)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- destruct(Step _ Throw eq_refl)as[(B&Ptr)|(Bad&_)];[|discriminate Bad].
left;split;[exact(Yg6 e mid t ev rec Back B)|].
unfold Yj;rewrite(f_equal memory Back:memory t=memory mid);exact Ptr.
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QWN.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B&Ptr)|(Eq&h&z&v&last&Visit&Hbank&Zframe&Rest&Reach&W&Test&Exit)].
+left;pose proof(Yg6 e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YQ _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
split.
*apply(Yg6 e w t ev rec Back).
split;[exact(YMK post w e ev rec _ 1 _ started_tail_checked Mp Fe Gap Bp Tail Go)|].
exact(proj2(Ysz _ post w ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)Tail Go)).
*destruct(Y6F post ev rec Fe Gap(proj1 Bp))as(Cls&_&Words&Apart&_).
unfold Yj;rewrite(f_equal memory Back:memory t=memory w).
rewrite(YfAr _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact Ptr.
+injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2q post w _ Hs Tail)as(ret& ->).
right;split;[exists ret;reflexivity|].
split;[reflexivity|];exists h,z,v,last.
assert(Final:Yl t=Yl mid).
{ rewrite Back,(QEr.started_skip post w ret Hs Tail);exact F. }
exact(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj W(conj Test(eq_trans Final Exit)))))))).
Qed.
End QcOW.
Module QcOX.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QY QT QU QbEY Qe5 Qb0 QaJ Qap Qf1 Qaj QQ Qbk Qab Qai QaE QJ Qac Qah QcOW QwO QVx Qil QN QG Qat Qgx Qt7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YiDU input ctxt s0 k lower(a u:S)op ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->
(forall(d:bool)h,op=(if d then 245 else 240) ->reached YA a(Yfj d)h ->Yl h=Yl a ->YIJ d h ev rec/\
(YiDL d h u ev rec(Some(panSem.Return(ValWord(n2w 1)))) ->Yj u ev 112=Yj h ev 112)) ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yi(YaA op)=Yfj d)by(rewrite Kind;destruct d;reflexivity).
pose proof(YiN YA a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ a(n2w op))=Yh)by exact(proj1 M).
destruct(Y6F a ev rec Fe Gap Sx)as(_&Hand&_).
destruct(YaL YI YA a)as(kk&W).
destruct(Yha a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(Yfa1 _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(Ctx&Normal).
assert(Back:Yl(set_locals(locals a)z)=Yl t')by exact HEnd.
assert(Slot:Yj h ev 112=Yj a ev 112)by(unfold Yj;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite<-Slot.
destruct(YiDT input ctxt s0 k lower a _ h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap Ctx HRun Logic.I)as[(_&Eq)|(_&Live)].
+unfold Yj;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t');exact Eq.
+apply Normal.
destruct Live as(Ret&b&y&w&last&At&Bh&Ez&Hit&Bw&Start&Test&End).
split;[exact Ret|];exists b,y,w,last.
exact(conj At(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(Yfa2 _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(YiDT input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)as[(((St&_) &_) &Keep)|((v&Bad) &_)];[|discriminate Bad].
assert(Slot:Yj z ev 112=Yj a ev 112).
{ unfold Yj in Keep|-*;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),Keep,(f_equal(@memory 64 _)En:memory h=memory a);reflexivity. }
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yep t' z ev rec MGz St)as Sz.
pose proof(YQ _(YaZ a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcOX.
Module QcOY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeZ QkY QT QU Qak QFu QAn QJ Qac Qah QN QaY QNi.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDV(s t:S)ret parent prev msg:YXd s parent prev msg(n2w 2) ->evaluate(Yi guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists en last z,reached(Yi guestFn_start_child)s YfK en/\
YXd en parent prev msg(n2w 2) /\evaluate(YfK,en)=(Some(panSem.Return ret),last) /\
Yl t=Yl last/\
reached(Yi guestFn_start_child)s Ygi(YjB s) /\
evaluate(Ygi,YjB s)=(None,z) /\en=z/\Y69 s en.
Proof.
intros Bind Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in Body end.
assert(B:YXd u parent prev msg(n2w 2)).
{ destruct Bind as(C&Ev&Rec&Msg&Kind);unfold YXd,u,Ya;cbn[set_var set_locals code globals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct start_setup_checked as(A&N).
destruct(YdBl _ _ _ _ _ _ _ _ _ A B Body)as(u1&Step1&B1&T1).
destruct(YMm _ _ _ _ _ _ _ T1)as(Guard&T2).
destruct(YdBl _ _ _ _ _ _ _ _ _ N B1 T2)as(en&Step3&B3&T3).
exists en,z,u1;split.
2:{ refine(conj B3(conj T3(conj eq_refl(conj _(conj Step1 _))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run].
- change(evaluate(panLang.Skip,u1)=(None,en))in Step3;rewrite evaluate_eqn in Step3;injection Step3 as<-.
split;[reflexivity|].
change(evaluate(Ygi,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,u1))in Step1.
apply Yghx;[exact(proj2(proj2(proj2(proj2 Bind))))|].
rewrite evaluate_eqn in Step1;cbn[Ygi Yi guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,(proj2(proj2(proj2(proj2 Bind))))in Step1;exact Step1. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Step1)]|apply(seq_right_run _ _ u1 u1);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;change(evaluate(panLang.Skip,u1)=(None,u1));rewrite evaluate_eqn;reflexivity]|exact(seq_right_run _ _ _ _ Step3)].
Qed.
End QcOY.
Module QcOZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbem QkY Qgw QT QU QIo QcLc QyZ Qb0 QcOY QFu QxW QAn QJ Qac Qah Qbm Qaa QN QNi QcN7 Qee Qhe Qb6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDW(s t:S)ev rec:code s=Yh ->Yi9W s ->Yaz s ev rec ->evaluate(YhV,s)=(None,t) ->exists msg en z caller last rv,(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals s)key) /\
Yi9W en/\Ya en(strlit "kind")(n2w 2) /\
(forall key,key=strlit "cm" \/List.In key YfI ->FLOOKUP(locals caller)key=FLOOKUP(locals en)key) /\
reached YhV s Ygi en/\Yl en=Yl s/\
evaluate(Ygi,en)=(None,z) /\caller=z/\
reached YhV s YfK caller/\YXd caller ev rec msg(n2w 2) /\
evaluate(YfK,caller)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\YiZ caller(strlit "csnap"::YfI).
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp) ((Ev&Rec&_) &_)Run.
destruct(Yc5 s t None _ _ Run)as(p&ls&rt&rv&fin&Entry&Body&Exit&_).
assert(At:reached YhV s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
destruct Entry as(vs&A&L&_).
pose proof(Yb6H s vs p ls rt C L)as Sc.
change(extra.OPT_MMAP(eval s)Qbem.create_args=Some vs)in A.
cbn[Qbem.create_args extra.OPT_MMAP eval]in A;rewrite Cm,Ms,Fs in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yh(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yi guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
subst ls.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Bind:YXd entry ev rec m(n2w 2)).
{ exact(conj C(conj Ev(conj Rec(conj eq_refl eq_refl)))). }
destruct(YiDV entry fin rv ev rec m Bind Body)as(caller&last&z&Hit&B&RunO&End&Pre&RunP&Data&Snap&Names).
assert(Keys:YiZ caller(strlit "csnap"::YfI)).
{ intros key[<-|In];[exact Snap|].
destruct(Sc key In)as(w&H);exists w;unfold Ya;rewrite Names by auto;exact H. }
exists m,(YjB entry),z,caller,last,rv.
split.
{ intros key[-> | ->];rewrite Names by(right;right;cbn;tauto);[symmetry;exact Ms|symmetry;exact Fs]. }
split.
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
destruct(YnG s(YjB entry)bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts&Ks).
refine(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell(conj Ks(conj From _))))))).
refine(conj _(conj eq_refl(conj eq_refl(conj Room(conj Sp Fp))))).
destruct Read as[Sep|R];[now left|right].
exact(Yca s(YjB entry)_ _ _ _ _ _(Ya4 s(YjB entry)bs tx msg fence first eq_refl)R). }
split;[reflexivity|split].
{ intros key In;rewrite Names by tauto.
destruct In as[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity. }
exact(conj(Yn _ _ _ _ _ _ At Pre)(conj eq_refl(conj RunP(conj Data(conj(Yn _ _ _ _ _ _ At Hit)(conj B(conj RunO(conj(eq_trans Exit End)Keys)))))))).
Qed.
End QcOZ.
Module QcOa.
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
Import Qhe Qb6 QY QU QIo QcN7 Qac QcNW QDh QN.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YiDX(s en:S)anchor:Yl en=Yl s ->Yi9W en ->YvB s anchor ->YvB en anchor.
Proof.
intros Frame(_&_&_&_&_&_&_&_&_&_&_&_&m&_&_&sp&fp&_&_&_&Cm&_&_&_&_&Ms&Fs&Room&Sp&Fp)
(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&cm&ca&sender&_&_&T&J&Floor&_&Addr&New&Sent&Read&_&_&_&Ptr&_).
pose proof(f_equal globals Frame:globals en=globals s)as G.
pose proof(f_equal memory Frame:memory en=memory s)as W.
rewrite<-G,Sp in Ptr;injection Ptr as<-.
destruct(YnG s en bs pl rows n bo arr tx log builder anchor fence first ca Frame T New)as(Te&Ke).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Te(conj _(conj Floor(conj Cm(conj _(conj Ke(conj _(conj _(conj Ms(conj Fs(conj Room(conj Sp Fp)))))))))))).
- now rewrite G.
- unfold Yj;rewrite W;exact Addr.
- unfold Yj;rewrite W;exact Sent.
- destruct Read as[Sep|R];[now left|right].
exact(Yca s en _ _ _ _ _ _(Ya4 s en bs tx anchor fence first Frame)R).
Qed.
End QcOa.
Module QcOb.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf2 Qbez Qgw QT QU QIo QcOV QaJ Qap Qaj QjX QrR QQ QcOZ Qab Qai QAn QJ Qac Qaa QN QG QNi Qau QB9 QyZ QcN7 Qzh QDh QcNX QcOa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiDY(a caller:S) :=exists b w,reached YA a(nonce_tail false)b/\reached YA a YhV w/\
FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr") /\
FLOOKUP(globals w)(strlit "frame_mem_ptr")=FLOOKUP(locals w)(strlit "child_mem_mark") /\
(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals w)key).
Import QY.
Definition YiDZ(track:bool) (watch:option(word 64)) (a u:S)ev rec:=exists msg caller last rv,YiDN watch a caller/\(track=true ->Yj caller ev 112=Yj a ev 112) /\
reached YA a YfK caller/\YXd caller ev rec msg(n2w 2) /\
YiDY a caller/\(forall anchor,YiAo a u anchor ->YvB caller anchor) /\
Yi9W caller/\Y8 caller/\qbb a ev rec caller/\Yiw caller ev/\
evaluate(YfK,caller)=(Some(panSem.Return rv),last) /\Yl u=Yl last/\
exists entry opened frame ready,reached YA a(Yi guestFn_frame_open)entry/\
Ya entry(strlit "msg")msg/\Ya entry(strlit "kind")(n2w 2) /\Yl entry=Yl caller/\
evaluate(Yi guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\
reached YA a YmI ready/\Yl ready=Yl opened/\
YiZ ready(strlit "csnap"::YfI) /\locals ready=locals caller/\
evaluate(YmI,ready)=(Some(panSem.Return rv),last).
Definition YiDa:=YiDZ false None.
Theorem YiDb track watch input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YiDO track watch a u ev rec ->YiDZ track watch a u ev rec.
Proof.
intros D start U P Root DRun Cut Fe Gap(w&mid&Tracked&Slot&Rd&Iw&Fits&Index&Tagged& (b&Rb&Fb) &Call&End).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDW w mid ev rec(proj1 Mw)Index(proj1(proj1 Iw))Call)as(msg&en&z&caller&last&rv&Same&Seed&Kind0&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
pose proof(Yn _ _ _ _ _ _ Rd At)as Visit.
subst z.
assert(Fit:Yiw en ev)by(change(Yiw(Yl en)ev);rewrite Frame;exact Fits).
destruct(proj1(YiAh en)Seed)as(orig&Initial).
pose proof(YiAj orig input ctxt s0 k lower a u en caller a ev rec D U P Root(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit Initial Kind0 Names(Yg6 a w en ev rec Frame Iw)Pre Fit)as(ForOrig&Room&_).
pose proof(proj2(YiAh caller)(ex_intro _ orig ForOrig))as Launch.
assert(Base:Yi4b en).
{ destruct Seed as(bs&pl&rows&n&bo&arr&tx&log&builder&m&fence&first&cm&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,m,fence,first,cm,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind0(conj Cell K)))))). }
pose proof(Yi4c input ctxt s0 k lower a u en caller a ev rec D U P Root(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Base(Yg6 a w en ev rec Frame Iw)Pre)as(Iz&Keep).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite DRun).
assert(Origin:YiDY a caller).
{ exists b,w;refine(conj Rb(conj Rd(conj Fb(conj _ Same)))).
destruct Index as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&fp&_&_&_&_&_&_&_&_&_&Fp&_&_&FpG).
rewrite FpG,Fp;reflexivity. }
assert(AtCaller:forall anchor,YiAo a u anchor ->YvB caller anchor).
{ intros anchor H.
pose proof(YiDX w en anchor Frame Seed(Tagged anchor H))as StartRows.
exact(proj1(YiAj anchor input ctxt s0 k lower a u en caller a ev rec D U P Root(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit StartRows Kind0 Names(Yg6 a w en ev rec Frame Iw)Pre Fit)). }
exists msg,caller,last,rv;split.
{ intros anchor Pick.
destruct(Tracked anchor Pick)as(Row&Saved).
pose proof(YiDX w en anchor Frame Seed Row)as StartRows.
destruct(YiAj anchor input ctxt s0 k lower a u en caller a ev rec D U P Root(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit StartRows Kind0 Names(Yg6 a w en ev rec Frame Iw)Pre Fit)as(Final&_&WordKeep).
split;[exact Final|rewrite WordKeep;unfold Yj;rewrite(f_equal memory Frame:memory en=memory w);exact Saved]. }
split.
{ intro Yes;rewrite Keep;change(Yj(Yl en)ev 112=Yj a ev 112);rewrite Frame;exact(Slot Yes). }
refine(conj Visit(conj Bind(conj Origin(conj AtCaller(conj Launch(conj(YXH input ctxt s0 k lower _ a caller D U P Root Visit Time)
(conj Iz(conj Room(conj RunO(conj(eq_trans End Exit)_)))))))))).
destruct Bind as(C&_&_&Cm&Kind).
destruct(Ygip _ _ _ _ _ _ C Cm Kind Visit RunO)as(entry&opened&frame&ready&Ro&Msg&K&F&E&Rr&Fr&L&Rest).
exists entry,opened,frame,ready.
refine(conj Ro(conj Msg(conj K(conj F(conj E(conj Rr(conj Fr(conj _(conj L Rest))))))))).
unfold YiZ,Ya;rewrite L;exact Keys.
Qed.
Definition YiDc:=YiDb false None.
End QcOb.
Module QcOc.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsx QY Qgw QT Qa2 QU QcZ QaJ Qap QjX QQ Qab QAn QJ Qac Qah Qmv QcOb QN QkC QNi Qau QcN7 Qzh QDh QcNX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QY QcOV.
Definition YiDd(track:bool) (watch:option(word 64)) (a u:S)ev rec:=exists msg caller last rv,YiDN watch a caller/\(track=true ->Yj caller ev 112=Yj a ev 112) /\
reached YA a YfK caller/\YXd caller ev rec msg(n2w 2) /\
YiDY a caller/\(forall anchor,YiAo a u anchor ->YvB caller anchor) /\
Yi9W caller/\Y8 caller/\qbb a ev rec caller/\Yiw caller ev/\
evaluate(YfK,caller)=(Some(panSem.Return rv),last) /\Yl u=Yl last/\
exists entry opened frame ready,reached YA a(Yi guestFn_frame_open)entry/\
Ya entry(strlit "msg")msg/\Ya entry(strlit "kind")(n2w 2) /\Yl entry=Yl caller/\
evaluate(Yi guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\
reached YA a YmI ready/\Yl ready=Yl opened/\
YiZ ready(strlit "csnap"::YfI) /\locals ready=locals caller/\
evaluate(YmI,ready)=(Some(panSem.Return rv),last) /\
exists sp child cr mark mark2 entry0 final out,FLOOKUP(globals caller)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec/\
frame=ValWord child/\YH child/\w2n child+280<=w2n sp/\
FLOOKUP(globals opened)(strlit "cur_cont")=Some(ValWord cr) /\
Ya ready(strlit "child_mark")mark/\Ya ready(strlit "child_mem_mark")mark2/\
reached YA a(Yi guestFn_frame_start)entry0/\mapped entry0/\
globals entry0=globals opened/\(forall addr,~YI1 cr addr ->memory entry0 addr=memory opened addr) /\
YiM entry0 cr ev rec(n2w 2)msg/\
Yj entry0 cr 48=panSem.Word mark/\Yj entry0 cr 56=panSem.Word mark2/\
evaluate(Yi guestFn_frame_start,entry0)=(Some(panSem.Return out),final) /\
Yy u=Yy final.
Theorem YiDe track watch(a u:S)ev rec:mapped a ->YH ev ->w2n rec+104<=w2n ev ->YiDZ track watch a u ev rec ->YiDd track watch a u ev rec.
Proof.
intros Ma Fe Gap(msg&caller&last&rv&Tracked&Slot&Visit&Bind&Origin&Tagged&Launch&Arena&Q&Room&Run&Exit&en&opened&frame&ready&Ro&M&K&F&Open&After&AF&Scalars&L&Resumed).
exists msg,caller,last,rv;split;[exact Tracked|];split;[exact Slot|];refine(conj Visit(conj Bind(conj Origin(conj Tagged(conj Launch(conj Arena(conj Q(conj Room(conj Run(conj Exit _)))))))))).
exists en,opened,frame,ready;refine(conj Ro(conj M(conj K(conj F(conj Open(conj After(conj AF(conj Scalars(conj L(conj Resumed _)))))))))).
destruct Bind as(C&Ev&Prev&_).
destruct Arena as(hp&fp&sp& (_&Fe0&Se0) &_&_&Floor&Low&_).
destruct(YeX caller ev rec(proj1(proj1 Q)))as(top&H&_&Le).
rewrite Se0 in H;injection H as<-.
pose proof(f_equal globals F:globals en=globals caller)as G.
rewrite<-G in Ev,Prev,Fe0,Se0.
pose proof(path_mapped _ _ _ _ Ma Ro)as Me.
destruct(Y5z en opened ev fp sp frame(proj1 Me)Ev Fe0 Se0 Floor Low ltac:(lia)Fe Open)as(child& -> &Fr&End&_).
destruct(Y3g en opened ev rec(n2w 2)msg _(proj1 Me)Ev Prev K M Open)as(c&cr& [= <-] &_&Cur&OldLink).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Lready:YiM ready cr ev rec(n2w 2)msg)by(change(YiM(Yl ready)cr ev rec(n2w 2)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(YhBH YA a ready last cr ev rec(n2w 2)msg mark mark2 rv
After(path_mapped _ _ _ _ Ma After)CurR Lready W1 W2 Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Keep&Link&A&B&Body&Fin).
exists sp,child,cr,mark,mark2,entry,final,out.
rewrite G in Se0.
refine(conj Se0(conj Le(conj eq_refl(conj Fr(conj End(conj Cur(conj W1(conj W2(conj LocalStart(conj Men _)))))))))).
refine(conj _(conj _(conj Link(conj A(conj B(conj Body _)))))).
- rewrite Ge;exact(f_equal globals AF).
- intros addr Away;rewrite Keep by assumption;rewrite(f_equal memory AF:memory ready=memory opened);reflexivity.
- change(Yy(Yl u)=Yy final);rewrite Exit;exact Fin.
Qed.
Definition YiDf:=YiDe false None.
End QcOc.
Module QcOd.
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
Import QcNV Qhe QbfS Qee QCu QY QU Qvc QcN7 QN Qbo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDg(s en:S)msg hp:table_heap_frame s en hp hp ->FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->Yj en msg off=Yj s msg off) ->Ya s(strlit "cm")msg ->Yi9W s ->Ygjz en msg/\exists key,YiAb en msg key.
Proof.
intros Frame J Cells Cm(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&m&recipient&sender&sp&fp&
(R&Ix&Fld&Links) &Log&Mark&Name&Recv&B&Send&A&_).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as<-.
pose proof(Yse s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yca s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxy s en bs tx anchor fence first hp hp Frame X Y)). }
split.
2:{ exists recipient;split;[rewrite Cells by lia;exact Recv|].
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender.
split;[exact Tables|split;[now rewrite J|split;[exact Mark|split;[rewrite Cells by lia;exact Send|split;[exact(Lift sender A)|]]]]].
refine(Yca s en _ _ _ _ _ _ _ B).
intros X Y;exact(proj1(Yxy s en bs tx anchor fence first hp hp Frame X Y)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact Tables|].
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj(Lift sender A) (Lift recipient(or_intror B)))))).
Qed.
End QcOd.
Module QcOe.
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
Import ListNotations.
Import Qc0S Qc0B QB9 Qc0M QY QU QyZ QaJ QZ Qap QaF QbK QAn QJ QaV Qac Qby QcOb Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDh(start d t s last:S)ev(rec:word 64)child cr sp fp rv lower:reached QG.entry_call start YA d ->evaluate(YA,d)=(None,t) ->lower<=clock t ->reached YA d YfK s ->evaluate(YfK,s)=(Some(panSem.Return rv),last) ->Yl t=Yl last ->YiDY d s ->YH ev ->w2n rec+104<=w2n ev ->Yad s ev ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->Yj t cr 48=panSem.Word sp ->Yj t cr 56=panSem.Word fp ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->YhOX t child cr ->YhOp start d t ev lower.
Proof.
intros Root Run Time Visit Call Exit(b&w&Rb&Rw&Fbw&W&Names)Fr Gap(p&Ptr&Base&Len&Fit)Fp Sm Fm Cur S48 S56 Upper Ready _ r Cr.
rewrite Cur in Cr;injection Cr as<-.
unfold Ya in Sm,Fm.
rewrite Names in Sm,Fm by auto.
rewrite Fm in W;rewrite W in Fbw;rewrite Fp in Ptr;injection Ptr as<-.
assert(Cut:forall q y,reached YA d q y ->clock t<=clock y).
{ intros q y Hit;pose proof(YaO _ _ _ _ Hit)as L;rewrite Run in L.
destruct(evaluate(q,y))as[o v]eqn:E;exact(N.le_trans _ _ _ L(evaluate_clock _ _ _ _ E)). }
split.
- exists(nonce_tail false),b,YfK,s,last,rv.
pose proof(YaO _ _ _ _ Visit)as TL;rewrite Run,Call in TL.
refine(conj(or_intror eq_refl)(conj Rb(conj(N.le_trans _ _ _ Time(Cut _ _ Rb))
(conj(or_intror eq_refl)(conj Visit(conj Call(conj(N.le_trans _ _ _ Time TL)(conj(f_equal globals Exit:globals t=globals last)_)))))))).
assert(Mark:Yaa(memory t)cr 56=fp)by(change(theWord(Yj t cr 56)=fp);now rewrite S56).
rewrite Mark;split;[exact Fbw|split;[exact Fp|]].
assert(Fields:forall i,i<=40 ->Yaa(memory t)ev i=Yaa(memory s)ev i).
{ intros i Bound;unfold Yaa;rewrite Upper;[reflexivity|].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YhOB;rewrite !Fields by lia;auto.
- split.
+refine(YhOo start d t t cr _ _ _(reached_root _ _)Run eq_refl _).
exists sp,fp;split;[exact S48|split;[exact S56|]].
exists YhV,w,YfzQ;refine(conj(Yn _ _ _ _ _ _ Root Rw)(conj _(conj(Cut _ _ Rw)(conj Sm Fm)))).
split;reflexivity.
+intros c A;pose proof(proj1(proj1 Ready))as B;unfold YF in A,B;rewrite B in A;now injection A as<-.
Qed.
End QcOe.
Module QcOf.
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
Import ListNotations.
Import QQF Qc0x QbfT QbfS QY QT Qag Qa2 QU QcOd Qgq Qh5 Qcx QcZ QaJ QZ QaiM QbD Qap QjW Qbg QaF QbK Qaj QbG QjX QQ QbS QiZ Qgp Qx9 Qo1 Qab Qai QAn QJ QoD QcOc QiW Qkl Qaa QN QG Qd3 Qxv Qae Qau Qhe QcOe Qc0M Qc0S Qac Qah Qzh QcNY QcNV QcNW QDh QcNX Qbo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDi track watch input ctxt s0 k lower(d t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YA d ->mapped d ->YH ev ->w2n rec+104<=w2n ev ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(YA,d)=(None,t) ->YiDd track watch d t ev rec ->
(track=true ->Yj t ev 112=Yj d ev 112) /\
(forall anchor,watch=Some anchor ->Yj t anchor 32=Yj d anchor 32) /\
YhOp(set_clock k s0)d t ev lower/\Yd1 d t ev rec/\
(exists caller,reached YA d YfK caller/\qbb d ev rec caller/\Yiw caller ev/\
(forall i,i<280 ->Yj t ev i=Yj caller ev i)) /\
YiAq d t/\exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiM t cr ev rec(n2w 2)msg/\Yad t child.
Proof.
intros D Root Md Fr0 Gap0 U Pairs Time Run(msg&s&last&rv&Tracked&Slot&Visit& (Cs&Ev&Old&Cm&_) &Origin&Tagged&Launch&Arena&Q&Fits&Call&Exit&en&opened&frame&ready&Ro&M&K&F&Open&After&AF&Scalars&L&Resumed&sp&child&cr&mark&mark2&entry&final&out&Sp&Le& -> &Fr&End&Cur&W1&W2&LocalStart&Men&Gentry&Keep&Link&Cell48&Cell56&Body&Final).
pose proof(path_mapped _ _ _ _ Md Visit)as Ms.
pose proof(path_mapped _ _ _ _ Md Ro)as Me.
pose proof Launch as(_&_&_&_&_&_&_&_&_&_&_&_&m&_&_&top&_&_&_&_&Name&_&_&_&_&_&_&Size&Sc&_).
unfold Ya in Name;rewrite Cm in Name;injection Name as<-.
rewrite Sp in Sc;injection Sc as ->.
destruct Arena as(hp&fp&st& (Hp&Fp&St) &Ord).
rewrite Sp in St;injection St as<-.
pose proof Ord as(_&Limit&Floor&Low&_).
pose proof(f_equal globals F:globals en=globals s)as Gen.
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen;auto).
pose proof P as(_&Fe&Se).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt top);lia).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite Gen).
assert(Cont:Yqo en)by(exists rec;now rewrite Gen).
assert(Em:Ybh en).
{ destruct Q as((((_&_&Emp&_) &_) &_) &_);unfold Ybh;rewrite Gen;exact Emp. }
pose proof(YGE en opened ev msg fp msg _(ValWord child)Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr0& [= <-] &Act&Cur0&Bottom&Gap&Placed&_).
rewrite Cur in Cur0;injection Cur0 as<-.
destruct(YTD en opened ev(n2w 2)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 2)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[reflexivity|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal memory F:memory en=memory s);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj s msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(Registered:forall key,List.In key Yyc ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).
{ intros key In.
pose proof(proj1(forallb_forall _ _)opening_registered key In)as Qr;apply andb_true_iff in Qr as[C H].
rewrite Gentry,(Yar key _ C(Yi guestFn_frame_open,en) (proj1 Me)H _ _ Open);exact(f_equal(fun g=>FLOOKUP g key)Gen). }
assert(TableFrame:table_heap_frame s entry hp hp).
{ constructor.
*exact Hp.
*unfold Yo;rewrite Gentry;exact Ho.
*exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
*exact(conj(N.le_refl _)Limit).
*exact(Registered _(or_intror(or_introl eq_refl))).
*exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
*now rewrite(proj2 Men),(proj2 Ms).
*rewrite(reached_byte_order _ _ _ _ LocalStart),(reached_byte_order _ _ _ _ Visit);reflexivity.
*intros a Small;rewrite Keep,(Heap a ltac:(lia)),(f_equal memory F:memory en=memory s);[reflexivity|].
intros(i&I& ->);rewrite Yq in Small by lia;lia. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal")).
{ assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbI _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen;reflexivity. }
pose proof(YiDg s entry msg hp TableFrame Journal(fun i I=>Fields i ltac:(lia))Cm Launch)as Seeds.
destruct Seeds as(Rows&key&Seed).
assert(Paid:Yyw entry child cr msg).
{ split;[exact Rows|]. split.
2:{ destruct(YfTO en opened ev(n2w 2)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YtJ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV3 en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygk4 input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Paid Body)as(Ef&CurF&Watch&_&Pointer).
assert(Upper:forall a,w2n rec<=w2n a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal fst Final:memory t=memory final),Watch;[apply HighCell;lia|].
split;[right;lia|intro Bad;subst a;rewrite Yq in H by lia;lia]. }
pose proof(proj1(proj2 Fr0))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
{ intro Yes;unfold Yj;rewrite Upper by(rewrite Off by lia;lia);exact(Slot Yes). }
assert(Posted:forall anchor,YvB s anchor ->
(exists bs tx fence first,Ycb t bs tx anchor fence first key) /\Yj t anchor 32=Yj s anchor 32).
{ intros anchor AtLaunch.
pose proof(YiAg s msg anchor Cm AtLaunch)as StartRows.
pose proof(YiAd s entry msg anchor hp TableFrame Journal(fun i I=>Fields i ltac:(lia))StartRows)as RowsAtEntry.
pose proof(YiAe input ctxt s0 k lower d t entry final child cr msg key out anchor
D U Pairs Root Run Time LocalStart Ev' Cur' Fr Bottom Gap Ptr(proj1(proj2 Paid)) (proj2(proj2 Paid))RowsAtEntry(proj1 Seed)Body Final)as(Key&WordKeep).
split;[exact Key|exact(eq_trans WordKeep(YiAf s entry msg anchor hp TableFrame StartRows))]. }
split.
{ intros anchor Pick;destruct(Tracked anchor Pick)as(Row&Saved).
exact(eq_trans(proj2(Posted anchor Row))Saved). }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YhOa input ctxt s0 k lower en opened entry final ev(n2w 2)msg fp msg _ child cr out
D Init(Yn _ _ _ _ _ _ Root Ro)Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Gentry Keep(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Ptr(or_intror Paid)U Pairs(N.le_trans _ _ _ Time Cl)Body)as Bank.
unfold Ya in W1,W2;rewrite L in W1,W2.
pose proof Launch as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&saved&_&_&_&_&_&_&_&_&_&Mk&_&_&Fm).
unfold Ya in Mk;rewrite W2 in Mk;injection Mk as<-.
refine(YiDh _ d t s last ev rec child cr mark mark2 rv lower Root Run Time Visit Call Exit Origin Fr0 Gap0(proj2 Q)Fm W1 W2 _ _ _ Upper(YhOZ final t child cr Final Bank)).
- rewrite(f_equal snd Final:globals t=globals final);exact CurF.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y4Y child cr cr 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell48.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y4Y child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell56. }
split.
{ intros a H;rewrite Upper;[exact(proj2(proj1 Q)a H)|].
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Off by lia;lia|lia]. }
split.
{ exists s;refine(conj Visit(conj Q(conj Fits _)));intros i I;apply Upper;rewrite Off by lia;lia. }
split.
{ exists child,cr,msg,key.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split.
{ unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y4Y child cr cr 16 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj1(proj2(proj2 Link))). }
split.
{ change(Yj t child 112=panSem.Word msg).
unfold Yj;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
assert(High:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yq by lia;lia).
split.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y4Y child cr cr 40 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj2(proj2(proj2 Link))).
- split.
+unfold Yj;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact(proj1 Seed)|].
split;[now right|intro Bad;rewrite Bad,Yq in High by lia;lia].
+split;[exact High|].
intros anchor Site.
exact(proj1(Posted anchor(Tagged anchor Site))). }
exists child,cr,msg.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i I Ne;unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y4Y child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold YiM;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia.
- destruct(YdbP en opened ev(n2w 2)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
assert(Buf:Yad entry child).
{ refine(YiV opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold YmO in I;apply Above;rewrite Yq by lia;lia. }
pose proof(Yn _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yem final t child Final _).
assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
exact(proj2(proj2(YhPZ input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
End QcOf.
Module QcOg.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLP QbI QkL QbbZ QMK QU7 Qhe Qyf QNP Qee Qb6 QeH QT QU QcLe Qkd QcMm QcND QcNA QcMi QcMr Qb3D Qan QaJ QZ Qap QaF Qvc QgB Quu QQ QbS Qa6 Qbk Qab QBm Q6i Qai QJ QcNX Qaa QN QdC QG Qae Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Opaque evaluate Yh dispatcher guestAst.
Import extra.
Import ListNotations.
Definition YiDj msg(d s:S):=exists bs pl rows n bo arr tx log builder fence first ca sender ev sp,w2n YG<=w2n bs/\YdR s bs pl rows n bo arr tx log builder msg fence first/\
Ycb s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\
Yak bs tx/\YH ev/\YF s ev/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\
Ybv s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).
Lemma YiDk msg(d s t:S)ev:YiDj msg d s ->YF s ev ->gas_step s t ev ->YZz s t ->YiDj msg d t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Y77 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBT s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YR6 s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ylu bs tx msg fence first s t sender Pass Key).
+pose proof(proj1 I)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct I as(R&Reads&Fields&Links).
refine(Yse s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
Lemma YiDl msg input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiDj msg d s ->QJ.entry_call s(strlit "is_account_alive")QU7.YnY b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->YiDj msg d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4l input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Yca en z bs tx msg fence first ca Pass(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfp z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yca z q bs tx msg fence first ca(Ya4 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Y5M en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ylu bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya4 z q _ _ _ _ _ eq_refl X(Pass X(Ya4 s en _ _ _ _ _ eq_refl X R))).
- refine(Yel z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(Yi9i input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
Lemma YiDm msg input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiDj msg d s ->QJ.entry_call s(strlit "account_deployable")QU7.YnY b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->exists child,YH4(set_var(strlit "deployable")val(set_locals(locals s)z))child msg.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya4 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8s input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created)
(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9c input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created)
(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:QkL.YeT s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya4 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yel z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YR6 s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Ylu bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Theorem YiDn msg input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbF en branch t ->(branch=gc_col \/branch=YcT) ->
(forall w s,reached YbF en YgO w ->evaluate(YtS,w)=(None,s) ->YiDj msg a s) ->exists child,YH4 t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8n en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgaC,YgaG in E,Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YQ _ _ _ _ Warm Mw)as Ms.
destruct(Ye62 _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiDl msg input ctxt s0 k lower a s z b ls rt v D U P(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi91 ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiDk msg a q x ev Post Active Gas Names)as X.
unfold YGc in PathX,Reach.
destruct(Ye62 _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3D.YSE _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiDm msg input ctxt s0 k lower a x last p l ty val D U P(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcOg.
Module QcOh.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qjh QbI QZc QU7 Qhe QXT QbdW Qbfb Qee Qb6 Qkg QY QT QU Qkd QcM3 Q6I QL9 QcNF QcM1 QcMj QcMc QyZ QcLl QcMd QcLm Qlx Qjn Qan Qcx QaJ QZ Qap QS1 QFy QaF Qaj Qvc QgB QjX Quu Qsi QQ QbS Qa6 Qab QBm QZd QVS Q6i Qai Qbl QJ Qac Qah QcNX QcOg Qby Qaa QN QdC QG Qae Qbo Qt7 Qa5.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Definition YiDo msg(a s:S)ev:=exists bs pl rows n bo arr tx log builder fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152/\YjQ s msg 152/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca/\
YdR s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yak bs tx/\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\
Ybv s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Lemma YiDp msg(a s t:S)ev:mapped s ->YiDo msg a s ev ->evaluate(YtS,s)=(None,t) ->YiDj msg a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(Y7b s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Yi4y s t ev(Yaa(memory s)ev 168)ca M K Ev(conj(Ycg s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
pose proof(Yi9s s t ev bs pl rows n bo arr tx log builder msg fence first ca
M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(conj(Ylu bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin),
(YWB en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(YWB en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
Theorem YiDq input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YJF a h ev bs tx msg fence first ->reached YbF h YgO w ->Yi50 w ev/\
(forall ca,Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjQ h msg 152 ->YiDo msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkQ h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8S h x ev Fr Clear)as Outer.
destruct(YBT h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylu bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YGz true x tx addr).
{ destruct(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Yf5 x bs tx addr(proj2(proj2 Ix))(Yi5h x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfp x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ylu bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya4 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi6D input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfp z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi51 w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjQ w msg 152).
{ apply(Y4H z w msg Frame);apply Linked;apply(Y4H x c msg eq_refl).
refine(Yi5v h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Ys7 c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8T Yi8V warming_closed YbF warming_spine h w YgO(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YelY(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yca z w bs tx msg fence first ca(Ya4 z w _ _ _ _ _ Frame)
(Yca c z bs tx msg fence first ca Move(Yca x c bs tx msg fence first ca(Ya4 x c _ _ _ _ _ eq_refl)
(YR6 h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YKR c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ylu bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya4 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yo x hp);unfold Yo;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Yse h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yel z w _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi3t input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(YZd input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YIW input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
Definition YiDr(a u:S)msg:=forall(second:bool)e h ev rec w last,reached YA a(Yfj second)e ->Yl e=Yl a ->reached(Yfj second)e YcT h ->qbb a ev rec h ->reached YcT h YhV w ->evaluate(YcT,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->Yl u=Yl last ->forall en,reached(Yfj second)e YbF en ->reached YbF en YcT h ->exists owner bs tx fence first ca,YJF a en owner bs tx msg fence first/\
Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjQ en msg 152.
Theorem YiDs input ctxt s0 k lower(a u:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YiDr a u msg ->YiAo a u msg.
Proof.
intros D start U P Site Run Low Sender second e h ev rec w last handler Handler Ea AtH Ih Sc Rlast Final.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
change(reached(Yfj second)e YcT h)in AtH.
destruct(Yi8o second e h(proj1 Me)AtH)as(en&Entry&Path).
pose proof(path_mapped _ _ _ _ Me Entry)as Men.
pose proof(Yn _ _ _ _ _ _ Handler Entry)as Gc.
destruct(Sender second e h ev rec w last Handler Ea AtH Ih Sc Rlast Final en Entry Path)as(owner&bs&tx&fence&first&ca&Tables&Addr&K&Link).
assert(Warm:forall b s,reached YbF en YgO b ->evaluate(YtS,b)=(None,s) ->YiDj msg a s).
{ intros b s Hit Body.
pose proof(proj2(YiDq input ctxt s0 k lower a u en b owner bs tx msg fence first
D U P Site Gc Run Low Men Tables Hit)ca Addr K Link)as Index.
exact(YiDp msg a b s owner(path_mapped _ _ _ _ Men Hit)Index Body). }
destruct(YiDn msg input ctxt s0 k lower a u en h YcT D U P Site Gc Run Low Men Path(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1(proj1(proj1 Ih))))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact Contract.
Qed.
End QcOh.
Module QcOi.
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
Import Qjh QbXi QHV QbhJ QT QU Qan Qaj Qm5 QgB QQ QbS Qab Qai QJ QnS Qaa Qbh QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Definition YiDt {F}(s:state 64 F)bs tx key:=YcL bs key \/
(Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key).
Theorem YiDu input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDt s bs tx key ->Ya s(strlit "addr")key ->YdR s bs pl rows n bo arr tx log builder msg fence first ->YGB bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yd6 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YoS s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Yf5 s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(YgRv input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Tx Bl Ka(proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YMa input ctxt initial k(Yi guestFn_get_account)s s t ret(YGB bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(YgRq bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Y2d bs pl rows n bo arr tx log builder msg fence first s u v A(YgRq bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Y2d bs pl rows n bo arr tx log builder msg fence first s u v A(YgRr bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(Y2d bs pl rows n bo arr tx log builder msg fence first s en last A(YgpF input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit At)U P Opt ltac:(lia)Sponge key(YnK s en tx 8 20 key Fr TxKey)
(YnK s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.
End QcOi.
Module QcOj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbXi Qxo QbNh Qee QPD Qx7 Qb5 QY QT QU Qnm Qb0 Qan QaJ Qap QaF Qf1 QbK QgB QaU Qrs Qsi QG6 QQ Qab Q0I Q7W QZd Qai Qao QJ Qac QcOi QnS Qaa QaI QN QG Qam QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiDv input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->w2n YG<=w2n bs ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(YiDt x bs tx key \/Yd6 x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yis x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct Query as[Query|K].
2:{ destruct(Yf5 en bs tx key(proj2(proj2 Ien))
(YCV x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx&Bl).
exact(proj1(proj2(YgRv input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Tx Bl Arg(proj1 Ien)))). }
assert(Q:YiDt en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YnK x en _ _ _ _ eq_refl Tx)(YnK x en _ _ _ _ eq_refl Bl)). }
destruct(YiDu input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien)as(_&Kept&_).
exact Kept.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhT(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiDw input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->w2n YG<=w2n bs ->
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeC op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0K ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5j op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(YiDv input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix(or_introl(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.
Lemma YiDx input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeC op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi88 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ysb a u e x z Yb0 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(YiDw input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YKy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first a x addr Reg Key)).
Qed.
End QcOj.
Module QcOk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHs QbfJ Qee QT QcM0 QcLz QcM9 Qan QaJ Qap Qcd QYH Qbn Qsi QQ Qa6 Qab QBm QcO4 QZd Q6i Qai QJ QcON QcOL QTG QcOj Qaa QN QG Qt7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiDy input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->Yb5 e Yc9 Yc8 YG ->QcM9.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:Yhz4 e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
refine(YiCv msg 32 start e pre e d ev rec r(or_intror(Yhz6 e msg Msg))C Root M Fr Gap _(YiCt e ev rec d msg 32(or_intror(conj Msg eq_refl))M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YiCC input ctxt s0 k lower a u e e ev rec Yjk(Yi guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi5s start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(Ysb a u e x z Yjk(Yi guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi5r start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YBT e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKy 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ylu bs tx msg fence first e x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgjS e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
exact(YiDv input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QcOk.
Module QcOl.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qee QY QcNK QcNH QcM1 Qav Qb0 Qlx Qan QaJ Qap QbK Qaj Qwo QgB QbEM QbEN Qcd Quu QpP QQ Qab Qai QJ Qac Qah QcNX QcOh Qaa QN QdC QG Qea QlH QaW Qau QHs Qkd Q6I Qhe QU Qbn QcOk QcOL Qt7.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma YiDz input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y8 a ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->YjQ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb1 a tx ->
(forall spec,List.In spec tx_rows ->Yf1 a tx spec) ->forall d e,reached YA a(Yfj d)e ->Yl e=Yl a ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(Yfj d)e YbF en ->YJF a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjQ en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb5 e Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yel a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(YiDy input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
intros en AtG.
pose proof(YiA5 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9z input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned(Transport(Y4H a e msg Ea Init))))].
Qed.
Lemma YiE0 input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y8 a ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->YjQ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb1 a tx ->
(forall spec,List.In spec tx_rows ->Yf1 a tx spec) ->YiAo a u msg.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
refine(YiDs input ctxt s0 k lower a u msg D U P Site Body Low _).
intros d e h owner r w last Handler Ea AtH Ih Sc Rlast Final en AtG Hit.
destruct(proj2(YiDz input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links d e Handler Ea)en AtG)as(Seed&ca&Rest).
exists ev,bs,tx,fence,first,ca;exact(conj Seed Rest).
Qed.
End QcOl.
Module QcOm.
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
Import Qhe QBp QU Qkd Q6I QyZ Qb0 Qlx QaJ QaF QQ Qab Qai QJ QcNX QcOg QDh QcOh Qaa QN QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiE1 input ctxt s0 k lower(a u en h w t:S)ev rec r bs tx msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJF a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjQ en msg 152 ->reached YbF en YcT h ->Yaz h ev rec ->reached YcT h YhV w ->evaluate(YcT,h)=(r,t) ->Yqp r ->YvB w msg.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link AtH Stack Sc Run Flow.
assert(Ready:forall w,reached YbF en YgO w ->YiDo msg a w ev).
{ intros w0 At;exact(proj2(YiDq input ctxt s0 k lower a u en w0 ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbF en branch h ->(branch=gc_col \/branch=YcT) ->exists child,YH4 h child msg).
{ intros branch h0 At Kind;refine(YiDn msg input ctxt s0 k lower a u en h0 branch
D U P Site R Body Low M At Kind _).
intros w0 s Hit Warm;exact(YiDp msg a w0 s ev(path_mapped _ _ _ _ M Hit)(Ready w0 Hit)Warm). }
destruct(Contract _ _ AtH(or_intror eq_refl))as(child&Packet).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Named&_).
pose proof(proj1(proj1 Stack))as Active.
unfold YF in Named,Active;rewrite Active in Named;injection Named as<-.
exact(YiAm msg input ctxt s0 k lower a u h w t ev rec r D U P Site(Yn _ _ _ _ _ _ R AtH)Body Low Packet Stack Sc Run Flow).
Qed.
End QcOm.
Module QcOn.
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
Import QbI Qbe QU7 Qhe Qb6 QbhJ QY QT QU Qkd QcLj QcLn QcLm Qnm QaJ Qap Qbp Quu Qsi QQ Qab Qai Qj0 Qao QJ QcOQ QcOh QhC Qfc QnS Qjq Qaa QXZ QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiE2 msg(a s:S)ev:YiDo msg a s ev ->Yi53 s ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
do 9(split;[assumption|]). exists sp,sender;exact(conj Sp(conj Low(conj Name Read))).
Qed.
Lemma YiE3 msg input ctxt s0 k lower(a u s o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YgO s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiDo msg a s ev ->YN site(strlit "is_account_alive")args ->Yhn(before_mark gc_m2 YgO)s(YZ8 msg 32 s o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split;[exact(Yi4s input ctxt s0 k lower a u s o ev rec gc_m2 YgO site args
D U P Site R DRun Low M Fr Gap Here(Yi58 s ev M(YiE2 msg a s ev Seed))x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite<-Slot.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u s x z gc_m2 YgO site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QU7.YnY Yi57)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgF _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct(YiDp msg a s w ev M Seed Warm)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&_).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhT(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfp w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca w en bs tx msg fence first ca(Ya4 w en _ _ _ _ _ eq_refl)Created)as Cx.
destruct(Ylf en bs tx msg fence first ca Cx(proj2(proj2 Index)))as(Tx&Bl).
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
cbn[Yi body guestFn_is_account_alive]in V,Body.
destruct(YeS _ _ _ _ _ _ _ _ _ _ V Body)as(values&b&l&ty&val&mid&last&Eval&Lk&AtB&Read&Tail&Post&Frame&ClockEq).
cbn[extra.OPT_MMAP eval]in Eval;assert(Ka:Ya en(strlit "addr")ca)by exact Addr;rewrite Ka in Eval;injection Eval as<-.
assert(Fo:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
assert(C:panSem.code en=Yh)by exact(proj1 Mx).
unfold lookup_code in Lk;rewrite C,Fo in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Read with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(evaluate_clock _ _ _ _ Post)as Ct;cbn[set_var set_locals clock]in Ct.
assert(Tm:lower<=clock mid).
{ lia. }
pose proof(YgpF input ctxt s0 k y mid val lower bs pl rows n bo arr tx log builder msg fence first
D AtB U P Read Tm Floor ca(YnK en y _ _ _ _ eq_refl Tx)
(YnK en y _ _ _ _ eq_refl Bl)eq_refl(YRx en y _ _ _ _ _ _ _ _ _ _ _ _(proj1 Index)eq_refl eq_refl eq_refl))as G.
lazymatch type of Post with evaluate(?q,?st)=_=>set(tail:=q)in Post;set(sx:=st)in Post end.
pose proof(YQ _ _ _ _ Read Mx)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check sx last _(proj1 My)Post)as Data.
unfold Yj;rewrite(f_equal memory Frame:memory z=memory last),(f_equal fst Data:memory last=memory mid).
exact(proj1(proj2 G)).
Qed.
End QcOn.
Module QcOo.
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
Import QAB Qqi QY QT Qkd Q9f QcLU QyZ QcLW Qkh Qav QaJ Qap Qbp Qaj QaU QjX QQ Qfb Qab Qai QfZ Qao QJ QcOU QcOS QcOQ QhC Qaa QN SiteTracker QG QnT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiE4 msg input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->w2n(msg+n2w 32)%w+8<=scratchStart ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->Yhn(before_mark mark body)h(YZ8 msg 32 h o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Below Fe Gap Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4J input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgQ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywm _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdO1 start a YA lower site' x args Map(Qav.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJt(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YWj(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
rewrite<-Fits;unfold Yj;apply Outside;left;lia.
Qed.
Theorem YiE5 msg input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->YiD9 msg 32 en o ev rec ->
(forall h,reached YbF en YcT h ->forall site args,YN site(strlit "increment_nonce")args ->Yhn(before_mark Ysu YcT)h(YZ8 msg 32 h o ev rec)site(strlit "increment_nonce")args) ->qbb o ev rec en ->evaluate(YbF,en)=(r,t) ->Yaf r ->YZ8 msg 32 en o ev rec t \/YiDI msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Below Writers Inc Init Run Flow.
refine(creation_launch_cell msg 32 en o t ev rec r Me Fr Gap(or_intror Below)
(YiDC msg 32 en o ev rec Me Fr Gap(or_intror Below)t r Writers Init Run Flow)_ Flow).
intros h At site f args Name Here;unfold YS4,YPs in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc h At site args Here).
- exact(YiE4 msg input ctxt s0 k lower a u h o ev rec Ysu YcT site args D U P Site(Yn _ _ _ _ _ _ R At)Body Low Below Fr Gap Here).
Qed.
End QcOo.
Module QcOp.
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
Import QbI QbbZ QU7 Qhe Qb6 QT Qkd QcLi QcMm QcLx QcLw QcLn QcLm QaJ Qap Qbp Quu Qsi QQ QbS Qfb Qab Qai Qj0 Qao QJ QcOn QcOg QcOQ QcOh QhC Qjq Qaa QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiE6 msg input ctxt s0 k lower(a u s o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YgO s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiDo msg a s ev ->YN site(strlit "account_deployable")args ->Yhn(before_mark gc_m2 YgO)s(YZ8 msg 32 s o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split;[exact(Yi4q input ctxt s0 k lower a u s o ev rec gc_m2 YgO site args
D U P Site R DRun Low M Fr Gap Here(Yi5g input ctxt s0 k lower a u s ev D U P Site R DRun Low M(YiE2 msg a s ev Seed))x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite<-Slot.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u s x z gc_m2 YgO site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QU7.YnY Yi57)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgaC,YgaG in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(YiDl msg input ctxt s0 k lower a w fin b l ty val D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)
(YiDp msg a s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
pose proof Post as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&f0&i0&ca0&sender0&child&sp0&_&_&_&_&_&_&Active&_).
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5f child q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiDk msg a q x child Post Active G Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&owner&sp&Floor&Ix&Created&K&Order&Owner&Ev&Sp&SpLow&_).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Ya4 x en bs tx msg fence first eq_refl)as Enter.
exact(proj1(Yi8r input ctxt s0 k en z owner sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Ev Sp SpLow Floor Order Addr(Yca x en bs tx msg fence first ca Enter Created)
(Yfp x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))).
Qed.
End QcOp.
Module QcOq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbI QZc Qbfb Qee QT Qkd QcLR QcMc QcMg QcMe QaJ Qbp Qsi QQ Qab QBm Q6i Qai Qao QJ QcOQ QcOj QhC Qaa QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiE7 input ctxt s0 k lower(a u h o:S)ev rec bs tx msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y5Y h ev bs tx msg fence first ->YN site(strlit "get_account")args ->Yhn(before_mark gc_m1 YbF)h(YZ8 msg 32 h o ev rec)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Gap(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&_)Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split.
{ refine(Yi48 input ctxt s0 k lower a u h o ev rec gc_m1 YbF site args
Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
rewrite<-Slot.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8R h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkQ h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8S h x ev Fr Clear)as Outer.
destruct(YBT h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylu bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ysb a u h x z gc_m1 YbF site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
exact(YiDv input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr
Decl U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QcOq.
Module QcOr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbI QY QT Qkd QcLm QZ Qbp Qsi QQ Qbl Qj0 Qao QcOQ QcOh QhC Qjq QXZ QN Qaq Qas SiteTracker QbmJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma creation_warm_word a(s o:S)ev rec site args msg:mapped s ->w2n rec+104<=w2n ev ->YiDo msg a s ev ->YN site(strlit "warm_address")args ->Yhn(before_mark gc_m2 YgO)s(YZ8 msg 32 s o ev rec)site(strlit "warm_address")args.
Proof.
intros M Gap(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fe&Ev&Link&Tr&K&Key&I&_)Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi52 s o ev rec site args M Fe Gap(Yi51 s ev bs pl rows n bo arr tx log builder msg fence first(proj1 I)Link)Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])YV7)s site x)in Route.
assert(E:x=s).
{ destruct(YeD _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeQJ _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2y en z ex(proj1 M)Body). }
pose proof(YRx s en _ _ _ _ _ _ _ _ _ _ _ _(proj1 I)eq_refl eq_refl eq_refl)as RM.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_&Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yj s msg 152=Word(Yx peer))in Slot.
assert(S168:Yj en ev 168=Word(Yx peer))by exact(eq_trans Link Slot).
assert(Member:List.In peer((old++fresh)++(peer::peers)))by(apply in_or_app;right;now left).
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Lo&Span&Top).
assert(Away:Yaw(fun c len=>c=fence/\len=w2n first-w2n fence)peer).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ Member)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(Ygyo en z ev hp peer addr rv fence(w2n first-w2n fence)M Ev(conj(Ycg en ev 168 M Fe ltac:(lia)eq_refl)S168)Addr(proj1(proj1 Gr _ Member))Hp Lim Body
Lo Span Top(proj1(Yfk _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcOr.
Module QcOs.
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
Import Qhe QU Qkd Q9f Q6I QyZ QcMe Qlx QaJ Qbp QaU QjX QQ Qab Qai Qao QJ QcNX QcOn QcOo QcOp QcOU QcOq QcOr QcOg QcOQ QTG QcOh QhC Qaa QN QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiE8(en o:S)ev rec msg:=forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcT/\root=before_mark Ysu YcT) ->reached YbF en branch h ->(exists child,YH4 h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->Yhn root h(YZ8 msg 32 h o ev rec)site(strlit "increment_nonce")args.
Theorem YiE9 input ctxt s0 k lower(a u en o t:S)ev rec r bs tx msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJF a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjQ en msg 152 ->YiE8 en o ev rec msg ->qbb o ev rec en ->evaluate(YbF,en)=(r,t) ->Yaf r ->YZ8 msg 32 en o ev rec t \/YiDI msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Nonce Init Run Flow.
pose proof Seed as(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y5Y en ev bs tx msg fence first).
{ exists pl,rows,n,bo,arr,log,builder,sp;do 10(split;[assumption|]);exact Aa. }
assert(Root:Yhz4 en msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Idx)Floor). }
assert(Ready:forall w,reached YbF en YgO w ->YiDo msg a w ev).
{ intros w At;exact(proj2(YiDq input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbF en branch h ->(branch=gc_col \/branch=YcT) ->exists child,YH4 h child msg).
{ intros branch h At Kind;refine(YiDn msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDp msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
refine(YiE5 msg input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low M Fr Gap(Yhz6 en msg Root)_ _ Init Run Flow).
2:{ intros h At;exact(Nonce YcT h _(or_intror(conj eq_refl eq_refl))At(Contract _ _ At(or_intror eq_refl))). }
split;[|split].
- intros site f args Name Here;unfold YZc in Name;apply bool_decide_spec in Name;subst f.
exact(YiE7 input ctxt s0 k lower a u en o ev rec bs tx msg fence first site args D U P Site R Body Low M Gap Sender Here).
- intros h At site f args Name Here;unfold YPs in Name;apply bool_decide_spec in Name;subst f.
exact(Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At(Contract _ _ At(or_introl eq_refl))site args Here).
- intros w At site f args Name Here.
pose proof(path_mapped _ _ _ _ M At)as Mw.
pose proof(Yn _ _ _ _ _ _ R At)as Rw.
unfold YND in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(creation_warm_word a w o ev rec site args msg Mw Gap(Ready w At)Here).
+apply bool_decide_spec in A;subst f.
exact(YiE3 msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
+apply bool_decide_spec in B;subst f.
exact(YiE6 msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
Qed.
End QcOs.
Module QcOt.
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
Import QbI QZc Qhe Qee Qb6 QY QT Qkd QEJ QcLS QcMn QQa QyZ QaJ QZ Qap QrR Qsi QQ QbS Qfb Qab Qai QJ QcNX QcOs Qaa QN Qaq QdC SiteTracker QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiEA input ctxt s0 k lower(a u en o:S)ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->YiE8 en o ev rec msg.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At(child&Packet)site args Here x p ls rt r z Route(Bank&Slot)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached YA a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YNA x site _ args p ls rt Here Enter)).
- exact(proj2(Ysb a u h x z Ysu YcT site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8t h x child hit site args Mh Act L Here)as(Gas&Names& ->).
all:destruct(YiAk h x child msg Packet Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Owner&Active&Tables&Sender&Key&J&Floor&_);destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QZc.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjE(Yi guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:Qee.Ycv bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yca x c _ _ _ _ _ _(Qb6.Ya4 x c _ _ _ _ _ eq_refl)Created));split.
all:try solve[refine(Yi4E input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(Ypi o x c ev rec eq_refl Bank));right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender;exact(conj Tc(conj Addr(conj Kc(conj J Floor))))].
all:rewrite<-Slot;unfold Yj;refine(proj1(Yi9T input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time)_ _);destruct(proj1 Tables)as(hp&_&_&_&_&_&_&_&_&_&Fit&_);unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcOt.
Module QcOu.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QHs Q0m Qhe QY QU Qkd Q6I QWN QyZ Qlx QaJ Qap QEr QaU QRl Qbn QjX QrR QQ Qbk Qab Qai QJ Qac QcOt QcOs QcOQ QcOL QTG Qaa QN QG QkJ Qt7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Definition YiEB d(e t:S)ev rec msg(r:option(result 64)):=exists en h z w last v mid,reached(Yfj d)e YbF en/\reached YbF en YcT h/\
qbb e ev rec h/\Yl t=Yl z/\evaluate(YcT,h)=(mid,z) /\
reached YcT h YhV w/\YZ8 msg 32 e e ev rec w/\
evaluate(YhV,w)=(v,last) /\Yl t=Yl last/\
((v=None/\mid=Some(panSem.Return(ValWord(n2w 1))) /\exists val,r=Some(panSem.Return val)) \/
(v=r/\mid=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Theorem YiEC input ctxt s0 k lower(a u e t:S)d ev rec r bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->launch_cell e ev rec msg 32 pre) ->
(forall en,reached(Yfj d)e YbF en ->YJF a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjQ en msg 152) ->evaluate(Yfj d,e)=(r,t) ->Yaf r ->Yj t msg 32=Yj e msg 32 \/YiEB d e t ev rec msg r.
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Below Setup Sender Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YPv e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ left;exact(proj2(Setup t _ Early eq_refl)). }
set(en:=set_locals ls(dec_clock caller))in*.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Saved).
assert(Q:qbb e ev rec en)by exact(Ypi e pre en ev rec(eq_sym Data)(conj Banks Buffer)).
assert(Msg:Yj en msg 32=Yj e msg 32).
{ unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory en);exact Saved. }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
pose proof(fun result=>YiE9 input ctxt s0 k lower a u en e mid ev rec result bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link(YiEA input ctxt s0 k lower a u en e ev rec msg D U P Site Rh Body Low Men Fe Gap)Q)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- destruct(Step _ Throw eq_refl)as[(_&Ptr)|(h&z&v&last&res&Visit&Hbank&Zframe&Rest&Reach& (Bw&Ptr) &Test&Exit&Cases)].
+left;unfold Yj;rewrite(f_equal memory Back:memory t=memory mid);exact(eq_trans Ptr Msg).
+right;exists en,h,z,v,last,res,(Some(Exception(strlit "EvmErr")err)).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Back Zframe)(conj Rest(conj Reach(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Back Exit)_))))))))).
destruct Cases as[(_&Bad)|(E&_)];[discriminate Bad|right;split;[exact E|split;[reflexivity|exists err;reflexivity]]].
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QWN.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B&Ptr)|(h&z&v&last&res&Visit&Hbank&Zframe&Rest&Reach& (Bw&Ptr) &Test&Exit&Cases)].
+left;pose proof(Yg6 e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YQ _ _ _ _ Call Men).
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(YUL post ev rec _ Fe Gap(proj1 Bp)Below)as(Cls&_&Words&Apart&_).
unfold Yj;rewrite(f_equal memory Back:memory t=memory w).
rewrite(YfAr _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact(eq_trans Ptr Msg).
+destruct Cases as[(-> &Eq)|(_&err&Bad)];[|discriminate Bad].
injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2q post w _ Hs Tail)as(ret& ->).
assert(Final:Yl t=Yl mid).
{ rewrite Back,(QEr.started_skip post w ret Hs Tail);exact F. }
right;exists en,h,z,v,last,None,(Some(panSem.Return(ValWord(n2w 1)))).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Final Exit)_))))))))).
left;split;[reflexivity|split;[reflexivity|exists ret;reflexivity]].
Qed.
End QcOu.
Module QcOv.
Import SourceSemantics Parameters SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhe Qbem QkY QY QT QU QIo QcLb QyZ Qan QaJ Qap Qaj QjX QrR QQ Qfb QFu Qab Qai QJ Qac Qah Qaa QN QdC QG QDh QcLc Qaq QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiED msg input ctxt s0 k lower(a u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a Ygi s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->Yi4f s msg ->Ya s(strlit "kind")(n2w 2) ->
(forall m,Ya s(strlit "cm")m ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m)) ->evaluate(Ygi,s)=(None,z) ->Yj z msg 32=Yj s msg 32.
Proof.
intros D start U P Root Rd Body Cut M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&T&J&Floor&Cm&Cell&K)Kind Sp Pre.
pose proof(proj1(YiAi bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Rd Body Cut M T J Floor Cm Cell K Kind(Sp m Cm)Pre))as Words.
pose proof(proj1 T)as(hp&_&_&_&_&_&_&_&_&_&Fit&Bound&_).
pose proof(w2n_lt hp);unfold Yj;apply Words;unfold YB;rewrite Yq by lia;lia.
Qed.
Lemma YiEE msg input ctxt s0 k lower(a u w last:S)ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YhV w ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped w ->YvB w msg ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yj last msg 32=Yj w msg 32.
Proof.
intros D start U P Root Rd Body Cut Mw(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&_&_&_&_&_&Sp&_)Run.
assert(Seed:Yi4f w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi4g msg w last ex(proj1 Mw)Seed Run)as(s&z& (Ready&Kind&Name) &At&Frame&Pre&Data).
assert(Sp0:forall x,Ya s(strlit "cm")x ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord x)).
{ intros x H;unfold Ya in H;rewrite Name,Cm in H;injection H as<-.
rewrite(f_equal globals Frame:globals s=globals w);exact Sp. }
pose proof(YiED msg input ctxt s0 k lower a u s z D U P Root(Yn _ _ _ _ _ _ Rd At)Body Cut(path_mapped _ _ _ _ Mw At)Ready Kind Sp0 Pre)as Saved.
unfold Yj in Saved|-*;rewrite(f_equal fst Data:memory last=memory z),Saved,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.
End QcOv.
Module QcOw.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QHs Qhe QY QT QU Qkd QbEY Q6I QyZ Qe5 Qb0 Qlx QaJ Qap Qf1 Qaj Qbn QjX QQ Qbk Qab Qai QaE QJ Qac Qah QcOm QcOW QcOu QwO QcOv QcOQ QcOL QTG Qil Qaa QN QG Qat Qgx Qt7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Definition YiEF d(e t:S)ev rec msg:=exists h z w last,reached(Yfj d)e YcT h/\qbb e ev rec h/\Yl t=Yl z/\
evaluate(YcT,h)=(Some(panSem.Return(ValWord(n2w 1))),z) /\reached YcT h YhV w/\
YZ8 msg 32 e e ev rec w/\evaluate(YhV,w)=(None,last) /\Yl t=Yl last.
Lemma YiEG input ctxt s0 k lower(a u:S)op ev rec bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->w2n(msg+n2w 32)%w+8<=scratchStart ->
(forall(d:bool)e,op=(if d then 245 else 240) ->reached YA a(Yfj d)e ->Yl e=Yl a ->YIJ d e ev rec/\
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(Yfj d)e YbF en ->YJF a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjQ en msg 152) /\
(YiEF d e u ev rec msg ->Yj u msg 32=Yj a msg 32)) ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Below Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yi(YaA op)=Yfj d)by(rewrite Kind;destruct d;reflexivity).
pose proof(YiN YA a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ a(n2w op))=Yh)by exact(proj1 M).
destruct(YUL a ev rec _ Fe Gap Sx Below)as(_&Hand&_).
destruct(YaL YI YA a)as(kk&W).
destruct(Yha a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(Yfa1 _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(_&Setup&Sender&Normal).
assert(Back:Yl(set_locals(locals a)z)=Yl t')by exact HEnd.
destruct(YiEC input ctxt s0 k lower a _ h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap Below Setup Sender HRun Logic.I)as[Eq|(en&b&y&w&last&v&mid&Path&At&Bh&Ez&Hit&Bw&Start&Test&End&Cases)].
+unfold Yj in Eq|-*;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t'),Eq,
(f_equal(@memory 64 _)En:memory h=memory a);reflexivity.
+destruct Cases as[(-> & -> &_)|(_&_&err&Bad)];[|discriminate Bad].
apply Normal;exists b,y,w,last.
exact(conj(Yn _ _ _ _ _ _ Path At)(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(Yfa2 _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(YiDT input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[|discriminate Bad].
destruct(Ready d h Kind AtH En)as(_&Setup&Sender&_).
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yj z msg 32=Yj a msg 32).
{ change(Yj(Yl z)msg 32=Yj(Yl a)msg 32);change(Yl h=Yl a)in En;rewrite HEnd,<-En.
destruct(YiEC input ctxt s0 k lower a u h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low
Mh Fe Gap Below Setup Sender HRun eq_refl)as[Eq|(en&b&y&w&last&v&mid&Path&At&Bh&Ez&Hit&Bw& (Bank&Saved) &Test&End&Cases)].
- exact Eq.
- destruct Cases as[(_&_&val&Bad)|(-> & -> &_)];[discriminate Bad|].
destruct(Sender en Path)as(Seed&ca&Arg&Key&Link).
pose proof(Yn _ _ _ _ _ _ AtH Path)as R.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ R At)Bw)as Visit.
pose proof(YiE1 input ctxt s0 k lower a u en b w y ev rec _ bs tx msg fence first ca
D U P Root R Call Low(path_mapped _ _ _ _ Mh Path)Gap Seed Arg Key Link At(proj1(proj1 Bh))Bw Hit(or_intror(ex_intro _ exn eq_refl)))as Rows.
rewrite End;exact(eq_trans(YiEE msg input ctxt s0 k lower a u w last exn
D U P Root Visit Call Low(path_mapped _ _ _ _ M Visit)Rows Test)Saved). }
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yep t' z ev rec MGz St)as Sz.
pose proof(YQ _(YaZ a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcOw.
Module QcOx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi8 BBCopy Qac Qdb QY Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak QaF QbK Qaj QaM QO7 QcM Qbx Qa1 QQ QbS QaK Qje Qab Qai QaE QJ Qaa QN QAa QG Qat Qau.
Import QcOV QcOX QwO QkQ QDh QcNX QcN7 QyZ QcLW QcOb QcOc QcOf Qt7 QjX Qh8 Qb5 Qcx Qan QgB Qee QcOl QcOw QTG QcN3 QaI Qlx Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiEH input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YzY start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->forall ev rec,Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y8 a ->forall bs pl rows n bo arr tx log builder msg fence first,Yl3 bs pl rows n bo arr tx log builder msg fence first a ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ybg a ev msg ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P AWH Src
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena
bs pl rows n bo arr tx log builder msg fence first Active Ix Target Links Journal Floor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
pose proof(YiDR input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
destruct(Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&Ix0&_&_&_&Fields&Rows).
pose proof(proj1 Ix0)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts0&_).
pose proof(proj1 Ix)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
fold a in Ts0;rewrite Ts in Ts0;injection Ts0 as<-.
assert(Link:Yj a ev 168=Yj a msg 152).
{ rewrite !Ybp,(proj1 Links);reflexivity. }
pose proof(Yi9E a ev rec msg bs pl rows n bo arr tx log builder msg fence first Active Ex Link)as Init.
assert(Root:Yhz4 a msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Ix)Floor)).
refine(YiEG input ctxt s0 k lower a u(w2n op)ev rec bs tx msg fence first D U P Site Body Low Lop Fa Fr Gap Ex(Yhz6 a msg Root)_).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea)as((_&Tail) &Context&Both).
split;[exact Context|].
destruct(YiDz input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows d e Handler Ea)as(Setup&Sender).
split;[exact Setup|split;[exact Sender|]].
intros(h&last&w&mid&AtH&Ih&Final&Rlast&Sc& (Iw&Slot) &Call&End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yj e msg 32=Yj a msg 32)by(unfold Yj;now rewrite Mem).
pose proof(Yn _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiAo a u anchor ->YvB w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YiAn anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Contract:YiAo a u msg).
{ exact(YiE0 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows). }
assert(Start:YiDO false(Some msg)a u ev rec).
{ exists w,mid;split.
{ intros other Eq;injection Eq as<-;exact(conj(Row msg Contract)(eq_trans Slot Ptr)). }
split;[intro Bad;discriminate Bad|].
refine(conj(Yn _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(Yn _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YiDb false(Some msg)input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YiDe false(Some msg)a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(proj2(YiDi false(Some msg)input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume))msg eq_refl).
Qed.
End QcOx.
Module QcOy.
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
Import Qxo QeH QT Qag Qb0 QS1 QQ Qai Qcw QJ Qah QN QkC QG Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiEI(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")|_=>false end.
Lemma YiEJ(start s:S)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_get_account)s ->lower<=clock s ->Y8 s.
Proof.
intros M B U P Site Time.
refine(YkO YiEI start s(Yi guestFn_get_account)lower
_ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.
Lemma YiEK {F} op(h pre:state 64 F):
(op=241 \/op=242) ->mapped h ->evaluate(YeC op,h)=(None,pre) ->FLOOKUP(globals pre)(strlit "journal")=FLOOKUP(globals h)(strlit "journal").
Proof.
intros Op M Run.
refine(Yar _ _(proj2(proj1 journal_globals_fixed)) (YeC op,h) (proj1 M)_ _ _ Run).
destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
Local Opaque evaluate guestAst Yh.
Lemma YiEL(s t pre:S)ev rec rv:mapped s ->Y8 s ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->Yy pre=Yy t ->Yaz pre ev rec ->w2n rec+104<=w2n ev ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n ev.
Proof.
intros M(hp&fp&sp& (_&_&Sp) &_)Run Data Ex Gap.
destruct(YeX pre ev rec Ex)as(p0&Ptr&_&Cap).
rewrite(f_equal snd Data:globals pre=globals t)in Ptr.
pose proof(YKR s t sp rv M Sp Run)as Eq.
change(FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp))in Eq.
rewrite Eq in Ptr;injection Ptr as<-.
exists sp;split;[exact Sp|lia].
Qed.
End QcOy.
Module QcOz.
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
Import Qbe Qxo QPD QjF QT QbIp Qsi QaN QQ QbS Qa7Z Qab Qao QJ Qah QN Qam.
Open Scope N_scope.
Import ListNotations.
Lemma YiEM op:(op=241 \/op=242) ->exists sh args tail,prefix_target sender_site[] (YeC op)=Some(DecCall(strlit "sender")sh(strlit "get_account")args tail) /\
arithmetic_read_only(arithmetic_reader 12)tail=true.
Proof.
intros[->| ->];match goal with|- context[prefix_target sender_site nil(YeC ?op)] =>let t:=eval vm_compute in(prefix_target sender_site nil(YeC op))in
lazymatch t with Some(DecCall _ ?sh _ ?args ?tail) =>exists sh,args,tail;split;vm_compute;reflexivity end end.
Qed.
Local Opaque evaluate guestAst Yh.
Lemma YiEN {F} op(h pre:state 64 F):
(op=241 \/op=242) ->mapped h ->evaluate(YeC op,h)=(None,pre) ->exists site x args ls rt rv z,reached(YeC op)h site x/\sender_site site=true/\YN site(strlit "get_account")args/\
QJ.entry_call x(strlit "get_account")args(Yi guestFn_get_account)ls rt/\
evaluate(Yi guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\
Yy pre=Yy z/\memaddrs pre=memaddrs z/\be pre=be z/\clock pre<=clock z.
Proof.
intros Op M Run.
destruct(YiEM op Op)as(sh&args&tail&Target&Read).
destruct(YbAT _ _ _ _ Target _ _ _ _(reached_root _ h)Run)as(x&last&Path&At&_&Whole).
destruct(YjU _ _ _ _ _ Path _ _ Whole)as(fin&Back&Frame).
rewrite Run in Back;injection Back as<-.
destruct(Yflc _ _ _ _ _ _ _ Whole)as(b&ls&rt&rv&z&next&Entry&Call&Edge&Tail&Exit).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Entry as(vs&_&Lookup&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))as Mt.
pose proof(Ydq _(YbV 12)_ Read _ _ _(proj1 Mt)Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
pose proof(reached_child _ _ _ _ _ _ At(YNA x(DecCall(strlit "sender")sh(strlit "get_account")args tail) (strlit "get_account")args _ ls rt(conj eq_refl eq_refl)Entry))as Hit.
exists(DecCall(strlit "sender")sh(strlit "get_account")args tail),x,args,ls,rt,rv,z;refine(conj At(conj eq_refl(conj(conj eq_refl eq_refl)(conj Entry(conj Call _))))).
subst last.
refine(conj(eq_trans(f_equal(@Yy F)Frame)Data)(conj(eq_trans(f_equal(@memaddrs 64 F)Frame)D)
(conj(eq_trans(f_equal(@be 64 F)Frame)B)_))).
exact(Ya6 _ _ _ _ _ _ _ _ Hit Run Call).
Qed.
End QcOz.
Module QcP0.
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
Import Qjh Qee QT QU QcM3 Qan Qap QgB Qa6 QcMO QZd QVS Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiEO input ctxt s0 k lower(s t:S)ev bs pl rows n bo arr tx log builder msg fence first addr ret sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->YYO s t ev bs tx msg fence first/\YdR t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site U P Run Time Fr Sp Cap Floor Arg Key Ix Order.
assert(Phase:YGz true s tx addr).
{ destruct(Ywn bs tx msg fence first s addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Yf5 s bs tx addr(proj2(proj2 Ix))(Yi5h s bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
assert(High:forall q,w2n ev+280<=w2n q ->memory t q=memory s q).
{ intros q H;destruct Fr as(Lo&_);change(scratchStart<=w2n ev)in Lo.
exact(YIW input ctxt s0 k s t ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D Site(proj1 Ix)addr Phase Arg Sp ltac:(lia)ltac:(lia)U P Run Time). }
destruct(Yi6D input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret
D Site U P Ix Arg Key Floor Order Run Time)as(Move&Post&Cells&_).
refine(conj(conj(conj(Cells 32 ltac:(lia))High)_)Post).
intros owns R;exists owns;exact(conj(Move owns R)(fun _ _ X=>X)).
Qed.
End QcP0.
Module QcP1.
Import QcOP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe Qxo Qx7 QyR QY QT QZ Qap QbU Qf1 QUH QEe Qbn Qqv QbNL QQY QpP Qyw QQ QjI QeF Qab Q4s Qao QJ Qbu QcOL QN QG Qam.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Definition YiEP op:=if(op=?241)%N then YNy else cc_bnd.
Lemma YiEQ base off(start e y o:state 64 HostMemory.HostMemory)op ev rec r:
(op=241 \/op=242) ->panSem.code start=Yh ->reached QG.entry_call start(Yi(YaA op))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->
(forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->YcF(YeC op)e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(YeC op,e)=(r,y) ->YaX r ->launch_cell o ev rec base off y.
Proof.
intros Op Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yj9 YpH(effect_function(YiEP op)5)(YeC op)=true)by(destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked]).
refine(YiCn base off start e y o _ ev rec r Yb0 _ Check Cs Root M Fe Gap Loc _ _ Ie Run Flow).
{ intros site f args _ W;exact(Writers site f args(or_introl W)). }
intros site f args B FalseBase Here.
assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/op=241/\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(YNy f=true)in B||change(cc_bnd f=true)in B;unfold YNy,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
-
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_is_zero")Az _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
-
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_lt")Al _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- exact(Writers site _ args(or_intror(or_introl eq_refl))ltac:(discriminate)Here).
- exact(Writers site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate)Here).
- intros x p ls rt r0 z At(Ix&Slot)Enter Body Fl.
split;[exact(YfzE _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.charge_lookup Look)as ->.
rewrite<-Slot;unfold Yj.
apply(YGH(set_locals ls(dec_clock x))z ev _ YbNz r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I;apply(YiCy ev base off i Fe Loc);cbn in I;intuition lia.
Qed.
End QcP1.
Module QcP2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo Qee QPD Qx7 Qb5 QY QT Qb0 QaJ Qap QbU QaF Qf1 QbK Qbn Qrs QQY QpP QQ QjI Q0I QcO3 QcME QcMG Q7W QcO4 QZd Qai Qao QJ Qbu Qac Qah QcO1 QcP1 Qaa QaI QN QG Qd3 QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcOL QVk QaU.
Definition YiER {F}(e:state 64 F)op ev rec base off site f args:=forall x p ls rt r z,reached(YeC op)e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yj z base off=Yj x base off.
Lemma YiES(e o:S)op ev rec base off site f args:YH ev ->
((base=ev/\off=112) \/(o=e/\YiER e op ev rec base off site f args)) ->YiC1(YeC op)e o ev rec site f args ->YcF(YeC op)e(launch_cell o ev rec base off)site f args.
Proof.
intros Fr[(-> & ->)|(-> &WordKeep)]W.
- exact(YiC3 _ _ _ _ _ _ _ _ Fr W).
- intros x p ls rt r z At(Ix&Slot)Enter Body Fl.
exact(conj(proj1(W x p ls rt r z At Ix Enter Body Fl))
(eq_trans(WordKeep x p ls rt r z At Ix Enter Body Fl)Slot)).
Qed.
Lemma YiET(o:S)base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->
(Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->
((base=ev/\off=112) \/(o=e/\YiER e op ev rec base off site f args)) ->YcF(YeC op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply YiES;[exact Fr|exact Mode|]. exact(YiCA input ctxt s0 k lower a u e o ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6x input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply YiES;[exact Fr|exact Mode|]. exact(YiCC input ctxt s0 k lower a u e o ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi88 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5k op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YKy op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first a z addr Reg Key))))
|right No=>Yi5i _(Yi7B input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> &WordKeep)].
+exact(YiC9 o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+intros x p ls rt r z At(Ix&Slot)Enter Run Fl.
exact(conj(Yi6m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl)
(eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply YiES;[exact Fr|exact Mode|].
exact(YiC6 o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
Lemma YiEU base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->evaluate(YeC op,e)=(r,pre) ->YaX r ->YQ7 ev base off ->
(forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->
(base=ev/\off=112) \/YiER e op ev rec base off site f args) ->rjbL e ev rec pre/\Yj pre base off=Yj a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Fe).
pose proof(Yep a e ev rec Data Ex)as Se.
pose proof(Yem a e ev Data Pb)as Be.
assert(Ae:Y8 e)by(unfold Y8,YaK in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:Yj e base off=Yj a base off)by(unfold Yj;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite<-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(YiEQ base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(Yn _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(YiET e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.
Lemma YiEV input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->evaluate(YeC op,e)=(r,pre) ->YaX r ->rjbL e ev rec pre/\Yj pre ev 112=Yj a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(YiEU ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End QcP2.
Module QcP3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo Qee Qx7 Qb5 QT Qav Qb0 QaJ Qap QaF Qf1 QbK Qaj QgB Quu Qrs Qsi QQ Qab Q0I QcMO QcOy Q7W QcMP QZd QcOz QcP0 Qai QJ Qac QcP2 Qaa QaI QN QG QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiEW input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->evaluate(YeC op,e)=(None,pre) ->YYO a pre ev bs tx msg fence first/\
YdR pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(YiEN op e pre Op Me Prefix)as(site&x&args&ls&rt&rv&z&At&Yes&Here&En&Run&Data&Dom&Byte&_).
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi88 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ysb a u e x z Yb0 _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz&Rp).
pose proof(Yn _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5j op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt
Op Me Fr Ev At Yes Here En Ix(YKy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first a x addr Reg Key)))as(addr&Key&Arg).
set(c:=set_locals ls(dec_clock x))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YiEJ start c lower M(Yae _ _ _ D)U P Hit(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(YiEV input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack&_) &_) &_).
destruct(YiEL c z pre ev rec rv(path_mapped _ _ _ _ M Hit)Ac Run Data Stack Gap)as(sp&Sp&Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(Ylu bs tx msg fence first x c addr(proj2 Enter)Key)as Kc.
destruct(YiEO input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp
D Hit U P Run Lz Fr Sp Cap(proj1 Lay)Arg Kc(Yfp x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass&Tz).
split.
- exact(YHH a x pre ev bs tx msg fence first(conj Keep Reg)
(YHH x c pre ev bs tx msg fence first Enter(YHH c z pre ev bs tx msg fence first Pass(Yi7Z z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(Yis z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(YiEK op e pre Op Me Prefix),(f_equal(@globals _ _)Fe:globals e=globals a);exact Log.
Qed.
End QcP3.
Module QO5.
Import QdC QgB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo Qee Qb5 QT Qb0 Qan QaJ Qap Qf1 QbK Qaj Qrs QQ Qab QZd QcP3 Qai QJ Qac QbfI Qaa QaI QN QG QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiEX input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall pre,evaluate(YeC op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybv pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall pre,evaluate(YeC op,h)=(None,pre) ->lower<=clock pre ->Ybv pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YgjQ h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YiEW input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)as((Cells&Reg) & (R&_&Reads) &Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b&p&r&n' &bo' &ar&tx' &lg&tag&m&f&j&R' &_&Order&Linked).
assert(Tables:Ybv pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct R' as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts' &_).
rewrite Ts in Ts';injection Ts' as<-.
exact(conj R(conj Reads(conj Order Linked))). }
destruct(YKy 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Cells)(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first a pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QO5.
Module QcP4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Qmo Qq3 PlacedSites Quq QrG QsH Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE Qfb Qot Qs2 Qs7 Qtd Qux Qh7 Qhv Qsr Qtw.
Import Qm8 SiteEm Qr0 Qax.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition stmark(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _|panLang.Store32 _ _=>true|_=>false end.
Definition YiEY:=map strlit["alloc";"heap_release";"trap_with"].
Definition sf(f:funname):bool:=memb f YiEY.
End QcP4.
Module QcP5.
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
Import QbI QaF QJ Qaf QN QT QP2 QoD Qap QZ QbU QQ ProtectedGlobal Qag Qfb QdT QcR Qbe Qah Qet Qew Qfw QiF QvT Qnr QQ9 Qdu Qcc SiteTracker Qao Qaa Qbu QbX Ql3 QaU QY Qxw.
Import panSem.
Import QiF Qoj QcA Qe0 QOP Q74 QdN QG QhC QpQ Qbg.
Import QxL QRO QQk QHa QMF QPa QDg Qbu Qbn QaU QaF QbD QU QN QT Qaf Qab QQ QoF Qdv QaD QkZ QY QaJ ProtectedGlobal QP2 QoD Qao QaA Qar QbU Qhy Qnr Ql3 QbG Qbe Qae Qad QaH Qac Qap.
Import QPY Qb5F Q9M QO9 QaP QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw Qak QcX QaN Qah QbDB Qfb Qax Qag Qdu Qci Qhr QcR Q0s QJ.
Import SiteTracker Q6h Qaa Q8H Qpz Qjr QaO Q5L QAf.
Import lemmas.
Import QT QN QU Qbk QdL Qi7 Qap QaF Qjx Qeh QaK FrameIterationWork QJ Qac.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA.
Import alignment.
Import alist.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv QdT.
Import extra.
Import Q91 Q76 Q86 Qnr Qh5 QMF QhC QQ9 Qqy QoI Qd5.
Import QbQY QQz Qyx QPa Qxw QAK.
Import QNS QSO SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qrq QxF QmG QyS QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU Qab Qaa QcX Qby Qd3 Qac Qah Qdu Qag Qay Ql3 QrG.
Import Qql QcD QbH QRa Q2W QvL Qr0 QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QA1 Qi6 QdI Qj0 QlJ.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QzE QNH QkZ QxL QRO Q7y QSK QQk Qbu QcR QdN Qe0 QOP QtW Qbo Qhy QGE QBq QkM Q5B Qkz Qgk Qei QHa QdH QbU Qbk QdL Qi7 Qjx.
Import QaG QgA Qlk Qa2 QaL QcS Q9k Qom Qmk QCW QuW Q8b QeP QxO QakY QyS Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qkx Qo3.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qau Qaw Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qd0 QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu.
Import QNS QPY Qv3 QpU SiteTracker QbQJ Qby Qcx QcY QxF ProtectedGlobal.
Import QaP QWy QIe QbK QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbI QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qrv Qax QPM QdM QQh QhF QAJ.
Import QDx Qew Qfw QdR QBK Qbf Qc8 Qch Qsa Qav.
Import Q77 QRo Qbg Qbn QOx QHM Qae Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq Qc7 QaV QbQr QbQt Q2W QzV Qu1 Qns Qab Qad QaJ QZ Qdm Qbz Qbx Qcg Qa1 Qaj QpK Qqa Qag Qcc QkA Qaa QaK QbO QbV QP1 Qyu Qa8 QaJu Qjo QaF Qbl Qai QlL QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QdU Qap QxW Qam Qx5 Qgw Qah QQ QET QN8 QbD.
Import Qpz QcZ Qbt QbX Qrx QDm Qkf QSk Qjr QCO QadL QaU Qja QbG.
Import FrameIterationWork Qba Qay QY Qde Qac Qak Qcv QaC QbJ Qe5 QdY QnJ Qje QcW QiD Qeh QJ QN QG Qpy Qy7 QbZ Qat QaE QT Qaf.
Import QoR QL2 Qa0 QaX Qiq QN9 QmY QhU Qhr QIq.
Import ffi.
Import QY0 QlJ QqJ QwG Qkx QBK QaMf QbQu QN4 QXc Qbf QqD QyS Qjr QzE Qcv QFz Qxd QtW QjT QcM Qcg QbQc QrG Qbeo.
Import Qaf ProtectedGlobal.
Import Qio QbB Qdr QcJ QY Qs0 Qpb QcZ QkY QaL Quc QeY QiY Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ.
Import QNs Qlk Qgp QQ QnO QbD Qgw QV1 QdG Qde Qui QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN QEh QeU QWG QaAK Qa9S Qx3 Qa57 QtQ QcD Qgd QdH QaAQ QIT QJw QV5 Qk5 QbQb Qa0 QZ5 QJL Qbep Qbeq Qwe.
Import Qm8 SiteEm Qr0 Qax.
Import QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah.
Import QaU Qcc Qag Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV Qpm QeA Qbb QakI QaZ QbLW Qv3 Q6A QcX QjU Qac.
Import Qeq Qd0 QDC SiteTracker.
Import Qrq QxF QmG QQ3 QPY Qa6F Qlf QlV QaN QaC QJ QhW QTA Qdf QU QlR Qh1 QN QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import Qci Qber EndsPush QcP4 QNS QbQf QbQe QbQa Qa6I Qbt QzV.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition fd_if:=match Yd5 with Seq a _=>a|_=>panLang.Skip end.
Definition YiEZ:=match Yd5 with Seq _ b=>b|_=>panLang.Skip end.
Definition YiEa:=match fd_if with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YiEb:=match fd_if with If _ a _=>a|_=>panLang.Skip end.
Definition fd_msg:=match fd_if with If _ _ b=>b|_=>panLang.Skip end.
Definition YiEc:=match fd_msg with Seq a _=>a|_=>panLang.Skip end.
Example fd_shapes:Yd5=Seq fd_if YiEZ/\fd_if=If YiEa YiEb fd_msg/\fd_msg=Seq YiEc Yso.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example fd_ends:ends_push YiEb=true/\ends_push YiEc=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Definition sfm(f:funname):bool:=memb f[strlit "min"].
Example sfm_table:forallb(YaG stmark sfm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiEd {F}(x z:state 64 F)args p ls rt r a:code x=Yh ->QJ.entry_call x(strlit "min")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->memory z a=memory x a.
Proof.
intros C En Run;pose proof(entry_body x _ _ p ls rt C En)as ->.
pose proof(Yer _ _ sfm_table _ _ _ _ _ _ C En eq_refl)as Xb.
assert(Ce:code(set_locals ls(dec_clock x))=Yh)by exact C.
assert(Sep:Ye0(bodyof(strlit "min"))(set_locals ls(dec_clock x))a).
{ split.
- intros e value s dst v R;pose proof(YaU stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N.
- intros e value s dst R;pose proof(YaU stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N. }
exact(Yg3 _ _ a Ce Sep(bodyof(strlit "min"),set_locals ls(dec_clock x))(reached_root _ _)ltac:(vm_compute;reflexivity)r z Run).
Qed.
 
Lemma YiEe(fin m w:state 64 HostMemory.HostMemory)child rec parent prev:YEp fin child rec parent prev ->lreach(Yi guestFn_finish_child)fin Yso m ->evaluate(Yso,m)=(None,w) ->memory w(parent+n2w 16)%w=memory m(parent+n2w 16)%w.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)P E.
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ P))as Mm.
rewrite cc_eq in E,P.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock m=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock m)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
set(c:=set_var(strlit "actual")val(set_locals(locals m)z))in*.
destruct(evaluate(_,c))as[r' last]eqn:Body in E;injection E as -> <-.
assert(En:QJ.entry_call m(strlit "min")[Var Local(strlit "out_size");Yk4 128]b ls rt)by exact(ex_intro _ vs(conj A(conj L Ck))).
assert(Kc:memory c(parent+n2w 16)%w=memory m(parent+n2w 16)%w)by exact(YiEd m z _ b ls rt _ _(proj1 Mm)En Run).
pose proof(lrs _ _ _ _ _ _ P(l_cont _ _ _ _ _ m b ls rt val z En Run
ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)])))as Pc.
change(memory last(parent+n2w 16)%w=memory m(parent+n2w 16)%w);rewrite<-Kc.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(eval c _)as[[[g]| | ]|]eqn:G;try discriminate Body.
pose proof(lrs _ _ _ _ _ _ Pc(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,Body.
- destruct(YgiZ c last _ _ Body)as(vs2&b2&ls2&rt2&v2&u2&A2&L2&Ck2&Run2& ->).
assert(Cc:code c=Yh)by(unfold c;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mm))).
assert(En2:QJ.entry_call c(strlit "memcpy")_ b2 ls2 rt2)by exact(ex_intro _ vs2(conj A2(conj L2 Ck2))).
destruct(Yg96 c _ b2 ls2 rt2 Cc En2)as(d&src&n&Av).
destruct(Yg98 fin c copy_call _ rec parent prev fp H1 H3 H4 H7 H25 H26 H27 H28 H29 H9 H30 Pb ltac:(split;reflexivity)d src n Av)as(Bd&Nb&Db).
change(memory u2(parent+n2w 16)%w=memory c(parent+n2w 16)%w).
apply(Yg8w c u2 _ b2 ls2 rt2 _ prev prev d src n Cc En2 Av Nb Db Run2).
destruct H7 as(FpL&FpH&_);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as<-;reflexivity.
Qed.
 
Theorem YiEf(fin ds w:state 64 HostMemory.HostMemory)child rec parent prev:YEp fin child rec parent prev ->
(forall sn mid,lreach(Yi guestFn_finish_child)fin Ycs sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8) ->lreach(Yi guestFn_finish_child)fin fd_if ds ->evaluate(fd_if,ds)=(None,w) ->exists sp cap,Yj fin parent 16=panSem.Word sp/\Yj fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\
Yj w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr P E.
destruct(Ygia fin child rec parent prev EF Cr)as(sp&cap&S&C&Room&Site).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
destruct fd_shapes as(_&Fi&Fm).
rewrite Fi in P,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval ds YiEa)as[[[g]| | ]|]eqn:G;try discriminate E.
pose proof(lrs _ _ _ _ _ _ P(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,E.
- exact(YgiW _ fin parent sp Site(YiEb,ds)Pb(proj1 fd_ends)w E).
- rewrite Fm in Pb,E.
destruct(Ya3 _ _ _ _ E)as(m1&Ea&Ec).
pose proof(YgiW _ fin parent sp Site(YiEc,ds)(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))(proj2 fd_ends)m1 Ea)as Hm.
pose proof(lrs _ _ _ _ _ _ Pb(l_seqr _ _ _ _ Ea))as Pc.
unfold Yj in*;rewrite(YiEe fin m1 w child rec parent prev EF Pc Ec);exact Hm.
Qed.
End QcP5.
Module QcP6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 QQ Qau Qad.
Import Parameters.
Import QdA QjL QWv.
Import Qxw QLS Qv3 Qss.
Definition YiEg:prog 64:=Seq(Call(Some(None,None))(strlit "pc_add")[Const(n2w 1)]) (panLang.Return(Const(n2w 0))).
Definition YiEh:=Y2f(strlit "scratch_release")(Yb5M(local_mark(strlit "child_mark"))).
Definition YiEi:=Y2f(strlit "frame_mem_release")(Yb5M(local_mark(strlit "child_mem_mark"))).
Example finish_arena_code:Yi6=Seq YiEh(Seq YiEi YiEg).
Proof. reflexivity. Qed.
End QcP6.
Module QcP7.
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
Import QbI QaF QJ Qaf QN QT QP2 QoD Qap QZ QbU QQ ProtectedGlobal Qag Qfb QdT QcR Qbe Qah Qet Qew Qfw QiF QvT Qnr QQ9 Qdu Qcc SiteTracker Qao Qaa Qbu QbX Ql3 QaU QY Qxw.
Import panSem.
Import QiF Qoj QcA Qe0 QOP Q74 QdN QG QhC QpQ Qbg.
Import QxL QRO QQk QHa QMF QPa QDg Qbu Qbn QaU QaF QbD QU QN QT Qaf Qab QQ QoF Qdv QaD QkZ QY QaJ ProtectedGlobal QP2 QoD Qao QaA Qar QbU Qhy Qnr Ql3 QbG Qbe Qae Qad QaH Qac Qap.
Import QPY Qb5F Q9M QO9 QaP QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw Qak QcX QaN Qah QbDB Qfb Qax Qag Qdu Qci Qhr QcR Q0s QJ.
Import SiteTracker Q6h Qaa Q8H Qpz Qjr QaO Q5L QAf.
Import lemmas.
Import QT QN QU Qbk QdL Qi7 Qap QaF Qjx Qeh QaK FrameIterationWork QJ Qac.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA.
Import alignment.
Import alist.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv QdT.
Import extra.
Import Q91 Q76 Q86 Qnr Qh5 QMF QhC QQ9 Qqy QoI Qd5.
Import QbQY QQz Qyx QPa Qxw QAK.
Import QNS QSO SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qrq QxF QmG QyS QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU Qab Qaa QcX Qby Qd3 Qac Qah Qdu Qag Qay Ql3 QrG.
Import Qql QcD QbH QRa Q2W QvL Qr0 QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QA1 Qi6 QdI Qj0 QlJ.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QzE QNH QkZ QxL QRO Q7y QSK QQk Qbu QcR QdN Qe0 QOP QtW Qbo Qhy QGE QBq QkM Q5B Qkz Qgk Qei QHa QdH QbU Qbk QdL Qi7 Qjx.
Import QaG QgA Qlk Qa2 QaL QcS Q9k Qom Qmk QCW QuW Q8b QeP QxO QakY QyS Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qkx Qo3.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qau Qaw Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qd0 QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu.
Import QNS QPY Qv3 QpU SiteTracker QbQJ Qby Qcx QcY QxF ProtectedGlobal.
Import QaP QWy QIe QbK QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbI QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qrv Qax QPM QdM QQh QhF QAJ.
Import QDx Qew Qfw QdR QBK Qbf Qc8 Qch Qsa Qav.
Import Q77 QRo Qbg Qbn QOx QHM Qae Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq Qc7 QaV QbQr QbQt Q2W QzV Qu1 Qns Qab Qad QaJ QZ Qdm Qbz Qbx Qcg Qa1 Qaj QpK Qqa Qag Qcc QkA Qaa QaK QbO QbV QP1 Qyu Qa8 QaJu Qjo QaF Qbl Qai QlL QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QdU Qap QxW Qam Qx5 Qgw Qah QQ QET QN8 QbD.
Import Qpz QcZ Qbt QbX Qrx QDm Qkf QSk Qjr QCO QadL QaU Qja QbG.
Import FrameIterationWork Qba Qay QY Qde Qac Qak Qcv QaC QbJ Qe5 QdY QnJ Qje QcW QiD Qeh QJ QN QG Qpy Qy7 QbZ Qat QaE QT Qaf.
Import QoR QL2 Qa0 QaX Qiq QN9 QmY QhU Qhr QIq.
Import ffi.
Import QY0 QlJ QqJ QwG Qkx QBK QaMf QbQu QN4 QXc Qbf QyS QzE QFz Qxd QtW QjT QcM Qcg QbQc QrG Qbeo.
Import QbB Qs0 Qpb Quc QiY Qzz Qe3 Qvy.
Import MessageFields.
Import QNs Qlk QnO QV1 QdG Qde Qui QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN QEh QeU QWG QaAK Qa9S Qx3 Qa57 QtQ QcD Qgd QdH QaAQ QIT QJw QV5 Qk5 QbQb QZ5 QJL Qbep Qbeq Qwe.
Import Qm8 SiteEm Qr0.
Import QdM Qbj Qba QqB QdY QbZ QN9 Qpy Qje Qhr.
Import QaU Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QcY Qjo Qbl QbV Qpm QeA Qbb QakI QbLW Q6A QcX Qac Qeq Qd0 QDC Qrq QxF QQ3 QPY Qa6F Qlf QlV QaN QhW QTA QlR Qh1 Qc5 Q6l QcV QdU Qyo.
Import Qci Qber EndsPush QcP4 QNS QbQf QbQe QbQa Qa6I QzV.
Import Qpx Qa2 QkY Qgw QbY Qmy Qd5 Qag Qaf QAL QwH QyC.
Import Qaa Qut QlP Qdu QoZ QoI QqR QyG QEa Qc7 Qno QbD Qsc Qco Qax QAY QEV QEb QE8 Qgp QEm Qcx Qdr QcA ProtectedGlobal QA2.
Import Qmv Qmz Qkp QkV QcJ QT QN QkK QqD QIY QFV Qa0 QaZ QlQ Qqj Qec QLE Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY Qiy Qhi Qio QaO QfN Qap QcZ Qcc QCO Qpj Qpw Qbt QbX Qrx QJ Qay Qcv QmG Q6E Qah.
Import QbQr QA5 Qjr QbQs QkW SiteTracker.
Import QbQt QSk Qpz QkA QZ QFf Qv9.
Import Qau Qad QdA QjL QWv.
Import Qxw QLS Qv3 Qss QU Qdf QcL QQ Qfi QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8.
Import QN QT Qgu Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Qa0X Q78 Qa0Z QZ QfT QbJ Qa0K Qa5 QwB Qah QcD Qa0M Q4d QVZ Qa0e Qa0g QfN Qa0J Qpb Qa0N Qa0O QaL QaG QaY Qau Qiy QeY Qaw.
Import GasLimit.
Import Qak QCW Qat QaE Qi6 Qag QlN QdG Qpz QA5 Qcx Qby QcP5 QJK QcP6 Qx3 Qcc QRa Qxw Qv3.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition cr_ev:=match YLO with Seq a _=>a|_=>panLang.Skip end.
Definition cr_cur:=match YLO with Seq _(Seq b _)=>b|_=>panLang.Skip end.
Example cr_shape:YLO=Seq cr_ev(Seq cr_cur Yd5) /\cr_ev=Assign Global(strlit "ev")(Var Local(strlit "parent")) /\
exists e,cr_cur=Assign Global(strlit "cur_cont")e.
Proof. vm_compute;split;[reflexivity|split;[reflexivity|eexists;reflexivity]]. Qed.
Example fh_checks:no_return cr_ev=true/\no_return cr_cur=true/\no_return fd_if=true/\keeps_key(strlit "ev")Ymw fd_if=true/\YiEZ=Yi6.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Lemma YiEj {F}(w t:state 64 F)rv parent:code w=Yh ->FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent) ->evaluate(YiEZ,w)=(Some(panSem.Return rv),t) ->memory t(parent+n2w 16)%w=memory w(parent+n2w 16)%w.
Proof.
intros C Ev E.
destruct fh_checks as(_&_&_&_&Tl);rewrite Tl,finish_arena_code in E.
destruct(Ydv _ _ _ _ _(Ymq YiEh eq_refl)E)as(u&S&Next).
destruct(Ydv _ _ _ _ _(Ymq YiEi eq_refl)Next)as(v&Fc&Tail).
destruct(Yb5K(strlit "scratch_release")(strlit "scratch_ptr")(Yb5M(local_mark(strlit "child_mark")))w u ltac:(vm_compute;reflexivity)C S)as(m1&_&G1&M1&_).
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C).
destruct(Yb5K(strlit "frame_mem_release")(strlit "frame_mem_ptr")(Yb5M(local_mark(strlit "child_mem_mark")))u v ltac:(vm_compute;reflexivity)Cu Fc)as(m2&_&G2&M2&_).
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Fc)Cu).
unfold YiEg in Tail.
destruct(Yqx _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&value&z&Ar&Lr&Cr&Er).
assert(Lp:FLOOKUP Yh(strlit "pc_add")=Some([(strlit "n",One)],(Yi guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lr;rewrite Cv,Lp in Lr;destruct(_&&_)%bool in Lr;[injection Lr as<- _ _|discriminate Lr].
assert(Evv:FLOOKUP(globals(set_locals ls(dec_clock v)))(strlit "ev")=Some(ValWord parent)).
{ change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord parent));rewrite G2,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|].
rewrite G1,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Ev]. }
destruct(YaT0 _ z parent value 16 ltac:(vm_compute;reflexivity)ltac:(discriminate)Evv Cr)as(Mz&_).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;[injection Er as _<-|discriminate Er].
cbn[memory set_locals empty_locals];rewrite Mz;change(memory v(parent+n2w 16)%w=memory w(parent+n2w 16)%w);rewrite M2,M1;reflexivity.
Qed.
 
Theorem YiEk(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:YEp fin child rec parent prev ->
(forall sn mid,lreach(Yi guestFn_finish_child)fin Ycs sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8) ->evaluate(Yi guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->exists sp cap,Yj fin parent 16=panSem.Word sp/\Yj fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\
Yj t parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr Run.
pose proof EF as(rd' &cp' &hp' &ew' &b' &sp' &cap' &fp' &_&M&_&Cur&_&G0&_).
destruct(YgA0 fin t rv rec parent Cur G0 Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt&Hr&Hp).
assert(Csn':code sn=Yh)by(change(code(Yl sn)=Yh);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(YlD(strlit "parent")Ycs eq_refl _ _ _ Pre I);exact Hp).
destruct cr_shape as(Sh&Sev& (e8&Scur)).
destruct fh_checks as(Nev&Ncur&Nif&Kif&_).
rewrite Sh in Rest,Pmid.
destruct(Ydv cr_ev _ mid _ _(fun a b x Bad=>no_return_sound(cr_ev,a)Nev _ _ Bad x eq_refl)Rest)as(a1&A1&R1).
destruct(Ydv cr_cur _ a1 _ _(fun a b x Bad=>no_return_sound(cr_cur,a)Ncur _ _ Bad x eq_refl)R1)as(ds&A2&R2).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Pmid(l_seqr _ _ _ _ A1))(l_seqr _ _ _ _ A2))as Pds.
assert(Cds:code ds=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cm)).
rewrite Sev in A1;destruct(Yftq _ _ _ _ A1)as((v1&V1&G1) &_).
cbn[eval]in V1;unfold Ya in Pm;rewrite Pm in V1;injection V1 as<-.
rewrite Scur in A2;destruct(Yftq _ _ _ _ A2)as(_&K2).
assert(Evds:FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent))by(rewrite K2 by(intro X;vm_compute in X;discriminate X);exact G1).
rewrite(proj1 fd_shapes)in R2,Pds.
destruct(Ydv fd_if YiEZ ds _ _(fun a b x Bad=>no_return_sound(fd_if,a)Nif _ _ Bad x eq_refl)R2)as(w&Ei&Et).
destruct(YiEf fin ds w child rec parent prev EF Cr(lrs _ _ _ _ _ _ Pds(l_seql _ _ _))Ei)as(sp&cap&S&C&Room&Hw).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
assert(Cw:code w=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Ei)Cds).
assert(Evw:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite(Yar _ _(proj1 active_writer_table)(fd_if,ds)Cds Kif None w Ei);exact Evds).
unfold Yj in*;rewrite Mt,(YiEj w u rv parent Cw Evw Et);exact Hw.
Qed.
End QcP7.
Module QyK.
Import QaP QZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qu1 Qns Qiq Qcv QdY QlL QG.
Import QaX QJ Qab QQ QN QT FrameIterationWork.
Import QY Qad Qac Qbz Qbx Qa1 Qba QaF QbG Qaj Qqa Qag Qcc QkA.
Import Qaa QaK Qap SiteTracker Qae Qpz Qjr.
Import QdZ Qc7 QmY Qa0 Qpq Qmu Qyx QvL QmG QbE QIe QbK QkW QbQm Qzg QPR QDn Qwe QtU QBx QbRK Qacy Qlp QoN Qxc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import asm.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.
Import extra.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Lemma YiEl input ctxt s0 k lower head pre site fin a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start lower ->lower+1<=clock pre ->reached QG.entry_call start driver head ->Qbx.driver_prefix head pre ->Yam Yap pre=true ->reached QG.entry_call start YU(dec_clock pre) ->follows_route Ywd YU(dec_clock pre)Yl8 site ->child_run Yl8 site Qcv.finish_body fin ->w2n Yz<=w2n a ->memory fin a=memory(dec_clock pre)a.
Proof.
intros D start(Live&Restore&_)Late H P On At Route Edge High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
assert(Fin:Yl fin=Yl site)by(inversion Edge;reflexivity).
destruct(classic(YYY(dec_clock pre)))as[Same|Dirty].
- pose proof(YdEp _ site fin(proj1 Mi)Route Fin Same)as E.
change(memory(Yl fin)a=memory(Yl(dec_clock pre))a);rewrite E;reflexivity.
- destruct(YdEo _ site(proj1 Mi)Route)as(mid&ep&Step&Mid&Run&End).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Mid;exact Mi).
change(memory(Yl fin)a=memory(Yl(dec_clock pre))a);rewrite Fin,End,<-Mid.
change(memory ep a=memory mid a).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
+pose proof(YdzI mid ep(proj1 Mm)Zero Run)as Eq.
change(memory(Yl ep)a=memory(Yl mid)a);now rewrite Eq.
+destruct(Yez input ctxt s0 k QG.entry_call YU(dec_clock pre)(strlit "ev")D At ltac:(cbn;auto))as(child&Ev).
pose proof(YdzJ _ _ _ Route Step)as AtMid.
assert(F:YF fin child).
{ unfold YF;change(FLOOKUP(globals(Yl fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(Yar _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run).
change(FLOOKUP(globals(Yl mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ At(YdJ _ _ _ _ _ Route))Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:YCY mid child)by exact(YTX(dec_clock pre)mid child(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
exact(proj1(proj2(YgOo mid ep child Mm S(Yf4E _ _ child Mid(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))a High).
Qed.
Theorem YYU input ctxt s0 k lower head(x:state 64 HostMemory.HostMemory)ep en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start lower ->lower+1<=clock x ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->reached QG.entry_call start YU(dec_clock x) ->follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->
(forall a,w2n Yz<=w2n a ->memory en a=memory(dec_clock x)a) /\
(forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals en)key=FLOOKUP(globals(dec_clock x))key).
Proof.
intros D start Layout Late H Pre On Iter Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_child _ _ _ _ _ _(YdJ _ _ _ _ _ Route)Edge)as Visit.
split.
- intros a Hi;exact(YiEl input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Hi).
- intros key Key;destruct Key as[<-|[<-|[<-|[<-|[]]]]].
+exact(Ye0Q _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ye0Q _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ye0Q _ _(strlit "cur_cont")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ye0B _ _(strlit "ev")ltac:(left;reflexivity)(proj1 Mx)Visit).
Qed.
Theorem YiEm input ctxt s0 k lower head(x en ep:state 64 HostMemory.HostMemory)child rec parent prev(rd cp base sp cap fp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start lower ->lower+1<=clock x ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->reached QG.entry_call start YU(dec_clock x) ->follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached QG.entry_call start Qcv.finish_body en ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->
(((forall a,parent_watch parent prev a ->Yd8(w2n a)(globals(dec_clock x))))) ->
((FLOOKUP(globals(dec_clock x))(strlit "ev")=Some(ValWord child))) ->
((FLOOKUP(globals(dec_clock x))(strlit "cur_cont")=Some(ValWord rec))) ->
((memory(dec_clock x)rec=Word parent)) ->
((Yj(dec_clock x)rec 0=panSem.Word parent)) ->
((YH child)) ->
((YH parent)) ->
((w2n child+280<=w2n prev)) ->
((w2n prev+104<=w2n parent)) ->
((scratchStart<=w2n prev)) ->
((Ygu(dec_clock x)parent)) ->
((Yj(dec_clock x)parent 144=panSem.Word rd)) ->
((Yj(dec_clock x)parent 216=panSem.Word cp)) ->
(((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev))) ->
((Yj(dec_clock x)parent 8=panSem.Word base)) ->
((Yj(dec_clock x)parent 16=panSem.Word sp)) ->
((Yj(dec_clock x)parent 232=panSem.Word cap)) ->
((w2n sp<w2n cap)) ->
((w2n cap<=1024)) ->
((w2n base+32*w2n cap<=w2n parent)) ->
(((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base))) ->
((holds(suspended_output parent rec)(memory(dec_clock x)))) ->
((Yad(dec_clock x)parent)) ->
((FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp))) ->
((w2n fp<=w2n prev)) ->
(((forall ds a,lreach(Yi guestFn_finish_child)en Yd5 ds ->memory ds=memory en ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart))) ->
(((forall sn mid,lreach(Yi guestFn_finish_child)en Ycs sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16))) ->
(((forall ds v a,lreach(Yi guestFn_finish_child)en Yd5 ds ->evaluate(Ydb,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) ->
((YpU en child)) ->
(((forall sn mid,lreach(Yi guestFn_finish_child)en Ycs sn ->Yl sn=Yl en ->evaluate(Ycs,sn)=(None,mid) ->YpU mid child))) ->
(((forall x args body ls rt,lreach(Yi guestFn_finish_child)en Ydb x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YiY(set_locals ls(dec_clock x))parent(Yzf parent prev) /\YuS x(Yzf parent prev)))) ->YEp en child rec parent prev.
Proof.
intros D start Layout Late H Pre On Iter Route Edge Ven Rlo Rhi X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X18 X19 X20 X21 X22 X23 X24 X26 X27 X28 X29 X32 X33 X35 X36 X37 X38.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct(YYU input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
assert(Pk:forall off,off<280 ->memory en(parent+n2w off)%w=memory(dec_clock x)(parent+n2w off)%w)by(intros off O;exact(YgA3(dec_clock x)en parent rec Hi X7 Rlo Rhi off O)).
assert(R0:memory en(rec+n2w 0)%w=memory(dec_clock x)(rec+n2w 0)%w)by exact(YgA4(dec_clock x)en rec Hi Rlo Rhi 0 ltac:(lia)).
assert(E0:((forall a,parent_watch parent prev a ->Yd8(w2n a)(globals en))))by(intros a A;eapply YgA8;[exact Keys|exact(X0 a A)]).
assert(E2:(FLOOKUP(globals en)(strlit "ev")=Some(ValWord child)))by(rewrite(Keys(strlit "ev"))by(cbn;tauto);exact X2).
assert(E3:(FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact X3).
assert(E28:(FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp)))by(rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact X28).
assert(E4:(memory en rec=Word parent))by(pose proof R0 as R;rewrite(proj1 WORD_ADD_0)in R;rewrite R;exact X4).
assert(E5:(Yj en rec 0=panSem.Word parent))by(unfold Yj in*;rewrite R0;exact X5).
assert(E12:(Yj en parent 144=panSem.Word rd))by(unfold Yj in*;rewrite Pk by lia;exact X12).
assert(E13:(Yj en parent 216=panSem.Word cp))by(unfold Yj in*;rewrite Pk by lia;exact X13).
assert(E18:(Yj en parent 8=panSem.Word base))by(unfold Yj in*;rewrite Pk by lia;exact X18).
assert(E19:(Yj en parent 16=panSem.Word sp))by(unfold Yj in*;rewrite Pk by lia;exact X19).
assert(E20:(Yj en parent 232=panSem.Word cap))by(unfold Yj in*;rewrite Pk by lia;exact X20).
assert(E11:(Ygu en parent))by exact(YgA5(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X11).
assert(E26:(holds(suspended_output parent rec)(memory en)))by exact(YgA7(dec_clock x)en parent rec Hi X7 Rlo Rhi X26).
assert(E27:(Yad en parent))by exact(YgA6(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X27).
exact(YgBO input ctxt s0 k en child rec parent prev rd cp base sp cap fp D Ven E0 Men E2 E3 E4 E5 X6 X7 X8 X9 X10 E11 E12 E13 X14 E18 E19 E20 X21 X22 X23 X24 E26 E27 E28 X29 X32 X33 X35 X36 X37 X38).
Qed.
Theorem YiEn input ctxt s0 k lower(fin:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start lower ->lower<=clock fin ->reached QG.entry_call start Qcv.finish_body fin ->YF fin child ->YH child ->YpU fin child.
Proof.
intros D start Layout Late Hit Ev Fc.
destruct(proj1(YgOp input ctxt s0 k lower fin child D Layout Hit Late Ev))as(hp&a&b&_& (Ac&St&A20&S52&AR&SR&Ap1&Ap2&Ap3)).
right;exists Yz,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YdCr _ _ _ AR)(conj(YdCr _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yz)with scratchStart;destruct Fc as(L&_);lia.
Qed.
End QyK.
Module QqI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Quq Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont Qot Qs2 Qs7 Qtd Qux Qh7 Qsr Qtw.
Import Qm8 SiteEm Qr0 Qtj QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qhv Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3 QhK Qbb QhN QsH QsE Qfb QaU Qtr Qad Qau Qaw QbI QsN QcA Qbw QqX.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import SourceSemantics.
Import asm.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr QcJ QY Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QJw QV5 Qk5 QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QA1 Qi6 QdI QbB Qj0 QlJ.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ QhF QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR QmI QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QbF Qcm Qbs Qbh Qb9 Qcp QMj QJS Qbm QfS QaI Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QzE QNH Q7y QSK.
Import QtW QGE QBq Qgk QkM Qkz Q5B QdT Qet Qew Qfw QvT QQ9 Qcc Qxw QiF Qoj Qe0 QOP Q74 QdN QhC QpQ.
Import QxL QRO QQk QHa QDg QoF Qdv QaD QkZ ProtectedGlobal Qar QaH.
Import QPY Qb5F Q9M QO9 QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw QcX QaN QbDB Qci Q6h Q8H Qpz Qjr QaO Q5L QAf Qa2 Qi7 Qjx.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg QqR QoI QhN QsH QsE Qfb Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QcY QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QqX Qbt Qd0 QsA.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv QdT Q91 Q76 Q86 Qh5 QMF QhC QQ9 Qqy Qd5.
Import QbQY QQz QPa Qxw Qkz Qgk QHa.
Import QSO QDC QBr QdZ Qei QbD Qd3 Qac Qql QcD QbH QRa QdH.
Import QaG Qay Qa0 Qat QaE QgA Qlk Qa2 QaO QaL QcS Q9k Qom Qmk QCW QuW Q8b Qpj QeP QxO QakY Qy7 QyS Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qkx Qo3.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qau Qaw Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu.
Import QNS QPY Qpz Qv3 QU QpU QaF QZ Qap Qbl QY SiteTracker QbQJ QJ QQ QT QN Qaa Qab Qby Qcx QcY QxF ProtectedGlobal.
Import QaP QWy QIe QbK QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbI QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QDx Qew Qfw QdR Qns Qag Qcc Qqa QBK Qjr Qbf QlL Qc8 Qch Qsa Qaj Qav Qai.
Import QbG Qak Qad Q77 QRo Qbg Qbn QOx QHM Qae Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq Qc7 QaV QbQr QbQt QkA Q2W Qcv QzV.
Import ffi.
Import QT QN Qaa QJ QY0 QlJ QqJ QwG Qkx QBK Qaf QaMf QxF QbQu QN4 QXc QQ Qap QiD QbV Qbf Qa8 QaO Qak QaG QqD QY QyS Qjr Qci QzE Qcv QFz Qxd QtW QaZ Qag QZ5 QaC.
Import SiteTracker Qa0.
Open Scope N_scope.
Lemma YiEo(P:Prop){d:Decision P}:P ->bool_decide P=false ->False.
Proof. intros H E;rewrite(proj2(bool_decide_spec P)H)in E;discriminate E. Qed.
 
Lemma YiEp {F} p(s:state 64 F)q u:lchild p s q u ->forall rp zp rq zq,evaluate(p,s)=(rp,zp) ->evaluate(q,u)=(rq,zq) ->clock zp<=clock zq.
Proof.
intros C rp zp rq zq Ep Eq;destruct C.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
destruct(bool_decide _)eqn:B in Ep;[|exfalso;refine(YiEo _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(evaluate(p,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite<-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _<-;apply N.eq_le_incl;reflexivity.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,Eq in Ep.
destruct rq;[injection Ep as _<-;apply N.le_refl|exact(evaluate_clock _ _ _ _ Ep)].
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,H,Eq in Ep.
injection Ep as _<-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
cbv beta iota delta[ValWord]in Ep.
destruct(negb(bool_decide(w=n2w 0)))in Ep,Eq;rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,Eq in Ep.
destruct rq as[r0|];[destruct r0|];try(injection Ep as _<-;apply N.le_refl);exact(evaluate_clock _ _ _ _ Ep).
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H2 in Ep.
destruct H3 as[-> | ->];rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- destruct H as(vs&A&L&Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(tag=tag))eqn:B in Ep;[|exfalso;refine(YiEo _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
rewrite H1 in Ep;rewrite H3 in Ep.
destruct(bool_decide(shape_of exn=sh))eqn:B2 in Ep;[|exfalso;refine(YiEo _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep;rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- destruct H as(vs&A&L&Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(shape_of val=sh))eqn:B1 in Ep;[|exfalso;refine(YiEo _ _ B1);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(bool_decide(shape_of val=rt))eqn:B2 in Ep;[|exfalso;refine(YiEo _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep.
destruct(evaluate(q,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite<-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _<-;apply N.eq_le_incl;reflexivity.
Qed.
 
Theorem YiEq {F} root(s:state 64 F)q u:lreach root s q u ->forall r z rq zq,evaluate(root,s)=(r,z) ->evaluate(q,u)=(rq,zq) ->clock z<=clock zq.
Proof.
intros R;induction R as[|p0 s0 q0 u0 R IH C];intros r0 z rq zq Er Eq.
- rewrite Er in Eq;injection Eq as _<-;apply N.le_refl.
- destruct(evaluate(p0,s0))as[rp zp]eqn:Ep.
pose proof(IH r0 z rp zp Er eq_refl)as A1.
pose proof(YiEp _ _ _ _ C _ _ _ _ Ep Eq)as A2.
lia.
Qed.
End QqI.
Module Qu5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qag Qcc Qqa QBK Qjr Qbf Qbg QlL.
Import SourceSemantics.
Import QlL Qc8 Qch Qsa Qaj Qav Qai.
Import lemmas.
Import asm.
Import QNS QvL QRa QQz SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qv3 Qrq QxF QmG QyS QBr QpU QaF Qao QdZ Qei Qce QbD QJ Qpj Qab Qaa QcX Qby Qd3.
Import QSO QhF QAv Q9L QDx QSN QLT Qcp Qas Qkt QsL Qwt QU Qaw Qat QaE Qxa QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Qabg Qabh Qp2 QeQ Qbh QVz QCw Qabj QZW Qby QjS Qacy QkW QkA QhF.
Import QT QN QU Qbk QdL Qi7 QaP Qap QaF Qjx Qeh QaK FrameIterationWork QJ Qac.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Quq Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont Qot Qs2 Qs7 Qtd Qux Qh7 Qsr Qtw.
Import Qm8 SiteEm Qr0 Qtj QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qhv Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3 QhK Qbb QhN QsH QsE Qfb QaU Qtr Qad Qau Qaw QbI QsN QcA Qbw QqX.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QJ Qaf Qbt ProtectedGlobal.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr QcJ QY Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QJw QV5 Qk5 QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QA1 Qi6 QdI QbB Qj0 QlJ.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR QmI QgH.
Import QNB QJa QNf QaC QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QbF Qcm Qbs Qbh Qb9 Qcp QMj QJS Qbm QfS QaI Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QzE QNH Q7y QSK.
Import QtW QGE QBq Qgk QkM Qkz Q5B QdT Qet Qew Qfw QvT QQ9 Qcc Qxw QiF Qoj Qe0 QOP Q74 QdN QG QhC QpQ.
Import QxL QRO QQk QHa QDg QbD Qaf QQ QoF Qdv QaD QkZ ProtectedGlobal QaA Qar QaH.
Import QPY Qb5F Q9M QO9 QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw QcX QaN QbDB Qci Q6h Q8H Qpz Qjr QaO Q5L QAf.
Import QT QN QU Qa2 Qbk QdL Qi7 Qap QZ QY QaF Qjx QaK QaJ FrameIterationWork QJ Qac.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg QqR QoI QhN QsH QsE Qfb Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaB QqX Qbt Qd0 QsA.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv QdT Q91 Q76 Q86 Qh5 QMF QhC QQ9 Qqy Qd5.
Import QbQY QQz QPa Qxw Qkz Qgk QHa.
Import QSO QDC Qjr QBr QdZ Qei Qce QbD Qd3 Qac Qql QcD QbH QRa QdH.
Import QaG Qay Qa0 Qat QaE QgA Qlk Qa2 QaO QaL QcS Q9k Qom Qmk QCW QuW Q8b Qpj QeP QxO QakY Qy7 QyS Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qkx Qo3.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qau Qaw Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu.
Import QNS QPY Qpz Qv3 QU QpU QaF QZ Qap Qbl QY SiteTracker QbQJ QJ QQ QT QN Qao Qaa Qab Qby Qcx QcY QxF Qag ProtectedGlobal Qcc.
Import QaP QWy QIe QbK QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbI QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW.
Import QbG Qak Qad Q77 QRo Qbg Qbn QOx QHM Qae Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq Qc7 QaV QbQr QbQt QkA Q2W Qcv QzV.
Import ffi.
Import QT QN Qaa QJ QY0 QlJ QqJ QwG Qkx QBK Qaf QaMf QxF QbQu QN4 QXc QQ Qap QiD QbV Qbf Qa8 QaO Qak QaG QqD QY QyS Qjr Qci QzE Qcv QFz Qxd QtW QaZ Qag QZ5 QaC.
Import SiteTracker Qa0.
Import QqI QkW QkA QhF Qacy.
Open Scope N_scope.
 
Lemma prefix_child {F}(e sn:state 64 F):lreach(Yi guestFn_finish_child)e Ycs sn ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,Ycs<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(YfuB _ _ _ NW Rl)as ->.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- exfalso;refine(Yfu9 _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
 
End Qu5.
Module QcP8.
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
Import panSem.
Import lemmas.
Import alignment.
Import alist.
Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import QaF QJ QN QT Qap QZ QQ.
Import SiteTracker Qaa QaU QY Qab Qac QG.
Import QbD QU QbG Qae Qad Qby Qpz.
Import Qjr QaK FrameIterationWork QdZ Qc7 Qba Qcg.
Import Qa1 QdY QmY Qpq Qcv Qmu Qyx QvL Qrq QxF QmG QpU Qpj Q2W Qaj Qai QbE QaX QzV Qv3 QIe QbK QkW QbQm Qzg QPR Qbx Qiq Qde QkA QbQr QbQt Qec QcW QiD QFz QJK QtU QJA QjT QcM Qwe Qlp QoN Qxc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Import QyK QJK Qwe QaP QZ Qu5 Qba Qa1 QbE Qcv Qaa QvL.
Theorem YiEr input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev rd cp hp ew base sp cap fp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcv.finish_body fin ->
(forall a,parent_watch parent prev a ->Yd8(w2n a)(globals fin)) ->evaluate(Yi guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Ygu fin parent ->Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(Yaa(memory fin)rec 80) ->scratchStart<=w2n(Yaa(memory fin)parent 24) /\
w2n(Yaa(memory fin)parent 24)+w2n(Yaa(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(Yi guestFn_finish_child)fin Yd5 ds ->memory ds=memory fin ->YF ds parent ->
(arm=YjF \/arm=Yld) ->evaluate(arm,ds)=(None,s) ->lreach(Yi guestFn_finish_child)fin Yso s ->eval s(Yk4 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Yaa(memory fin)rec 80) ->Yj s parent 24=Yj ds parent 24) ->
(forall ds a,lreach(Yi guestFn_finish_child)fin Yd5 ds ->memory ds=memory fin ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yi guestFn_finish_child)fin Yd5 ds ->memory ds=memory fin ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yi guestFn_finish_child)fin Ycs sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) ->
(forall ds v a,lreach(Yi guestFn_finish_child)fin Yd5 ds ->evaluate(Yh0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yi guestFn_finish_child)fin Yd5 ds ->evaluate(Ydb,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YpU fin child ->
(forall sn mid,lreach(Yi guestFn_finish_child)fin Ycs sn ->Yl sn=Yl fin ->evaluate(Ycs,sn)=(None,mid) ->YpU mid child) ->
(forall x args body ls rt,lreach(Yi guestFn_finish_child)fin Ydb x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YiY(set_locals ls(dec_clock x))parent(Yzf parent prev) /\YuS x(Yzf parent prev)) ->YLw fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Time Site Order Run M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
destruct(Yg9k fin t rv Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(Wmid:YLw fin mid parent prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K|NK].
- assert(Csn':code sn=Yh)by(change(code(Yl sn)=Yh);rewrite Fsn;exact(proj1 M)).
split.
+intros a A;pose proof(proj1(Yg8y parent prev a FrP Gp A))as Up.
pose proof(Order a A)as Oa;rewrite<-Gsn in Oa.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Ev).
destruct(YgOt input ctxt s0 k lower fin sn mid child rec D Layout Site Ev Cur Rlo FrC(Yac _ _ _ _ Psn)Fsn Child K Pre ltac:(lia))as(_&KeepMid&_).
rewrite(KeepMid a ltac:(lia)ltac:(right;lia)),Msn;reflexivity.
+exists ew;rewrite(Yg84 sn mid None Csn' Pre),Gsn;exact Emp.
- pose proof(YdEq sn mid NK Pre)as ->.
split;[intros a A;rewrite Msn;reflexivity|exists ew;rewrite Gsn;exact Emp]. }
pose proof(Yg9g fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB)as SW.
destruct(SW mid _ u Pmid Wmid Rest Logic.I)as(Wu& (ew' &Eu)).
split;[intros a A;rewrite Mt;exact(Wu a A)|exists ew';rewrite Gt;exact Eu].
Qed.
Lemma YiEs input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcv.finish_body fin ->YEp fin child rec parent prev ->evaluate(Yi guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->YLw fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Low Reach(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Run.
exact(YiEr input ctxt s0 k lower fin t rv child rec parent prev rd cp hp ew base sp cap fp D Layout Rlo Rch U P Low Reach H0 Run H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38).
Qed.
Theorem YiEt input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start lower ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcv.finish_body fin ->mapped fin ->YF fin child ->YH child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yj fin rec 0=panSem.Word parent ->Yj fin rec 8=panSem.Word prev ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yd8(w2n(rec+n2w 8)%w)(globals fin) ->evaluate(Yi guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev).
Proof.
intros D start Layout U P Low Reach M Act Fc Cur P0 P8 Rlo Rhi Ord Run.
destruct(YgA0 fin t rv rec parent Cur P0 Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt&Hr&Hp).
assert(Csn':code sn=Yh)by(change(code(Yl sn)=Yh);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(YlD(strlit "rec")Ycs eq_refl _ _ _ Pre I);exact Hr).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(YlD(strlit "parent")Ycs eq_refl _ _ _ Pre I);exact Hp).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct Fc as(FcL&FcH&FcA).
assert(Mid:Yj mid rec 8=panSem.Word prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K2|NK].
- assert(Ord':Yd8(w2n(rec+n2w 8)%w)(globals sn))by(rewrite Gsn;exact Ord).
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Act).
destruct(YgOt input ctxt s0 k lower fin sn mid child rec D Layout Reach Act Cur Rlo(conj FcL(conj FcH FcA))(Yac _ _ _ _ Psn)Fsn Child K2 Pre ltac:(lia))as(_&KeepMid&_).
assert(Off:w2n(rec+n2w 8)%w=w2n rec+8)by(apply Yq;lia).
unfold Yj;rewrite(KeepMid(rec+n2w 8)%w ltac:(lia)ltac:(left;lia)),Msn;exact P8.
- pose proof(YdEq sn mid NK Pre)as ->.
unfold Yj;rewrite Msn;exact P8. }
destruct(YgA1 mid u rec parent prev rv Cm Rm Pm Mid Rest)as(Ev&Cu).
rewrite Gt;exact(conj Ev Cu).
Qed.
Theorem YiEu input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start lower ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->lower<=clock y ->YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->Yj(dec_clock x)rec 8=panSem.Word prev ->w2n rec+104<=w2n child ->Yd8(w2n(rec+n2w 8)%w)(globals(dec_clock x)) ->
(forall mid ep en r z,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl(dec_clock x) ->evaluate(YfX,Ya0(dec_clock x))=(None,mid) ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached QG.entry_call start Qcv.finish_body en ->Yl en=Yl ep ->evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->YEp en child rec parent prev/\Yg9s en/\
(forall sn mid,lreach(Yi guestFn_finish_child)en Ycs sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8)) ->
(forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\Ybh y/\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory x)rec 56)) /\YF y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(Yaa(memory x)rec 48)) /\
exists en z rv,evaluate(Yi guestFn_finish_child,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z/\
YEp en child rec parent prev/\(forall sn mid,lreach(Yi guestFn_finish_child)en Ycs sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8) /\
(forall a,w2n Yz<=w2n a ->memory en a=memory(dec_clock x)a).
Proof.
intros D start Layout U P H Pre On Run Ony Step Low FrP Gp Sc Rlo Rhi P8x Rch Ord8 Shared.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Loop:reached QG.entry_call start Yb7 x)by exact(Yn _ _ _ _ _ _ H(Yck head x Pre)).
destruct(YeL x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:YlV y)by(destruct(YeL y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg9w(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&Out).
assert(Ven:reached QG.entry_call start Qcv.finish_body en)by exact(Yn _ _ _ _ _ _ Iter Visit).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct Out as[(rv&z&FRun&Fz&Cz)|(exn&z&Raised&_&Ck)];
[|exfalso;assert(Lz:lower<=clock z)by lia;destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before Raised eq_refl Lz)as(_&Room&_);exact(Yg9t en z exn Men Room Raised)].
assert(Lz:lower<=clock z)by lia.
destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before FRun I Lz)as(EF&_&Cr8).
destruct(YiEs input ctxt s0 k lower en z rv child rec parent prev D Layout Rlo Rch U P Lz Ven EF FRun)as(Wz& (ew&Ez)).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(destruct EF as(_&_&_&_&_&_&_&_&_&_&_&Cu&_);exact Cu).
destruct(YgA2 en z rec rv(proj1 Men)CurEn FRun)as(Fz3&Fz4).
assert(M56:memory en(rec+n2w 56)%w=memory(dec_clock x)(rec+n2w 56)%w).
{ apply(YiEl input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yz)with scratchStart;lia. }
assert(M48:memory en(rec+n2w 48)%w=memory(dec_clock x)(rec+n2w 48)%w).
{ apply(YiEl input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yz)with scratchStart;lia. }
assert(Rsp:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(Yaa(memory x)rec 48))).
{ change(FLOOKUP(globals(Yl y))(strlit "scratch_ptr")=Some(ValWord(Yaa(memory x)rec 48)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord(Yaa(memory x)rec 48)));rewrite Fz4;unfold Yaa;rewrite M48;reflexivity. }
assert(R3:FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory x)rec 56))).
{ change(FLOOKUP(globals(Yl y))(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory x)rec 56)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory x)rec 56)));rewrite Fz3;unfold Yaa;rewrite M56;reflexivity. }
assert(Hi:forall a,w2n Yz<=w2n a ->memory en a=memory(dec_clock x)a)by(intros a Ha;exact(YiEl input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Ha)).
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(P8en:Yj en rec 8=panSem.Word prev).
{ assert(H8:w2n Yz<=w2n(rec+n2w 8)%w)by(rewrite Yq by lia;change(w2n Yz)with scratchStart;lia).
unfold Yj;rewrite(Hi _ H8);exact P8x. }
assert(OrdEn:Yd8(w2n(rec+n2w 8)%w)(globals en)).
{ unfold Yd8;rewrite(Ye0Q _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
rewrite(Ye0Q _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit);exact Ord8. }
pose proof EF as(_&_&_&_&_&_&_&_&_&_&EvEn&_&_&G0en&FcEn&_).
destruct(YiEt input ctxt s0 k lower en z rv child rec parent prev D Layout U P Lz Ven Men EvEn FcEn CurEn G0en P8en Rlo Rch OrdEn FRun)as(Evz&Cuz).
assert(R5:YF y parent)by(unfold YF;change(FLOOKUP(globals(Yl y))(strlit "ev")=Some(ValWord parent));rewrite Fz;exact Evz).
assert(R6:FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev))by(change(FLOOKUP(globals(Yl y))(strlit "cur_cont")=Some(ValWord prev));rewrite Fz;exact Cuz).
split.
- intros a A;pose proof(proj1(Yg8y parent prev a FrP Gp A))as Up.
change(memory(Yl y)a=memory(dec_clock x)a);rewrite Fz;change(memory z a=memory(dec_clock x)a);rewrite(Wz a A).
apply(YiEl input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge).
change(w2n Yz)with scratchStart;lia.
- split;[exists ew;change(FLOOKUP(globals(Yl y))(strlit "evm_empty")=Some(ValWord ew));rewrite Fz;exact Ez|split;[exact R3|split;[exact R5|split;[exact R6|split;[exact Rsp|exact(ex_intro _ en(ex_intro _ z(ex_intro _ rv(conj FRun(conj Fz(conj EF(conj Cr8 Hi)))))))]]]]].
Qed.
End QcP8.
Module QcP9.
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
Import asm.
Import alignment.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import QG QT QN QQ Qap QY QaF QJ Qaf Qaa Qba Qa1 Qac QU QbE Qcv QkA Qjr Qaj Qai QvL.
Import SiteTracker QdZ Qae Qad Qacy QkW QbU.
Import Qc7 QbG Qmu QqI Qbwf Qu5 Qlp QoN Qxc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Open Scope N_scope.
Import Qu5 Qaa QkA Qap.
Theorem YiEv input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall rec,Ygo start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Qcv.finish_body fin ->evaluate(Yi guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->YF fin child ->YH child ->forall sn mid,lreach(Yi guestFn_finish_child)fin Ycs sn ->Yl sn=Yl fin ->evaluate(Ycs,sn)=(None,mid) ->YpU mid child.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc sn mid Lsn Frame Run.
assert(Lmid:lower<=clock mid)by(pose proof(YiEq _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Lfin:lower<=clock fin)by(pose proof(evaluate_clock _ _ _ _ RunAll);lia).
pose proof(proj1(YgOp input ctxt s0 k lower fin child D Layout Hit Lfin Ev))as R.
pose proof(YTX fin sn child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
assert(NR:YCY mid child).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(YdEq sn mid Other Run)].
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite(prefix_child fin sn Lsn);exact Ev).
exact(proj1(YgOt input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc(Yac _ _ _ _ Lsn)Frame Child Kind Run Lmid)). }
destruct NR as(hp&a&b&_& (Ac&St&A20&S52&AR&SR&Ap1&Ap2&Ap3)).
right;exists Yz,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YdCr _ _ _ AR)(conj(YdCr _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yz)with scratchStart;destruct Fc as(L&_);lia.
Qed.
Theorem YiEw input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r(child parent prev:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall rec,Ygo start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Qcv.finish_body fin ->evaluate(Yi guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->YF fin child ->YH child ->YH parent ->w2n child+280<=w2n parent ->Ygu fin parent ->YqY fin parent prev ->forall sn mid,lreach(Yi guestFn_finish_child)fin Ycs sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\
Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc Fp Gap Placed Room sn mid Lsn Frame Ch Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(proj1 M)as C.
pose proof(Yac _ _ _ _ Lsn)as Visit.
assert(Lmid:lower<=clock mid)by(pose proof(YiEq _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Csn:code sn=Yh)by(change(code(Yl sn)=Yh);rewrite Frame;exact(YP _ _ C _ _ Hit)).
assert(Gsn:globals sn=globals fin)by exact(f_equal(@globals 64 _)Frame).
assert(Msn:memory sn=memory fin)by exact(f_equal(@memory 64 _)Frame).
pose proof Placed as(base&sp&cap&fp&top&C8&C16&C232&Le&Cap&Lb&Fit&Tp&Fpt&Lfp&Ord&Top).
pose proof Fp as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:parent_fields fin mid parent).
{ intros i I;pose proof(YfTY i I)as Small.
destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(YdEq sn mid Other Run);unfold Yj;rewrite Msn;reflexivity. }
assert(A:w2n(parent+n2w i)%w=w2n parent+i)by exact(QvL.frame_offset parent i Fp Small).
assert(O:Yd8(w2n(parent+n2w i)%w)(globals sn))by(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]]).
assert(High:w2n Yz<=w2n(parent+n2w i)%w)by(change(w2n Yz)with scratchStart;lia).
assert(After:w2n child+280<=w2n(parent+n2w i)%w)by lia.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Ch;exact Ev).
destruct(YgOt input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc
Visit Frame Child Kind Run Lmid)as(_&Keep&_).
unfold Yj;rewrite(Keep(parent+n2w i)%w ltac:(lia) (or_intror After)),Msn;reflexivity. }
destruct(YhIM sn mid(w2n parent)Csn ltac:(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]])Run)as(fp' &sp' &Fp' &Sp' &Ord').
pose proof Fp' as Fm;rewrite(YhIL sn mid None Csn Run),Gsn,Fpt in Fp';injection Fp' as<-.
destruct Ord' as(O1&O2).
split.
{ exists base,sp,cap,fp,sp';rewrite(Fields 8 ltac:(cbn;tauto)),(Fields 16 ltac:(cbn;tauto)),(Fields 232 ltac:(cbn;tauto)).
refine(conj C8(conj C16(conj C232(conj Le(conj Cap(conj Lb(conj Fit(conj Sp'(conj Fm(conj Lfp(conj O1 O2))))))))))). }
split;[exact(YfTi fin mid parent prev Fields Room)|].
split;[exact(YhIO input ctxt s0 k fin sn mid D Hit Lsn Run)|].
split;[exact(Fields 16 ltac:(cbn;tauto))|split;[exact(Fields 232 ltac:(cbn;tauto))|exact(Fields 8 ltac:(cbn;tauto))]].
Qed.
End QcP9.
Module QcPA.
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
Import panSem.
Import lemmas.
Import alignment.
Import alist.
Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import QaF QJ QT Qap QZ QQ SiteTracker.
Import Qaa QaU QY Qab Qac QG QbD QbG Qae Qad Qby Qpz Qjr QaK.
Import FrameIterationWork QdZ Qc7 Qba Qcg Qa1 QdY.
Import QmY Qpq Qcv Qmu Qyx QvL QmG Qaj Qai QbE Qcx QaX Qkf Qa8 QIe QbK QkW QbQm Qzg QPR Qbx Qiq Qde QkA QbO Qja QcW QiD QjT QcM QBx QaKA Qb0 Qrk QAw Qxb Qqn Qec Qdb QcP7 QJL QlT Qlp QoN Qxc.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QcP8 QyK QcP9 Qwe QaP QZ Qu5 Qba Qa1 QbE Qcv Qaa QvL.
Theorem YiEx input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start lower ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->lower<=clock y ->YbS start x ->
(forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) ->
(forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 8=panSem.Word prev ->w2n(Yaa(memory x)rec 48)<=w2n prev) ->
(forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yj x rec 8=panSem.Word prev ->
(forall mid ep en r z,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl(dec_clock x) ->evaluate(YfX,Ya0(dec_clock x))=(None,mid) ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached QG.entry_call start Qcv.finish_body en ->Yl en=Yl ep ->evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->
(((forall ds a,lreach(Yi guestFn_finish_child)en Yd5 ds ->memory ds=memory en ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart))) /\
(((forall ds v a,lreach(Yi guestFn_finish_child)en Yd5 ds ->evaluate(Ydb,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\
(((forall x args body ls rt,lreach(Yi guestFn_finish_child)en Ydb x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YiY(set_locals ls(dec_clock x))parent(Yzf parent prev) /\YuS x(Yzf parent prev)))))) ->exists child rec parent prev rest root stack fp,Yaz x child rec/\nested_frames root stack((child,rec)::(parent,prev)::rest) /\
spill_chain x child rec((child,rec)::(parent,prev)::rest) /\launch_chain start x root rec stack/\parked_banks(memory x)((parent,prev)::rest)=true/\
Yad x child/\FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory x)fp((child,rec)::(parent,prev)::rest)=true/\
(forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\Ybh y/\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory x)rec 56)) /\YF y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\Yuw y parent prev/\Ygu y parent.
Proof.
intros D start Layout U P H Pre On Run Ony Step Low Bx SO SM CB.
destruct Bx as(child&rec&tail&root&stack&Ex&N&Ch&L&Pk&PB&fp&Fm&Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Loop:reached QG.entry_call start Yb7 x)by exact(Yn _ _ _ _ _ _ H(Yck head x Pre)).
destruct(YeL x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:YlV y)by(destruct(YeL y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg9w(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&_).
assert(Ven:reached QG.entry_call start Qcv.finish_body en)by exact(Yn _ _ _ _ _ _ Iter Visit).
destruct(YYU input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
pose proof Ex as((Act0&Cur0&_&_) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YF in*;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YYr start en rec(proj1 M)Ven CurEn)as(kd&G16&Nz).
assert(K:Yj x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_&FrH&_).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)by(apply Hi;rewrite Yq by exact Bd;change(w2n Yz)with scratchStart;lia).
unfold Yj in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yj in Z;rewrite Z in G16;injection G16 as<-;reflexivity. }
destruct(Yg91 x child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &Ord&Ev&Cr&Mr&R8&G0&Fc&Fp&Gap&Gp&Sc&PlP&B&S&C&Rm&Lim&Stop&End&PBp&Fpl&Rlo' &Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached QG.entry_call start Qcv.finish_body en ->evaluate(Qcv.finish_body,en)=(r,z) ->lower<=clock z ->YpU en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYU input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(YiEn input ctxt s0 k lower en0 child D Layout ltac:(lia)Ven0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached QG.entry_call start Qcv.finish_body en ->evaluate(Qcv.finish_body,en)=(r,z) ->lower<=clock z ->forall sn mid,lreach(Yi guestFn_finish_child)en Ycs sn ->Yl sn=Yl en ->evaluate(Ycs,sn)=(None,mid) ->YpU mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYU input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiEv input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:Yd8(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_&_&_& (b9&sp9&c9&fp9&top9&_&_&_&_&_&_&_&T9&F9&_&Fo9&_)) & (bb9&cc9&top8&_&_&T8&Le8&_) &_).
rewrite T9 in T8;injection T8 as<-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite Yq by lia;lia]]. }
assert(R216:Yj x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached QG.entry_call start Qcv.finish_body en ->evaluate(Qcv.finish_body,en)=(r,z) ->lower<=clock z ->
(forall sn mid,lreach(Yi guestFn_finish_child)en Ycs sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYU input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiEw input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0).
- unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(YgA5(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold Yj;rewrite(YgA3(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(Ybp x parent 144)as R144.
destruct(YiEu input ctxt s0 k lower head x y j child rec parent prev D Layout U P H Pre On Run Ony Step Low Fp Gp Sc Rlo Rhi R8 Rhi1 Ord8(fun mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz=>match CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz with
conj Mg(conj CMg IC)=>let RC:=RcMake ep en r z Route Edge Ven FRun Lz in
let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in
let RF:=RfMake ep en r z Route Edge Ven FRun Lz in
let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in
let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in
let EF:=YiEm input ctxt s0 k lower head x en ep child rec parent prev _(n2w 0)base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi
Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(conj(YgiS en child rec parent prev EF Cr2)Cr8)end))as(W&E&R3&R5&R6&Rsp& (en' &z' &rv' &FRun' &Fz' &EF' &Cr8' &Hi')).
destruct(YiEk en' z' rv' child rec parent prev EF' Cr8' FRun')as(sp0&cap0&S0&C0&Room0&Hz).
pose proof EF' as(_&_&_&_&_&sp1&cap1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&S1&C1&_&Lim1&_).
rewrite C0 in C1;injection C1 as<-.
assert(HBy:exists sp',Yj y parent 16=panSem.Word sp' /\w2n sp'<=w2n(Yaa(memory x)parent 232)).
{ exists(sp0+n2w 1)%w;split.
- unfold Yj;change(memory(Yl y)(parent+n2w 16)%w=panSem.Word(sp0+n2w 1)%w);rewrite Fz';exact Hz.
- assert(H232:w2n Yz<=w2n(parent+n2w 232)%w).
{ pose proof Fp as(FpL&FpH&_);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yz)with scratchStart;lia. }
assert(Cx:Yaa(memory x)parent 232=cap0).
{ unfold Yaa;change(theWord(memory(dec_clock x)(parent+n2w 232)%w)=cap0);rewrite<-(Hi' _ H232);unfold Yj in C0;rewrite C0;reflexivity. }
rewrite Cx,Yq by(assert(E1:1024<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(R9:Yuw y parent prev).
{ exists base,cap,(Yaa(memory x)rec 48).
split;[unfold Yj;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[unfold Yj;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[exact Rsp|split;[exact(SM rec prev Cr R8)|exact End]]. }
assert(R8p:Ygu y parent).
{ destruct HBy as(sp' &S' &Le').
destruct SW as[Z|SWc];[exfalso;exact(K Z)|].
unfold YYL,YcCk in SWc;rewrite !Bool.andb_true_iff,!N.leb_le in SWc.
destruct SWc as((_&_) & ((Lo56&Le56) &_)).
pose proof PlP as(b1&s1&c1&f1&t1&B1&_&_&_&_&Lb1&_).
rewrite B in B1;injection B1 as<-.
assert(Cx:Yaa(memory x)parent 232=cap)by(unfold Yaa;unfold Yj in C;rewrite C;reflexivity).
rewrite Cx in Le'.
pose proof(SM rec prev Cr R8)as Mp.
exists base,sp',cap,(Yaa(memory x)rec 56),(Yaa(memory x)rec 48).
split;[unfold Yj;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[exact S'|].
split;[unfold Yj;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[lia|split;[lia|split;[exact Lb1|split;[exact Stop|split;[exact Rsp|split;[exact R3|split;[lia|split;[lia|lia]]]]]]]]. }
exists child,rec,parent,prev,rest,root,stack,fp;repeat(split;[assumption|]);assumption.
Qed.
End QcPA.
Module QcPB.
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
Import panSem.
Import lemmas.
Import alignment.
Import alist.
Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QJ QT Qap QQ SiteTracker Qaa QaU.
Import QY Qac QG QbG Qae Qby Qpz.
Import QaK FrameIterationWork Qba Qcg Qa1 QdY QmY.
Import Qpq Qcv Qmu QvL QmG Qaj Qai QbE Qav QaX QIe QbQm Qzg QPR Qbx Qiq Qde QkA QcW Qxb Qgq Qec Qdb QH8 Qrz Qlp QoN Qxc.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QcPA Qwe QaP QZ Qu5 Qba Qa1 QbE Qcv Qaa QvL.
Theorem YiEy input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(lower+1) ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->lower+1<=clock y ->YbS start x ->
(forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\
(forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 8=panSem.Word prev ->w2n(Yaa(memory x)rec 48)<=w2n prev) /\
(forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yj x rec 8=panSem.Word prev ->
(forall mid ep en r z,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl(dec_clock x) ->evaluate(YfX,Ya0(dec_clock x))=(None,mid) ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached QG.entry_call start Qcv.finish_body en ->Yl en=Yl ep ->evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->lower+1<=clock z ->
(((forall ds a,lreach(Yi guestFn_finish_child)en Yd5 ds ->memory ds=memory en ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart))) /\
(((forall ds v a,lreach(Yi guestFn_finish_child)en Yd5 ds ->evaluate(Ydb,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\
(((forall x args body ls rt,lreach(Yi guestFn_finish_child)en Ydb x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YiY(set_locals ls(dec_clock x))parent(Yzf parent prev) /\YuS x(Yzf parent prev))))))) ->Yg7E start(lower+1).
Proof.
intros D start Layout U P Res head x y j H Pre On Run Ony Low Bx _ Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEx input ctxt s0 k(lower+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(evaluate_clock _ _ _ _ Run)as Ck.
assert(Cy:clock y<=clock x)by(change(clock y<=clock(dec_clock x))in Ck;unfold dec_clock in Ck;cbn in Ck;lia).
assert(Lx:lower<=clock x)by lia.
assert(Obs:Yd1 x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(R4:forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory x(parent+n2w i)%w).
{ intros i I;apply(W(parent+n2w i)%w);right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity]. }
exact(YgBP start x y lower child rec parent prev rest root stack fp M B U P Lx N Ch L Pk Fm Buf Cy Obs R3 R4 R5 R6 E R8 R9).
Qed.
End QcPB.
Module QON.
Import Qlp QcPA QcPB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfr QxY QkL QiM QfL Qdb QY Qgq Qh5 QaJ QcW FrameIterationWork Qba QbZ Qak QbV Qbx Qa1 QaK Qje Qai QaE Qcr QJ Qkq QcKD Qsu QN QG Qat Qi1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
 
Definition YiEz {F}(x:state 64 F):=exists child top tail p r,YaM x child top tail/\List.In(p,r)tail/\Yj x r 16=panSem.Word(n2w 2).
Lemma YiF0 input ctxt s0 k cut head x y j bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(cut+1) ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->YvU start cut ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->YbP(dec_clock x)y j ->
(YiEz x ->YeT x y bs tx msg fence first) ->YbS start y/\Ynz bs tx msg fence first y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Keys Step Pass.
split;[exact(YiEy input ctxt s0 k cut D Layout U P Res head x y j H Pre On Run Ony Low Bx Cost Step)|].
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEx input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yd1 x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaM x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
destruct(classic(YiEz x))as[Yes|No].
- exact(Yi0W bs tx msg fence first start x y child rec parent prev rest Bx C R5 R6 Obs(Pass Yes)Keys).
- inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
assert(Ct:YaM y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T);injection T as<- <- <-.
exact(YpA x y parent prev _ _ More(proj1(YpS _ _ _ _ _ Sub))Obs). }
apply(Yi0M bs tx msg fence first y parent prev rest Ct).
intros p r I Tag;exfalso;apply No.
exists child,rec,((parent,prev)::rest),p,r;split;[exact C|split;[exact I|]].
rewrite<-Tag;symmetry;apply Obs;exact(proj1(YpS _ _ _ _ _ Sub) (p,r)I 16 ltac:(cbn;tauto)).
Qed.
Definition YiF1 {F}(start head:state 64 F)cut bs tx msg fence first:=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->YbP(dec_clock x)y j ->
(YiEz x ->YeT x y bs tx msg fence first) ->YbS start y/\Ynz bs tx msg fence first y.
Definition YiF2 {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
(YbP(dec_clock x)y j ->YiEz x ->YeT x y bs tx msg fence first) /\
(~YbP(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->let a:=Ybk(Ya0(dec_clock x))pc in
~YeK a b ->List.In(w2n b)Yfr ->~Ymy a(w2n b) ->reached driver head YA a ->forall u,evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->YbS start y/\Ynz bs tx msg fence first y).
Lemma YiF3 {F}(start head:state 64 F)cut bs tx msg fence first Live:YiF1 start head cut bs tx msg fence first ->YiF2 start head cut bs tx msg fence first Live ->Yi0r start head cut bs tx msg fence first Live.
Proof.
intros Cleanup Effects x y j Pre On Run Next Lx Ly Time W Bank Keys Cases.
destruct(Effects x y j Pre On Run Next Lx Ly Time W Bank Keys)as(Pop&Dispatch).
destruct(classic(YbP(dec_clock x)y j))as[C|NC].
- exact(Cleanup x y j Pre On Run Next Time W Bank Keys C(Pop C)).
- destruct Cases as[C|(pc&b&Pc&Fetch&No&Writer&Bad&Site&u&Call&End)];[contradiction|].
exact(Dispatch NC pc b Pc Fetch No Writer Bad Site u Call End).
Qed.
End QON.
Module Qre.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QeZ BBCall QbRS QtP QkL Qhe QY QbRM Qh5 QcZ QbV QjX Qta QbO Qkq Qa8 Qi1.
Import QmR QcNY QaR QaF.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition YiF4 {F}(a u:state 64 F)bs tx msg fence first:=forall ev rec tail child fresh m,YaM a ev rec tail ->YaM u child fresh((ev,rec)::tail) ->YiM u fresh ev rec(n2w 2)m ->exists key,Yj u m 32=panSem.Word key/\
w2n child+280<=w2n(m+n2w 32)%w/\Ycb u bs tx msg fence first key.
 
Definition YiF5 {F}(a u:state 64 F)bs tx msg fence first:=forall key,YiAp a u key ->Ycb u bs tx msg fence first key.
Lemma YiF6 {F}(a u:state 64 F)bs tx msg fence first:YiAq a u ->YiF5 a u bs tx msg fence first ->YiF4 a u bs tx msg fence first.
Proof.
intros(c&r&cm&key&Act&Cur&_&_&Slot&Addr&Above&Trace)Hold
ev rec tail child fresh m Ca Cu Link.
pose proof Cu as(E&R&_);unfold YF in Act.
rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
rewrite(proj2(proj2(proj2 Link)))in Slot;injection Slot as<-.
exists key;split;[exact Addr|split;[exact Above|]].
exact(Hold key Trace).
Qed.
Lemma YiF7(start a u:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec tail root stack:YaM a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YUX start a a u ev rec tail lower/\YiF4 a u bs tx msg fence first ->YeT a u bs tx msg fence first ->Ynz bs tx msg fence first a ->Ynz bs tx msg fence first u.
Proof.
intros C Nest[((Out&Obs) &_)|((Obs&_&_&child&fresh&kind&m&Et&Ct&_&_&_&NZ&Link&_) &New)]Pass Keys.
- pose proof(proj1 Out)as(E&R&_).
exact(Yi0O bs tx msg fence first a u ev rec tail root stack C Nest E R Obs Pass Keys).
- pose proof(proj1(YpS _ _ _ _ _ Nest))as Links.
pose proof(YpA a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaM u child fresh((ev,rec)::tail))by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
refine(Yi0Q bs tx msg fence first a u ev rec tail root stack child fresh
C Nest Next Obs Pass _ Keys).
intros Tag pm Field.
pose proof Link as(_&_&T&Fld).
rewrite T in Tag;injection Tag as Eq;subst kind.
rewrite Fld in Field;injection Field as<-.
exact(New ev rec tail child fresh m C Next Link).
Qed.
Definition YiF8 {F}(a u:state 64 F)(v:N):=List.In v Yn2/\
((v=244 \/v=250) ->exists z,YgBV a z v/\u=set_locals(locals a)z) /\
(v=242 ->exists z,YgBm a z/\u=set_locals(locals a)z) /\
(v=241 ->exists z,YgBq a z/\u=set_locals(locals a)z) /\
((v=240 \/v=245) ->exists z,Y5P a z v/\u=set_locals(locals a)z).
End Qre.
Module QeX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeZ BBCopy QKv QkL QiM QfL Qdb Qte QuH Qj2 QaJ QcW FrameIterationWork Qba QbZ Qak QjB Qbx Qa1 QaK Qje QaE Qcr QzT QJ Qkq QON QN QAa Qat Qqu Qt3 Qh9 Qi4.
Import Qre.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Lemma Yxv v:List.In v Yfr ->v<>86/\v<>87/\~List.In v YfUb/\v<>81/\v<>82/\v<>83/\
v<>243/\v<>253/\~List.In v[55;57;62;94;82;83] /\v<>32.
Proof.
assert(Checked:forallb(fun x=>negb(existsb(N.eqb x)(YfUb++[86;87;81;82;83;243;253;55;57;62;94;32])))Yfr=true)by(vm_compute;reflexivity).
intros I;pose proof(proj1(forallb_forall _ _)Checked v I)as N.
apply negb_true_iff in N.
assert(Not:~List.In v(YfUb++[86;87;81;82;83;243;253;55;57;62;94;32])).
{ intro Yes;apply Bool.diff_false_true;rewrite<-N;apply existsb_exists;exists v;split;[exact Yes|apply N.eqb_refl]. }
rewrite in_app_iff in Not;cbn[List.In]in Not|-*;intuition congruence.
Qed.
Lemma YBr {F}(x y:state 64 F)j pc(b:word 8):let a:=Ybk(Ya0 x)pc in
eval x(Ya9(strlit "ev")0)=Some pc ->eval a Yaq=Some(ValWord(w2w b)) ->
~YeK a b ->List.In(w2n b)Yfr ->Yq2 x y j.
Proof.
intros a Pc Fetch No Writer.
destruct(Yxv _ Writer)as(J&Ji&Ar&LoadN&Wide&Narrow&_).
assert(Bad:Yp9(w2n b)=false).
{ destruct(Yp9 _)eqn:E;[exfalso;apply No;left;exact(YfMk b E)|reflexivity]. }
assert(Code:forall v,v<256 ->eval a Yaq=Some(ValWord(n2w v)) ->w2n b=v).
{ intros v Small Fv;unfold w2w in Fetch;rewrite Fv in Fetch;injection Fetch as Eq.
pose proof(w2n_lt b)as B;change(dimword 8)with 256 in B.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
assert(Other:forall(c:word 8),eval a Yaq=Some(ValWord(w2w c)) ->w2n b=w2n c).
{ intros c;apply Code;exact(w2n_lt c). }
split;[split;[split;[split|]|]|].
- right;split;[right;exists pc,b;tauto|].
intros(p&c&P&G&I);rewrite Pc in P;injection P as<-;apply Ar;now rewrite(Other c G).
- right;intros(p&P&G);rewrite Pc in P;injection P as<-;exact(LoadN(Code 81 ltac:(lia)G)).
- right;intros((p&P&G) &_);rewrite Pc in P;injection P as<-;exact(Narrow(Code 83 ltac:(lia)G)).
- right;intros((p&P&G) &_);rewrite Pc in P;injection P as<-;exact(Wide(Code 82 ltac:(lia)G)).
- right;intros(p&c&P&G&ev&E&Short);rewrite Pc in P;injection P as<-.
apply No;right;right;exists ev;split;[exact E|].
unfold w2w;rewrite(Other c G);exact Short.
Qed.
Import HostMemory.
Definition YNZ {F}(a:state 64 F)(v:N):=v=71 \/v=255 \/v=93 \/v=84 \/v=85 \/
(v=49 \/v=63) \/v=59 \/ (v=60/\Yd9 a) \/ (List.In v Ym5/\Yd9 a).
Definition YqA(start:state 64 HostMemory.HostMemory)lower:=dispatch_ready 71 YiB2 start lower/\
(forall byte,List.In byte Ym5 ->dispatch_ready byte YiBo start lower) /\
dispatch_ready 255 Yu3 start lower/\
dispatch_ready 93 Yi2F start lower/\
dispatch_ready 84(Y1I start)start lower/\
dispatch_ready 85(Yw2 lower)start lower/\
YSc[60;59]start lower.
Definition YiF9 {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
(YbP(dec_clock x)y j ->YiEz x ->YeT x y bs tx msg fence first) /\
(~YbP(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->let a:=Ybk(Ya0(dec_clock x))pc in
~YeK a b ->List.In(w2n b)Yfr ->~Ymy a(w2n b) ->reached driver head YA a ->forall u,evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->
((YNZ a(w2n b) \/List.In(w2n b)Yn2) ->YeT a u bs tx msg fence first) /\
(~YNZ a(w2n b) ->YbS start y ->
(YiF8 a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YiF5 a u bs tx msg fence first) /\
(~List.In(w2n b)Yn2 ->Ynz bs tx msg fence first y))).
End QeX.
Module QcPC.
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
Import asm.
Import QbY2 QY Qk5 Qj2 Qb0 QZ Qap Q0E QaU QpP QQ Qfb Qab QcOL QcOP QN Qks QbDM Qau Qa5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Lemma YiFA {F} base0 off(s t:state 64 F)ev rec err:mapped s ->YH ev ->YQ7 ev base0 off ->w2n rec+104<=w2n ev ->Y8 s ->child_arena s rec ->Yaz s ev rec ->evaluate(Ybo,s)=(Some(Exception evm_tag err),t) ->Yj t base0 off=Yj s base0 off.
Proof.
intros M Fr Loc Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfSs s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdA s u ev rec).
{ apply(Yfys s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[YjD List.In]in*;tauto. }
assert(Il:Yj last base0 off=Yj u base0 off).
{ destruct Cases as[->| ->].
- exact(YiD0 base0 off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch eq_refl).
- assert(Gu:Y8 u)by(unfold Y8,YaK in*;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena in*;rewrite Gl;exact Ar).
apply(proj2(YgSj u last rec err Mu Gu Au Branch));destruct Loc as[(-> & ->)|Low];[right|left;lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yj in Il|-*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),Il.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YiCy ev base0 off _ Fr Loc);lia.
Qed.
Lemma YiFB {F} base0 off(s t o:state 64 F)ev rec r:mapped s ->YH ev ->YQ7 ev base0 off ->w2n rec+104<=w2n ev ->rjbL o ev rec s ->evaluate(Ybo,s)=(r,t) ->Yaf r ->
(r=Some(panSem.Return(ValWord(n2w 1))) ->Yj t base0 off=Yj s base0 off) ->Yj t base0 off=Yj s base0 off.
Proof.
intros M Fe Loc Gap((Sen&_) &_&Aen)Run Fl Success.
destruct r as[[| | | |flag|tag err|evt]|];try contradiction Fl.
- destruct(classic(flag=ValWord(n2w 1)))as[->|Rej];[apply Success;reflexivity|].
exact(YiD1 base0 off s t ev rec flag M Fe Loc Gap Sen Run Rej).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Ca:child_arena s rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(YiFA base0 off s t ev rec err M Fe Loc Gap Aen Ca Sen Run).
Qed.
End QcPC.
Module QcPD.
Import QaN QcOL.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QaB Qxo Q7E QbfQ Qcf Qx7 QjF QY QT Qk5 QU Qb0 Qap Qf1 QEr QaU QCF QJc QEe QRl Qbn QbNL QjX QpP QaN QQ Qfb Qbk Qab QcO6 QJ Qac Qah QcOQ QVx QcPC QN QkJ QR9 QcJ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YiFC base off(e t:S)ev rec op r:
(op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->
(forall pre rr,evaluate(YeC op,e)=(rr,pre) ->YaX rr ->rjbL e ev rec pre/\Yj pre base off=Yj e base off) ->paid_ready e(YaA op) ->evaluate(Yi(YaA op),e)=(r,t) ->Yaf r ->
(forall en mid,reached(Yi(YaA op))e(Yi guestFn_generic_call)en ->rjbL e ev rec en ->YAb en ->evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeC op,e)=(None,pre) ->caller_path Yb0 tgt v(Yi(YaA op))e ->Yy pre=Yy v ->Yy en=Yy v ->YEx v en ->Yj mid base off=Yj en base off) ->Yj t base off=Yj e base off/\
(forall err,r=Some(Exception evm_tag err) ->Yaz t ev rec).
Proof.
intros Op M Fe Gap Loc Prefix Ready Run Fl Success.
set(p:=Yi(YaA op))in*.
assert(Cut:exists tgt reject pay,prefix_target Yb0 nil p=Some tgt/\
tgt=Seq(If YzC reject pay)QEr.after_started/\
QcJ.falls_through(If YzC reject pay)=true/\
(reject=Yy5 \/reject=YBI) /\(pay=cc_pay \/pay=Yu1)).
{ unfold p;destruct Op as[->| ->].
- exists YRX,YBI,Yu1;destruct call_cut as(C&Sh&Ft);rewrite call_tail_shape in Sh;auto 7.
- exists YRY,Yy5,cc_pay;destruct cc_cut as(C&Sh&Ft);rewrite cc_tail_shape in Sh;auto 7. }
destruct Cut as(tgt&reject&pay&Cut0&Sh&FT&Kr&Kp).
assert(PathCase:evaluate(YeC op,e)=(r,t) \/exists u last,caller_path Yb0 tgt u p e/\reached p e tgt u/\evaluate(tgt,u)=(r,last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- destruct(YgK _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YDJ _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run). }
assert(Flow:YaX r)by(destruct r;exact Fl||contradiction).
destruct PathCase as[Early|(u&last&Path&Site&Bind)];[destruct(Prefix t r Early Flow)as((B&_) &Pointer);exact(conj Pointer(fun _ _=>proj1 B))|].
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(K:Yj u base off=Yj e base off)by(unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory u);exact Slot).
rewrite<-K;unfold Yj;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last).
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Cases:(exists m,evaluate(If YzC reject pay,u)=(None,m) /\
evaluate(QEr.after_started,m)=(r,last)) \/exists err,evaluate(If YzC reject pay,u)=(Some(Exception evm_tag err),last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- left;exact(YaD _ _ _ _ _ FT Bind).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(seq_split _ _ _ _ _ Bind)as[H|(_&Throw)];[now left|right;exists err;exact Throw]. }
destruct Cases as[(m&IfRun&TailRun)|(err&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
assert(Tail:Yaz m ev rec ->Yj m base off=Yj u base off ->Yj last base off=Yj u base off/\ (forall err,r=Some(Exception evm_tag err) ->Yaz t ev rec)).
{ intros St Same;split.
2:{ intros err _;apply(Yep last t ev rec(f_equal(@Yy HostMemory.HostMemory)Exit)).
exact(proj1(YMK m last m ev rec _ 1 r started_tail_checked Mm Fe Gap(conj St(fun _ _=>eq_refl))TailRun Flow)). }
rewrite<-Same;destruct(YiCj m ev rec base off Fe Gap St Loc)as(Cls&_&Words&Apart&_).
exact(YfAr _ m last ev rec 1 _ _ started_tail_checked Mm Fe Gap Words Apart Cls TailRun Flow). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
refine(Tail _(YiD4 base off u m e ev rec _ None Kr Mu Fe Gap Loc Q IfRun Logic.I)).
destruct Kr as[->| ->].
*exact(proj1(proj1(Yfz9 u m e ev rec Mu Fe Gap Q IfRun))).
*exact(proj1(proj1(YfzK u m e ev rec Mu Fe Gap Q IfRun))).
+destruct(Yg0R pay _ _ _ _ Kp(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
assert(Keep:Yj mid base off=Yj en base off).
{ apply(YiFB base off en mid e ev rec _ Men Fe Loc Gap Ien Call Logic.I).
intro One;rewrite One in Call;refine(Success en mid Inner Ien _ Call pre u tgt Exec Path Data MGen Addresses).
exact(Y3j _ _ e pre u en Exec Inner Data(eq_trans MGen(eq_sym Data))Addresses(Ready _ _ _ Exec Path Data)). }
assert(Km:Yj m base off=Yj u base off).
{ unfold Yj in Keep|-*;now rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),Keep,(f_equal fst MGen:memory en=memory u). }
destruct(classic(flag=ValWord(n2w 1)))as[->|Rej].
*assert(Hs:Ya m(strlit "started")(n2w 1))by exact Sm.
destruct(Y2q m last _ Hs TailRun)as(v& ->).
split;[rewrite(QEr.started_skip m last v Hs TailRun);exact Km|intros err Bad;discriminate Bad].
*refine(Tail _ Km);apply(Yep mid m ev rec(f_equal(@Yy HostMemory.HostMemory)SFm)).
exact(proj1(proj2(Yfyx en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej))).
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+split;[exact(YiD4 base off u last e ev rec _ _ Kr Mu Fe Gap Loc(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow eq_refl)|].
intros err0 _;apply(Yep last t ev rec(f_equal(@Yy HostMemory.HostMemory)Exit)).
pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
destruct Kr as[->| ->].
*exact(proj1(proj1(YfzA u last e ev rec err Mu Fe Gap Q IfThrow))).
*exact(proj1(proj1(YfzL u last e ev rec err Mu Fe Gap Q IfThrow))).
+assert(H:exists en mid,reached p e(Yi guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yi guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yl last=Yl mid).
{ destruct Kp as[->| ->];[exact(YfZc _ _ _ _ err(proj1 Mu)SiteB IfThrow)|exact(YfZp _ _ _ _ err(proj1 Mu)SiteB IfThrow)]. }
destruct H as(en&mid&Inner&MGen&Throw&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(YiFB base off en mid e ev rec _(path_mapped _ _ _ _ M Inner)Fe Loc Gap Ien Throw eq_refl ltac:(intro Bad;discriminate Bad))as Keep.
split.
*unfold Yj in Keep;now rewrite(f_equal(@memory 64 _)SF:memory last=memory mid),Keep,(f_equal fst MGen:memory en=memory u).
*intros err0 _;apply(Yep mid t ev rec(f_equal(@Yy HostMemory.HostMemory)(eq_trans Exit SF))).
destruct Ien as((Sen&_) &_&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(stkbase&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(proj1(Yfz5 en mid ev rec err(path_mapped _ _ _ _ M Inner)Fe Gap Aen Ca Sen Throw)).
Qed.
Definition YiFD(e t:S)ev rec op r Op M Fe Gap:=YiFC ev 112 e t ev rec op r Op M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcPD.
Module QcPE.
Import QaN Qx7 Q7E QcOL Qxo QbfQ Qbn QpP.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qee Qb5 QY QT QU Qe5 Qb0 QaJ Qap QcNR Qf1 QbK Qaj QaU QbEV Qrs QQ QbS Qfb Qbk Qab QcO6 Qai QaE QJ Qac Qah QcPD QcP2 QVx Qil Qaa QaI QN QG Qat Qgx QiK Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YiFE base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->paid_ready h(YaA op)) ->YQ7 ev base off ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall pre rr,evaluate(YeC op,h)=(rr,pre) ->YaX rr ->rjbL h ev rec pre/\Yj pre base off=Yj a base off) ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall en mid,reached(Yi(YaA op))h(Yi guestFn_generic_call)en ->rjbL h ev rec en ->YAb en ->evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeC op,h)=(None,pre) ->caller_path Yb0 tgt v(Yi(YaA op))h ->Yy pre=Yy v ->Yy en=Yy v ->YEx v en ->Yj mid base off=Yj en base off) ->Yj u base off=Yj a base off.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready Loc PreKeep Success.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Op:op=241 \/op=242 \/op=244 \/op=250)by tauto.
assert(HandlerCase:forall h t' r,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->evaluate(Yi(YaA op),h)=(r,t') ->Yaf r ->Yj t' base off=Yj a base off/\
(forall err,r=Some(Exception evm_tag err) ->Yaz t' ev rec)).
{ intros h t' r AtH En Run Fl.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yj h base off=Yj a base off)by(unfold Yj;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite<-Slot.
refine(YiFC base off h t' ev rec op r Test Mh Fe Gap Loc _(Ready h AtH En)Run Fl _).
- intros pre rr Pre Flow;rewrite Slot.
exact(PreKeep h AtH En pre rr Pre Flow).
- exact(Success h AtH En). }
pose proof(YiN YA a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ a(n2w op))=Yh)by exact(proj1 M).
destruct(YiCj a ev rec base off Fe Gap Sx Loc)as(_&Hand&_).
destruct(YaL YI YA a)as(kk&W).
destruct(Yha a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfZi _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
pose proof(proj1(HandlerCase h t' _ AtH En HRun Logic.I))as Slot.
change(Yj z base off=Yj a base off).
unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Slot.
- destruct(YfZj _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
destruct(HandlerCase h t' _ AtH En HRun eq_refl)as(Keep&St).
assert(Slot:Yj z base off=Yj a base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Keep. }
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yep t' z ev rec MGz(St exn eq_refl))as Sz.
pose proof(YQ _(YaZ a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
Lemma YiFF input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->paid_ready h(YaA op)) ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
refine(YiFE ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready(or_introl(conj eq_refl eq_refl))_ _).
- intros h AtH En pre rr Pre Flow.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
exact(YiEV input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Root AtH Call Low Test Mh En Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Pre Flow).
- intros h AtH En en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(Yn _ _ _ _ _ _ AtH Inner)as At.
destruct(YiAT input ctxt s0 k lower en mid ev rec D(Yn _ _ _ _ _ _ Root At)(path_mapped _ _ _ _ M At)(proj2(proj2 Live))Fe Gap(proj1(proj1 Live))(or_intror Rows)U P(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Call ReturnG))ReturnG)as(child&cr&cm&_&_&_&_&_&_&_&_&Parent&_).
exact Parent.
Qed.
End QcPE.
Module QjE.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK QcNv QcNx QcNz QcLY QcO0 Qsi.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import Qey BBCall QbRS Qfr BBCopy QtP QkF Qb2 Qdb Qvp Qjd QbRM QuH QaJ QcW FrameIterationWork Qba QbZ Qak Qet QcJv Qbx Qch Qa1 QaK Qje Qjv Qai QaE Qjj Qej Qer QdF Qv5 Qia Qct Qwm QwX QAa QG Qat QvN QmX Qu9 Qt3 Qh9 QcNq QlA QCj QtY Qau.
Import Qab QQ Qaj QN QJ QcNr QcL4 QbNt Qac Qb0 Qap Qi4 QjB QcNs QcK1 QeZ QbK Quj Qta QbV QbO QjX Qav Qqm Qzh QcNS QbS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbRS BBCall Qbp Qx7 Qvn Q0I QVk.
Import Qve QcME Qsi QcMG QPD QcMH QcMI QcMN Q7o Qxo Qf1 QaF QgB QVS QZd QbW5 Qee QY Qgl Q7W QcMO QkL.
Import Qku.
 
Import Qj2 QtY QcO3 QcO4 QcO6 QcO7 QbfQ Qaa QcO8 QbfI QdC QaN Qkg QvE.
Definition YA4(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yao a bs pl rows n bo arr tx log builder msg fence first/\
Ybg a ev msg/\YcB bs tx msg fence first x ev/\
(Yad a ev ->Y8(dec_clock x) ->forall h pre,reached YA a(Yi(YaA(w2n op)))h ->Yl h=Yl(YaZ a(n2w(w2n op))) ->evaluate(before_mark Yb0(Yi(YaA(w2n op))),h)=(None,pre) ->lower<=clock pre ->YYO x pre ev bs tx msg fence first/\
Ybv pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log)).
Lemma YiFG start lower:YA4 start lower ->Yi8C start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap.
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
Lemma YiFH start lower:mapped start ->YA4 start lower ->YiCL start lower.
Proof.
intros M All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb h AtH En pre v tgt Prefix Path Data.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
assert(Op:w2n op=241 \/w2n op=242)by(cbn[List.In]in I;intuition congruence).
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
assert(Low:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
rewrite Ey in Cut;change(lower<=clock u)in Cut.
destruct(YBb _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Low)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mh.
refine(YYv h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mh Fr _ Path Tables Journal _).
- destruct Op as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YKy 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycm a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QjE.
Module QcPF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhe Qxo QbNh Q7E QNr Qee QsL Qx7 QY QT Qap QaF Qf1 Qm5 QaN QQ Qbk QJ Qah QcNQ Qm3 QN QdC Qks Qbf.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiFI {F}(h pre:state 64 F)ev root:=exists bs pl rows n bo arr tx log builder fence first,sourceBase<=w2n bs/\Ybv pre bs pl rows n bo arr tx log builder root fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
exists pm addr,Yj h ev 112=panSem.Word pm/\Yg0K ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\Yj pre pm 32=panSem.Word addr/\
(YcL bs addr \/Ycb pre bs tx root fence first addr).
Lemma YiFJ(h pre u en:S)ev op root tgt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->evaluate(YeC op,h)=(None,pre) ->caller_path Yb0 tgt u(Yi(YaA op))h ->reached(Yi(YaA op))h Ybo en ->Yy pre=Yy u ->Yy en=Yy u ->YEx u en ->YiFI h pre ev root ->YiAR en root.
Proof.
intros Op M Fr Ev Prefix Path Reach Data Same0 Args(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Low&Tables&Log&Key).
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
destruct(YYi h pre u en ev _ tgt bs tx root fence first Kind M Fr Ev Path Data Args Key)as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D&_&B&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;split;[exact Low|].
assert(Pass:forall addr,Ycv bs tx root fence first pre addr ->Ycv bs tx root fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx root fence first addr _ K).
intros owns R.
refine(Yi0 pre en bs tx root fence first owns R _ _ _ _).
- rewrite D;exact(YbD _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
split.
- refine(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+rewrite D;exact(YbD _ _ _ _ Reach).
+rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
split;[exact Log|];exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))).
Qed.
End QcPF.
Module QcPG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 QbRW Qi8 BBCopy QbfI Qee Qdb Qkg QY Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak QaF QbK Qaj QaM QO7 QcM Qbx Qa1 QQ QbS QaK Qje Qab QZd Qku Qai QaE QJ Qgl QeX QcPE QvE Qaa QN QjE QAa QG Qat QpF Qh9 QnR QtY Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import HostMemory.
Import QT QU Qac Qxo QbfQ Qbn QpP Qf1 QcO6 Qee QcOL QcP2 Qbk QTG QaJ Qhe QdC Qm5 QbU QjI Qao Qb5 QiK QaI Qrs.
Definition YiFK {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->YiER h op ev rec root 32 site f args.
Definition YiFL {F}(a:state 64 F) (op:N)root:=
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall pre rr,evaluate(YeC op,h)=(rr,pre) ->YaX rr ->Yj pre root 32=Yj a root 32).
Import QcNR QcNQ QcPF.
Definition YiFM {F}(a:state 64 F) (op:N)ev lower root:=forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall pre,evaluate(YeC op,h)=(None,pre) ->lower<=clock pre ->YiFI h pre ev root.
Definition YiFN {F}(a:state 64 F) (op:N)ev lower root:=YiFL a op root/\YiFM a op ev lower root.
Lemma YiFO input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Yhz4 a msg ->YiFK a op ev rec msg ->YiFL a op msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Root Writers h AtH En pre rr Exec Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mh.
exact(proj2(YiEU msg 32 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site AtH Body Low Op Mh En Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec Flow(or_intror(Yhz6 a msg Root))
(fun site f args W Ne H=>or_intror(Writers h AtH En site f args W Ne H)))).
Qed.
Lemma YiFP input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YqA start lower ->YA4 start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->forall ev rec,Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y8 a ->forall base off,((base=ev/\off=112) \/
(off=32/\Yhz4 a base/\YiFN a(w2n op)ev lower base)) ->Yj u base off=Yj a base off.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena base off Mode.
pose proof(YiBM _ _(YiBO _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi8B a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yic(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycm a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YKV(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcB bs tx msg fence first a ev)by exact(YfP bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached YA a(Yi(YaA(w2n op)))h ->Yl h=Yl(YaZ a(n2w(w2n op))) ->paid_ready h(YaA(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YBb _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mhandler.
refine(YYv h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YKy 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycm a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
destruct Mode as[(-> & ->)|(-> &Root&Pre&Success)].
- exact(YiFF input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready).
- refine(YiFE base 32 input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready(or_intror(Yhz6 a base Root))_ _).
intros h AtH En pre rr Exec Flow.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as MhSite.
exact(conj(proj1(YiEV input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site AtH Body Low Lop MhSite En Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Exec Flow))
(Pre h AtH En pre rr Exec Flow)).
intros h AtH En en mid Inner Ien Rows Call pre v tgt Prefix CutPath Data MGen Args.
pose proof(Yn _ _ _ _ _ _ AtH Inner)as Path.
pose proof(Yn _ _ _ _ _ _ Site Path)as Visit.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ CutPath))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YBb _ _ _ _ _ CutPath)as(w&RunW&L).
unfold YeC in Prefix;rewrite Prefix in RunW;injection RunW as<-.
lia. }
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex))).
exact(proj1(generic_publication_records input ctxt s0 k lower en mid ev rec
D Visit(path_mapped _ _ _ _ M Visit) (proj2(proj2 Ien))Fr Gap(proj1(proj1 Ien))
(or_intror Rows)U P(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Path Body Call))Call)base Rows(YiFJ h pre v en ev(w2n op)base tgt Lop(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))Fr Ev Prefix CutPath Inner Data MGen Args(Success h AtH En pre Prefix Time))).
Qed.
End QcPG.
Module QcPH.
Import QO5 QdC QgB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo Qee Qb5 QT Qb0 Qan QaJ Qap Qf1 QbK Qaj Qrs QQ Qab QZd QcP3 Qai QJ Qac QcPG Qaa QaI QN QG QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFQ input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall pre,evaluate(YeC op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybv pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->YiFM a op ev lower msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
destruct(YiEX input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
exact(conj(N.le_trans _ _ _ Base(proj1 Lay))(conj Tables(conj Journal Key))).
Qed.
End QcPH.
Module QcPI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo QPD Qx7 Qb5 QY QT Qpg QU QPi Qb0 QaJ Qap QAU Qf1 QaU Qrs Qsi QQ Qab QcMF QVk Qai Qao QJ Qac Qah QcOj Qaa QN QG Qam QPe QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFR input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeC op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yaf res ->Yj fin msg 32=Yj v msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(Ysb a u e v fin Yb0 _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi6y site=true).
{ unfold Yi6y;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi79 _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(Y3f input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yi guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(YiDv input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved(Yn _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcPI.
