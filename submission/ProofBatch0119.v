From Candidate Require Import ProofBatch0004 ProofBatch0000 ProofBatch0078 ProofBatch0118 ProofBatch0022 ProofBatch0053 ProofBatch0083 ProofBatch0077 ProofBatch0040 ProofBatch0036 ProofBatch0054 ProofBatch0047 ProofBatch0085 ProofBatch0087 ProofBatch0034 ProofBatch0028 ProofBatch0018 ProofBatch0023 ProofBatch0021 ProofBatch0055 ProofBatch0056 ProofBatch0057 ProofBatch0012 ProofBatch0007 ProofBatch0002 ProofBatch0013 ProofBatch0070 ProofBatch0076 ProofBatch0074 ProofBatch0075 ProofBatch0011 ProofBatch0006 ProofBatch0024 ProofBatch0003 ProofBatch0039 ProofBatch0001 ProofBatch0035 ProofBatch0025 ProofBatch0065 ProofBatch0066 ProofBatch0063 ProofBatch0104 ProofBatch0081 ProofBatch0082 ProofBatch0091 ProofBatch0088 ProofBatch0046 ProofBatch0010 ProofBatch0029 ProofBatch0014 ProofBatch0059 ProofBatch0045 ProofBatch0044 ProofBatch0026 ProofBatch0049 ProofBatch0038 ProofBatch0032 ProofBatch0005 ProofBatch0111 ProofBatch0068 ProofBatch0060 ProofBatch0020 ProofBatch0052 ProofBatch0061 ProofBatch0106 ProofBatch0069 ProofBatch0067 ProofBatch0051 ProofBatch0050 ProofBatch0073 ProofBatch0041 ProofBatch0037 ProofBatch0042 ProofBatch0043 ProofBatch0117 ProofBatch0072 ProofBatch0095 ProofBatch0064 ProofBatch0058 ProofBatch0090 ProofBatch0084 ProofBatch0089 ProofBatch0080 ProofBatch0062 ProofBatch0008 ProofBatch0009 ProofBatch0017 ProofBatch0019 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0092 ProofBatch0071 ProofBatch0079 ProofBatch0086 ProofBatch0116 ProofBatch0101 ProofBatch0102 ProofBatch0093 ProofBatch0113 ProofBatch0098 ProofBatch0099 ProofBatch0096 ProofBatch0094 ProofBatch0097 ProofBatch0105 ProofBatch0016 ProofBatch0015.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem crepProps loopSem loopProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation SourceDeclarations BaselineCompiler.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require List Relations ZArith Ascii Lia Setoid NArith Bool FMapPositive.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend Require backend_common stackLang wordLang word_to_stack stack_remove stack_names stack_to_lab backend bvl_to_bvi labLang stack_alloc stack_rawcall data_to_word.
From Galette.cakeml.compiler.backend.semantics Require wordConvs wordSem stackSem stackProps labSem targetSem labProps backendProps.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock code consts.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_semantics.
From InitE.Compilation Require WordPipeline FrontendCrep FrontendLoops FrontendWords CompilerConfig Stack RawCalls StackAllocation StackRemoval StackNames.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_to_labProof stack_rawcallProof word_gcFunctions lab_filterProof.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem.

Module QcGl.
Import QaE Qat Qb5u QcGL QcGP Qba QhQ Q7F QqP QcGQ Qk1 QaF3 Qda QdC QaC Qaz QkK QbFB QcGe QcGg QMV.
Import QaV Qau Qg7 ProtectedGlobal Qah Qa3.
Import QTo Qmb Qts QbZ QadK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qfc QdQ Qe3 Qa7 QaL Qav3 Qh4 QiI QaR QiC Qyk QaA QbG Qar QgE Qad Qu1 Q77 QY Qab QZ Qbp QfP Qae Qai Qcf Qaj QT QN QU QaQ Qas Qbt QaI Qbj Qks QcJ.
Open Scope N_scope.


Import panLang.
Import QbJh QI7 QcG7 QiD QaN QcI Qdn QaU QaF Qb7 Qjd QdA Qdc QcR Qag Qaq Qdk QBD Qjs Qdu QcGj Qd0 Qao Qgo QcB Qan QaR Qar Qbn.
Local Opaque evaluate Yi guestAst.
Import QYg Q9B Qbs QcGk QjU Qjt QL9 QbnM QN6 Qcg Qd4 QZ4 QbAb Qb5q.
Section Child.
Context {F:Type}(entry start:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhr4:=forall s ls rt fr mid,
caller_path(Yn0(strlit "process_message"))Ye1 s creation_body entry ->
reached creation_body entry Ye1 s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ych ls rt ->
let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->
evaluate(Ych,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->
forall after last hp,table_heap_frame call after hp hp ->
wrapper_packet_origin start lower Yax after msg packet ->reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord fr)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->
Ya after(strlit "child")fr ->Ya after(strlit "msg")msg ->
opened_child_layout after fr ->YlX after fr ->Yj after fr 112=panSem.Word msg ->
Ydc after fr msg ->reg after ->commit_rows after tx fence ->
Yj after msg 24=Word(n2w 0) ->(exists key,Yj after msg 32=Word key/\Yb5 20 owns key) ->(forall a,watch a ->memory after a=memory entry a) ->
(forall p u r z,Y3y after p u fr r ->reached Yax after p u ->
evaluate(p,u)=(r,z) ->lower<=clock z ->p<>YaY ->Yj u msg 104=Word(n2w 0) ->
p=driver ->~YzJ u ->~YAj u ->Yf92 u fr ->Yj u fr 16=Word(n2w 0) ->Ym5 owns u ->Yhqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch u lower).
End Child.

Import QcGI QcGU.
Theorem Yhr5 input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
watch(msg+n2w 24)%w ->watch(msg+n2w 32)%w ->Yj entry msg 24=Word(n2w 0) ->
(exists key,Yj entry msg 32=Word key/\Yb5 20 owns key) ->
watch(msg+n2w 16)%w ->(exists sender,Yj entry msg 16=Word sender/\Yb5 20 owns sender) ->
watch(msg+n2w 48)%w ->Yhp6 entry msg fence ->(forall a,YQg msg fence a ->watch a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->
YbM bs tx log bo arr floor ->
Ybt entry log ->
(forall s,caller_path(Yn0(strlit "process_message"))Ye1 s creation_body entry ->
lower<=clock s ->commit_rows s tx fence) ->
Yhq0 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
Yhr4 entry start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
Yhpg entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof.
intros D start U P Origin Root Owned Room Span Before Cover Digit Nib Sponge Bl Arr Floor Low Includes W24 W32 Zero(key&K&Query)W16(sender&SCell&SQ)W48 Env0 WatchEnv Away Geo Journal Rows Replay Sites s ls rt fr mid Path At Enter call Name Ev Time R Cells.
pose proof(YbK creation_body entry Ye1 s _ _ Ych ls rt At ltac:(split;reflexivity)Enter)as Inside.
assert(OriginCall:wrapper_packet_origin start lower Ych call msg packet).
{ destruct Origin as(site&ls0&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls0,ret;
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Inside))))))). }
set(wide:=Yah owns packet stop).
assert(Down:forall b len,wide b len ->owns b len)by(intros b len[B|[-> ->]];assumption).
assert(Lift:forall x:state 64 HostMemory.HostMemory,Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) <->
Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros x;split;intros(G&Cat);split;try exact Cat.
- exact(Yd0 x bs tx msg fence first owns wide Down G).
- exact(Yd0 x bs tx msg fence first wide owns(fun b len O=>or_introl O)G). }
assert(Below:forall h,Yo call h ->forall a,watch a ->w2n a+8<=w2n h).
{ intros h H a W;pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;pose proof(Fits _ _ Owned);pose proof(Before a W);lia. }
enough(Broad:Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\forall a,watch a ->memory mid a=memory call a)by(exact(conj(proj2(Lift mid)(proj1 Broad))(proj2 Broad))).
refine(Yfoz input ctxt s0 k lower bo arr pl rows n bs ws D U P call mid fr msg tx log buf dir floor fence first packet stop owns watch OriginCall
(Yn _ _ _ _ _ _ Root Inside)Ev Time Name Room Span Below(proj1(Lift call)R)_).
intros after last h OpenPath Frame Names Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle _ _ Init.
assert(Wa:forall a,watch a ->memory after a=memory entry a).
{ intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Cells a A)|exact(Below h(table_heap_before _ _ _ _ Frame)a A)]. }
assert(AtCall:commit_rows call tx fence).
{ change(commit_rows s tx fence);apply(Rows s Path).
pose proof(evaluate_clock _ _ _ _ Ev);change(clock mid<=clock s-1)in H;lia. }
assert(AfterRows:commit_rows after tx fence).
{ refine(YOb call after bs tx msg fence first owns h h(proj1 R)_ Frame AtCall).
apply Includes;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
pose proof(Sites s ls rt fr mid Path At Enter Name Ev Time R Cells after last h Frame Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle(proj2(Lift after)Init)AfterRows ltac:(unfold Yj;rewrite(Wa _ W24);exact Zero)ltac:(exists key;split;[unfold Yj;rewrite(Wa _ W32);exact K|exact Query])Wa)as Writers.
pose proof Cur as(rootRec&RootCur&RootLow&_).
pose proof Layout as(RootRecord&_&sameRec&RootKey&RootGap).
rewrite RootCur in RootKey;injection RootKey as<-.
set(cursor:=(rootRec+n2w 103)%w).
assert(Address:w2n cursor=w2n rootRec+103)by(unfold cursor;rewrite Yq by(pose proof(w2n_lt fr);lia);reflexivity).
set(Seed:=fun st:state 64 HostMemory.HostMemory=>commit_rows st tx fence/\FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rootRec) /\YgM st fr cursor/\Ygq st fr/\Yj st fr 16=Word(n2w 0)).
assert(InitialStack:Ygq after fr/\Yj after fr 16=Word(n2w 0)).
{ destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Ydh7 input ctxt s0 k lower after D U1 P1
(Yn _ _ _ _ _ _ Ra(Yqm after))ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(other&rec0&_&_&_&Named0&_&_&Stack0).
unfold YF in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as<-;split;[exact Stack0|].
exact(YhqJ input ctxt s0 k after fr D(Yn _ _ _ _ _ _ Ra(Yqm after)) (proj1(proj2 Layout))). }
assert(InitialSeed:Seed after)by(exact(conj AfterRows(conj RootCur(conj(Yhr3 input ctxt s0 k after fr rootRec D Ra Layout RootCur)InitialStack)))).
refine(Yfp7 True Seed input ctxt s0 k lower bo arr pl rows n bs ws D U P after last fr msg tx log buf dir floor fence first packet stop owns watch Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle Room Span Init InitialSeed _ _ _ _ _ _ _).
- intros x y E Rx;change(Seed(Yl y));now rewrite E.
- intros x y hp Reg Frame0(Gl&Cells0) (Qx&NameX&LogsX&StackX&HeightX);split.
+refine(YOb x y bs tx msg fence first owns hp hp(proj1(proj2(Lift x)Reg))_ Frame0 Qx).
apply Includes;left;left;left;unfold Ybq;right;right;right;right;right;auto.
+split;[now rewrite Gl|split;[|split;[exact(YfBM x y fr rootRec RootRecord RootGap StackX Gl(Cells0 rootRec NameX))|]]].
2:{ rewrite<-HeightX;apply(Cells0 rootRec NameX).
pose proof(proj2(Yevd fr rootRec _ RootRecord RootGap(ex_intro _ 16(conj(or_intror(or_introl eq_refl))eq_refl))))as Above.
intro Same;rewrite Same,Yq in Above by(pose proof(w2n_lt fr);lia);lia. }
apply(Ytv x y fr cursor RootRecord LogsX).
intros a Later;apply(Cells0 rootRec NameX);intro Equal;subst a;rewrite Yq in Later by(pose proof(w2n_lt fr);lia);lia.
- intros st(_&_&_&S)_;exact S.
- intros st ptr(_&NamedRec&Fresh&_)_ H;rewrite NamedRec in H;injection H as<-.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(YfDq st fr cursor ltac:(lia)Fresh).
- intros a A;destruct(Cover a A)as(b&len&O&Fit);exists b,len;exact(conj(or_introl O)Fit).
- intros p u r z Kind To Ex Tmath AtWords StartLink StartRows Placed G.
destruct(classic(p=YaY))as[->|Remaining].
+destruct(Yhp3 entry after msg fence(proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(_&_&Env&Empty).
destruct Kind as[(_&Eq&raised&v& ->)|([Bad|(Bad&_)] &_)];try discriminate Bad.
pose proof(f_equal fst Eq:memory u=memory after)as Mem;pose proof(f_equal snd Eq:globals u=globals after)as Gl.
assert(Ru:reached QG.entry_call start YaY u)by(exact(Yn _ _ _ _ _ _ Ra To)).
assert(Ou:wrapper_packet_origin start lower YaY u msg packet).
{ destruct Oa as(site&ls0&ret0&V&E&Ex0&C&N&Hp&Earlier);exists site,ls0,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)Ru)as Mu.
destruct Layout as(Record&Active&rec&NameRec&GapRec).
destruct(YES start u(evaluate_decls_functions _ guestAst s0 D)Ru)as(_&current&NameCur&fp&sp&Fp&Sp&Bound).
rewrite Gl,NameRec in NameCur;injection NameCur as<-.
rewrite RootCur in NameRec;injection NameRec as<-.
destruct(StartRows(or_introl eq_refl))as(RowsU&NameU&FreshU&StackU&HeightU).
assert(NameZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rootRec)).
{ rewrite(YbG _ _(@YmP _ _)_(proj2 depth_frame_keys)u z _(proj1 Mu)Ex);exact NameU. }
assert(Order:Yd7(w2n cursor)(globals u))by(exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]).
enough(B:Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory z a=memory u a) /\Yj z fr 112=Word msg/\commit_rows z tx fence/\YgM z fr cursor/\forall a,Yevc fr a ->memory z a=memory u a).
{ destruct B as(Rz&W&L&Qz&LogsZ&Fields).
pose proof(YfBN u z fr raised v(proj1 Mu)StackU Ex Fields)as StackZ.
refine(conj(conj(proj1(Lift z)Rz)W)(conj(fun _ _=>L)(conj(fun _=>conj Qz(conj NameZ(conj LogsZ(conj StackZ(eq_trans(Fields _(ex_intro _ 16(conj(or_intror(or_introl eq_refl))eq_refl)))HeightU)))))_)));intros _ Bad;discriminate Bad. }
refine(Yhr2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u z v key raised fr fence cursor D U P Nib Sponge Bl Arr Floor Ou Ru Ex Tmath Room(fun a W=>conj(Low a W)(Before a W))Includes Cover Record ltac:(lia)FreshU Order _ _ _ _ _ _ Query(proj2(Lift u)G)RowsU).
*unfold YF;now rewrite Gl.
*split;[exact(Ycf u fr 112 Mu Record ltac:(lia)eq_refl)|unfold Yj in*;now rewrite Mem].
*unfold Yj in*;now rewrite Mem.
*unfold Yj in*;now rewrite Mem.
*unfold Yj;rewrite Mem,(Wa _ W24);exact Zero.
*unfold Yj;rewrite Mem,(Wa _ W32);exact K.
+assert(Code:Yj u msg 104=Word(n2w 0)).
{ unfold Yj;pose proof(WatchEnv _(or_intror(or_intror eq_refl)))as Seen.
rewrite(AtWords _ Seen),(Wa _ Seen);exact(proj2 Env0). }
pose proof(Writers p u r z Kind To Ex Tmath Remaining Code)as SitesAt.
destruct(bool_decide(p=driver))eqn:IsDriver.
*apply bool_decide_spec in IsDriver;subst p.
destruct Kind as[(Wrong&_)|(_&v& ->)];[contradiction|].
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)
(Yn _ _ _ _ _ _ Ra To))as Mu.
assert(Restore:YhqQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch driver u lower).
{ intros q args x body ls0 rt0 out fin Hit.
exact(Yhq1 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)Root)
Includes Room Cover Replay q args x body ls0 rt0 out fin
(Yn _ _ _ _ _ _ Inside(Yn _ _ _ _ _ _ OpenPath(Yn _ _ _ _ _ _ To Hit)))). }
destruct(Placed I eq_refl)as(StackHead&LogsHead&Height&ActiveHead&HeadLink).
assert(TargetOwned:Ym5 owns u).
{ intros ev0 A;unfold YF in A,ActiveHead;rewrite ActiveHead in A;injection A as<-.
exists msg,key;split;[|split;[exact HeadLink|split;[|exact Query]]].
- pose proof(proj1(proj2(Lift u)G))as(hp0&os&fs&warm&Ptr0&Al0&Max0&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
destruct(Bounds _ _ Owned)as(_&_&Top);change(w2n hp0<=scratchStart)in Max0;lia.
- unfold Yj;rewrite(AtWords _ W32),(Wa _ W32);exact K. }
assert(Effect:Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\forall a,watch a ->memory z a=memory u a).
{ destruct(classic(YzJ u))as[Stopped|ActiveRoot].
- exact(YexN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch u z v Mu Owned Room Stopped Ex(proj2(Lift u)G)).
- destruct(classic(YAj u))as[Matched|Different].
+destruct(YaN YI driver u)as(cost&Work).
exact(proj2(Yhq8 u z v cost bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch
Mu Matched Owned Room Before Ex Work(proj2(Lift u)G))).
+exact(Yhqb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch start u z v lower
(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start) (Yn _ _ _ _ _ _ Ra To)Mu Owned Room Before Ex Tmath
(fun en fin rv=>YfLa input ctxt s0 k en fin pl rv D Digit)
(Includes _ _(or_introl(Yka bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)))
Bl Floor Arr Low
(fun en fin val target ev0 rec0 origin Hit=>YhqI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch Yax after
D U P Nib Sponge Bl Arr Floor Oa Ra Room(fun x X=>conj(Low x X)(Before x X))Includes Cover
en fin val target ev0 rec0 origin(Yn _ _ _ _ _ _ To Hit))
TargetOwned ltac:(intros ev0 A;unfold YF in A,ActiveHead;rewrite ActiveHead in A;injection A as<-;unfold Ybi;rewrite Height;reflexivity)
StackHead Restore(SitesAt eq_refl ActiveRoot Different LogsHead Height TargetOwned) (proj2(Lift u)G)). }
destruct Effect as(Gr&W).
split;[exact(conj(proj1(Lift z)Gr)W)|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ SiteEq;discriminate SiteEq]]].
*destruct Kind as[(Wrong&_)|([Wrong|(-> &NQ&Active&Fr&Empty&rec&Cur0&Low0&Gap)] &v& ->)].
-- contradiction.
-- subst p;rewrite(proj2(bool_decide_spec _)eq_refl)in IsDriver;discriminate.
-- pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)
(Yn _ _ _ _ _ _ Ra To))as Mu.
assert(Ou:wrapper_packet_origin start lower(Yh guestFn_frame_start)u msg packet).
{ destruct Oa as(site&ls0&rt0&V&E&Ex0&C&N&Hp&Earlier);exists site,ls0,rt0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
assert(J:forall x,reached(Yh guestFn_frame_start)u(Yh guestFn_move_ether)x ->Ybt x log).
{ intros x Visit;refine(Ymb creation_body entry _ x log(proj1(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)Root))ltac:(split;reflexivity)_ Journal).
exact(Yn _ _ _ _ _ _ Inside(Yn _ _ _ _ _ _ OpenPath(Yn _ _ _ _ _ _ To Visit))). }
assert(Target:Yj u msg 32=Word key)by(unfold Yj;rewrite(AtWords _ W32),(Wa _ W32);exact K).
assert(SenderU:QMD.YNy u bs tx msg fence first).
{ exists sender,owns;split;[unfold Yj;rewrite(AtWords _ W16),(Wa _ W16);exact SCell|exact(conj SQ(proj1(proj2(Lift u)G)))]. }
destruct(StartRows(or_intror eq_refl))as(ReadyU&CurU&LogsU&_).
assert(StartLogs:exists ptr,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w/\w2n ptr+104<=w2n fr/\YgM u fr(ptr+n2w 103)%w).
{ exists rootRec;split;[exact CurU|split;[change(scratchStart<=w2n cursor);lia|exact(conj RootGap LogsU)]]. }
pose proof(Yhqs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u fr D U P Nib Sponge Bl Arr Floor Ou(Yn _ _ _ _ _ _ Ra To)Room(fun a W=>conj(Low a W)(Before a W))Includes Cover(ex_intro _ key(conj Target Query))Active Fr(StartLink I eq_refl)Away Geo J StartLogs ReadyU SenderU)as Actions.
set(seen:=fun a=>watch a \/YfbZ fr a).
assert(ActionsFields:Yfbc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen u lower).
{ intros en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx)as((Rt&Keep) &Logs).
split;[|exact Logs];split;[exact Rt|intros a[Aw|Field];apply Keep;[exact(or_introl Aw)|right;exact(proj2(Yfba fr rec a Fr Gap Field))]]. }
assert(SeedStart:YZ3 u fr(w2n rec+104)).
{ rewrite Cur0 in CurU;injection CurU as Erec;subst rec.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(YfDq u fr cursor ltac:(lia)LogsU). }
destruct(Yfbd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen True u z fr rec v lower
Mu Owned Room ltac:(intros a[Old|Field];[exact(or_introl(Before a Old))|exact(or_intror Field)])Active Fr Empty Cur0 Low0 Gap
(or_intror(conj(or_introl(WatchEnv _(or_intror(or_intror eq_refl))))(conj Code(conj(StartLink I eq_refl)ActionsFields))))Ex Tmath(proj2(Lift u)G) (fun _=>SeedStart))as(Gr&W&Vec).
split;[exact(conj(proj1(Lift z)Gr)(fun a A=>W a(or_introl A)))|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ _;split;[intros a Field;exact(W a(or_intror Field))|intros ptr Found;rewrite Cur0 in Found;injection Found as<-;exact(Vec I)]]]].

- intros depth finish v handler done Dp E Rv Reach Same L Snap(bank&Bank&SavedCell)Kept Ex G.
assert(Md:mapped depth)by(exact(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)(Yn _ _ _ _ _ _ Ra Dp))).
destruct(Yhp3 entry after msg fence(proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(MsgCap&_&Env&Empty).
pose proof(f_equal fst E:memory depth=memory after)as Mem.
pose proof(f_equal snd E:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Fields:YdS fr)by(apply YkJ;rewrite<-(proj2 Md);apply(Ycf depth fr _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(Match:Yz0 handler).
{ apply Snap;rewrite<-Gl;refine(Yd9U depth finish fr msg fence _ Md _ Rec Fields _ MsgCap _ _ Rv _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
assert(Active:YF handler fr).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbG _ _(@YmP _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Rv),Gl.
exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite L).
pose proof(proj2(Lift handler)G)as LocalReg.
assert(Cell:Yj handler msg 48=Word bank).
{ unfold Yj in*;rewrite(Kept _ W48);exact SavedCell. }
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Yhqw start handler done lower fr msg bank(ValWord fr)
bs pl rows n bo arr tx log buf ws dir floor fence first owns packet(w2n stop-w2n packet)
(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D))
(Yae _ _ _ D)U1 P1(Yn _ _ _ _ _ _ Ra Reach)
ltac:(pose proof(YaO _ _ _ _ Reach)as Tdone;rewrite Run,Ex in Tdone;cbn[snd]in Tdone;pose proof(evaluate_clock _ _ _ _ Ex);lia)
Rec Active Hmsg Match Bank Cell Ex Owned Room LocalReg)as(Final&Words).
split;[exact(proj1(Lift done)Final)|intros a W;exact(Words a(Before a W))].
Qed.
End QcGl.

Module QcGm.
Import Base.
Import words.
Import panSem.
Import QY QdA QaR.

Import QMD Q1X QiD.
Lemma Yhr6 {F}(s:state 64 F)bs tx msg fence first(owns extra:word 64->N->Prop)key:
let current:=fun b len=>owns b len \/extra b len in
Y7 s bs tx msg fence first current ->Yb5 20 current key ->
YNy s bs tx msg fence first ->
exists(both:word 64->N->Prop)sender,let wide:=fun b len=>owns b len \/both b len in
Y7 s bs tx msg fence first wide/\Yb5 20 wide key/\
Yj s msg 16=Word sender/\Yb5 20 wide sender.
Proof.
intros current Tables(Fit&Cover) (sender&region&Cell& (SFit&SCover) &SGroup).
exists(fun b len=>extra b len \/region b len),sender;cbv zeta.
split.
- refine(Yd0 s bs tx msg fence first _ _ _
(Yqu s bs tx msg fence first current region Tables SGroup)).
unfold current;tauto.
- split;[split;[exact Fit|]|split;[exact Cell|split;[exact SFit|]]].
+intros a W;destruct(Cover a W)as(b&len&R&C);exists b,len;unfold current in R;tauto.
+intros a W;destruct(SCover a W)as(b&len&R&C);exists b,len;tauto.
Qed.
End QcGm.

Module QCy.
Import QQg QhQ Q7F QqP QTo Qmb QaR QdA QcGA QcGI QcGC Qac QdC QJ5 QaC QcG6 QcG9 QcG5 QcGJ QYg Qb3k QTd QbQN Qag.
Import panLang.
Import QcGK QcGl QNS QZ QY.
Import string.
Import mlstring.
Import QU QsI QcG8.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Section Updates.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs ws:word 64).
Definition Yhr7 msg tx log buf dir floor fence first base(watch:word 64->Prop):=
forall en mid val packet stop,
let child:=Yh guestFn_process_create_message in
let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->
evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->(forall a,watch a ->w2n a+8<=w2n packet) ->
Ya en(strlit "msg")msg ->Yj en msg 24=Word(n2w 0) ->Yhp6 en msg fence ->YhpD en bs tx msg fence first owns ->registered en ->
forall key(extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in
Yj en msg 32=Word key ->Y7 en bs tx msg fence first protected ->
Yb5 20 protected key ->
let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQg msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
Yhq2 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(Yhr4 en start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen).




End Updates.
Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import QCR Qb3M Qaj QiD QMD QTT QcGm.
Definition YBX {F}(s:state 64 F)bs tx log msg fence first owns:=
YhpD s bs tx msg fence first owns/\Ybt s log/\Yhp6 s msg fence/\Yj s msg 24=Word(n2w 0) /\Yy2 s msg/\YNy s bs tx msg fence first.
Lemma Yhr8 {F}(s t:state 64 F)bs tx log msg fence first owns:
Yl t=Yl s ->YBX s bs tx log msg fence first owns ->YBX t bs tx log msg fence first owns.
Proof.
intros E(Rows&J&Env&Z&Loc&Sender);split;[exact(YhpE s t bs tx msg fence first owns E Rows)|].
split;[change(Ybt(Yl t)log);now rewrite E|].
split;[apply(Yhp7 s t msg fence Env);intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|].
split;[unfold Yj in*;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|split;[|exact(Yhp2 s t bs tx msg fence first E Sender)]].
apply(YIn s t msg);[unfold Yj;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|exact Loc].
Qed.
Import QDn Qaz.
Theorem Yhr9 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len/\YB b len a) ->
YbM bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->
w2n(YE bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
Yhr7 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
Yerq start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch
(fun en packet stop=>Y2D en bs tx msg fence first(Yah base packet stop) /\Yu6 en tx fence/\Ybt en log/\Yhp6 en msg fence/\Yj en msg 24=Word(n2w 0) /\Yy2 en msg/\YNy en bs tx msg fence first)
(fun st packet stop=>YBX st bs tx log msg fence first(Yah base packet stop)).
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid child val packet stop owns registered[[-> ((KeyRegion&Target) &InitialStorage&InitialNames&Env&Zero&Loc&SenderSeed)]|(-> &Named&Seed&Names&Env&Zero&Loc&SenderSeed)]Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct KeyRegion as(key&previous&Addr&Gr0&Q0).
destruct(Yhr6 en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)
as(extra&sender&Gr&Operand&SenderCell&SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQg msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQg msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yhp5 en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:Yu6 mid tx fence/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _(ex_intro _ key(conj Addr Operand))_(conj Gr(proj2 Init))InitialStorage).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
split.
{ apply(YerG en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen(path_mapped _ _ _ _ M Root)).
- intros b len[B|B];left;[left;now apply Included|now right].
- intros a[W|Fields].
+destruct(Covered a W)as(b&len&R&C);exists b,len;split;[left;now left|exact C].
+exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold YB;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YjQ x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YDq x z a v C);[|exact Ev].
apply(YDG input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Broad as(AfterStorage& (Final&Cat) &Keep);split.
{ intros _;split.
2:{ split;[|split;[apply(Yhp7 en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(YIn en mid msg(Keep _(or_intror(or_introl eq_refl)))Loc)|];exists sender,wide;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(Yert(Yh guestFn_account_deployable)en mid _ log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact(Target key Addr). }
split;[split;[|exact Cat]|intros a W;exact(Keep a(or_introl W))].
exact(Yd0 mid bs tx msg fence first wide owns(fun b len R=>or_introl R)Final).
- destruct(proj2 Seed)as(target&previous&TargetCell&Gr0&Q0).
destruct(Yhr6 en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)
as(YJ0&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
set(protected:=fun b len=>owns b len \/YJ0 b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQg msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target YJ0 TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQg msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yhp5 en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YJ)).
{ intros a[W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&H&BoArr&ArrTx&_);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YB b len a).
{ intros a[A|Fields].
- destruct(Covered a A)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YB;lia]. }
assert(BroadKey:Yhp8 en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yd0 en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
split;[intro Wrong;discriminate Wrong|].
enough(Broad:Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) /\forall a,seen a ->memory mid a=memory en a).
{ destruct Broad as((Gr&Cat) &W);split;[split;[|exact Cat]|intros a K;exact(W a(or_introl K))].
exact(Yd0 mid bs tx msg fence first protected owns(fun b len O=>or_introl O)Gr). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Nonce:Yhpd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(Yn _ _ _ _ _ _ NAt Visit)as Path.
destruct(Ymb(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YN2 u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(YfsI u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Path))(Arg key Key)Query _ Room _ AwaySeen
Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(Yn _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaO _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Path)Ev ltac:(lia)Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->Yy s=Yy en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(Yts(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
reg s ->Yhpb t bs tx msg fence first protected/\reg t/\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(Yhq7 en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold&NamedKey&KeptKey&Rt&Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b&len&O&C);exact(Keep b len a O C)]. }
assert(Hashed:Yhpp en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhq4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(path_mapped _ _ _ _ M Root)_ Names Bounds Room BeforeSeen _ AwaySeen _(fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V)KeyEnd _(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))_).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(Yhpn input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Visit)Ev Cut Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _ Arg Query R).
+destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))).
+intros b len B;apply Cover,Protect;exact B.
+intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a[W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&_&_&TxEnd&_);lia].
- destruct Published as((Opened&Replay) &Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(Yhr5 input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect(or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl))Zero(ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))Env(fun a W=>or_intror(or_intror(or_intror(or_introl W))))AwaySeen Bounds Names(fun s Path Cut=>Yhq5 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)protected seen s(fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root)Named(proj1(proj1 Seed))Path Cut(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(Yl y)tx fence);now rewrite E)
ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K&Ry&_);exact(conj K Ry))
Nonce(conj TargetTables(proj2 Init)))Replay Opened). }
assert(Calls:Yhpk en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhpq en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M(Yae _ _ _ D)Root _(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)_ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
refine(Yhpl en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)protected seen mid val(path_mapped _ _ _ _ M Root)Run Time
(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen _ _ Named(proj1(proj1 Seed))Mark(Yhq6 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)Nonce)Calls(conj TargetTables(proj2 Init))).
+exact(QbI.YeE input ctxt s0 k QG.entry_call _ en _ D Root(or_introl eq_refl)).
+intros s t fr Visit Exec;pose proof(YaO _ _ _ _ Visit)as T;change(clock(snd(evaluate(Yh guestFn_process_create_message,en)))<=clock(snd(evaluate(QaL.Ych,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(QA4.YcSQ start s t _ fr lower M(Qau.Yae _ _ _ D)
_ _(or_introl eq_refl) (Yn _ _ _ _ _ _ Root Visit)Exec ltac:(lia)).
*intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia)Arena).
*intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia)S A).

Qed.
End QCy.

Module QcGn.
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
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QdP Qao Qbq Qbu QbX Qab Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qi2 Qbv Qam Qgx Qak Qgs Qah QdN Qdu QcS Qa6 QLm QZ0 QAv Qc2D QFj Qco QfW Q64 QaY Qbx QaD Q22 QzJ.
Example settled_output_route:unique_route[binding_tail](YaeN "used_before_refund")YcS Yeu.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhrA {F}(start s:state 64 F)lower bo:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yeu s ->
lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists out,Ya s(strlit "out")out/\w2n bo+88<=w2n out/\w2n out+96<=dimword 64/\YjA(Yks(w2n out+96))s.
Proof.
intros M B Prior Saved Site Time Name.
destruct(YeF _ _ _ _ _ _ settled_output_route(proj1 M)Site)as(c&At&q&u& [= <-] &Edge&_& <-).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Yl4 _ _ _ _ _ _ _ _ c u settled_output_route C Edge)as(pc&ls&rt&val&z&Entry&Returned& ->).
pose proof Entry as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock c))in*.
assert(W:reached QG.entry_call start Ybf en)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]).
destruct(YAJ en z val C Returned)as(out& -> &Heap&Room).
destruct(YdLP start en z lower out M B Prior Saved W Time Returned)as(b&Hb&Gap&Fit).
change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo))in Name;rewrite Name in Hb;injection Hb as<-.
pose proof(YbiM _ _ _ Returned)as Earlier.
destruct(YdK8 start en(lower+1)M B Prior Saved W ltac:(change(lower<=clock z)in Time;lia))as(b&h&_&Hp&_&Top).
rewrite Heap in Hp;injection Hp as<-.
exists out;split;[apply YaS|split;[exact Gap|split;[exact Fit|exact(YbiO en z out C Heap Top Returned)]]].
Qed.
End QcGn.

Module QcGo.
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
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QQw Qll QUp QRJ Qgx Qbk QaT Qbl QbL Qbx QaM QQD QcGn QLm QaeK Qb1o.
Theorem YhrB {F}(s u:state 64 F) (out:word 64):
mapped s ->YjA(Yks(w2n out+96))s ->
reached Yb0 s YdLD u ->
exists dst,eval u(YdLC(strlit "stable_lp"))=Some(ValWord dst) /\w2n out+96<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed&Root&Bad&Shapes&Ex).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p&x&Read&Seen&Path).
pose proof(Yc5 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YdVF _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:YdVF p=YdVG)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(YdVH _ Eq)as(rest& -> &Off).
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(q&y&E&Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x YdLA=Some ?val|- _=>
destruct(YdLB s x out _ val M Floor Seen V)as(data& -> &Older&Hi)end.
destruct(Ya2 _ _ _ _ Next)as[(E0&_)|(q&z&E0&R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(YaT _ _ Ex YdVE(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YP _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(YdVE,_)=(None,?z) |- _=>
destruct(YcX _ _ _ _ Zero)as(v& [= <-] & ->)end.
destruct(Ya2 _ _ _ _ R0)as[(E1&_)|(q&w&E1&R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached YdLG ?st _ _=>assert(Init:YdLH st data)end.
{ exists 0;split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with YdLH ?st _=>destruct(YdLM st _ data _(path_mapped _ _ _ _ M Seen)Init R1)as(i&D&I&Fit)end.
exists(data+n2w(i*8))%w;split;[exact(YdLI u _ data i D I)|rewrite Yq by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _=>
pose proof(YaT _ _ Ex tail st YdLD u
ltac:(eapply Yfb;[|exact E1];exact(YP _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
End QcGo.

Module QcGp.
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
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QdP Qao Qbq Qbu QbX Qab Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK Qi2 Qbv Qam Qgx Qak Qgs Qah QdN Qdu QcS Qa6 QLm QZ0 QAv QcGo QRJ QQw QQD Qb1o QcGn.
Lemma YhrC {F}(s:state 64 F) (out:word 64)frame p args:
(forall a,cells frame a ->w2n a+8<=w2n out) ->
mapped s ->YjA(Yks(w2n out+96))s ->
YN p(strlit "lst_new")args ->
YcE Yb0 s(fun st=>holds frame(memory st))p(strlit "lst_new")args.
Proof.
intros Low M Floor Here.
intros u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(Re:reached Yb0 s(Yh guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(Yo9 _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Re eq_refl)as(hp&Heap&Old&Limit).
apply(holds_local frame(memory en)(memory v));[|exact Live].
intros a Owned;exact(YdKw en v hp r a(path_mapped _ _ _ _ M Re)Heap Limit
ltac:(pose proof(Low a Owned);lia)E).
Qed.

Theorem YhrD {F}(s:state 64 F) (out:word 64)frame:
mapped s ->YjA(Yks(w2n out+96))s ->
(forall a,cells frame a ->w2n a+8<=w2n out) ->YdLQ s frame ->
(forall p,List.In p(invariant_sites YJ9 Yb0) ->YdKr p=true ->YdLO p=false ->
YdW Yb0 s(fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites YJ9 Yb0) ->YdKs f=true ->YN p f args ->
YcE Yb0 s(fun st=>holds frame(memory st))p f args).
Proof.
intros M Floor Older(Writes&Calls);split.
- intros p In Store Counter;destruct(classical_dec(p=YdKz))as[->|Other].
+intros u r v At Live Run Flow;destruct(YdL6 s u out M Floor At)as(hp&Ptr&Bound&Cap).
apply(holds_local frame(memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
refine(proj2(proj2(YelZ u v _ _ _ a r(path_mapped _ _ _ _ M At)
(Ybd _ _ _(n2w 8)Ptr)_ Run))).
rewrite Yq by(change(w2n hp<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia);lia.
+destruct(classical_dec(p=YdLD))as[->|NotCopy];[|exact(Writes p In Store Other NotCopy Counter)].
intros u r v At Live Run Flow;destruct(YhrB s u out M Floor At)as(dst&Addr&Bound).
apply(holds_local frame(memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
exact(proj2(proj2(YelZ u v _ _ dst a r(path_mapped _ _ _ _ M At)Addr ltac:(lia)Run))).
- intros p f args In Writer Here;destruct(classical_dec(f=strlit "lst_new"))as[->|Other];[exact(YhrC s out frame p args Older M Floor Here)|exact(Calls p f args In Writer Other Here)].
Qed.
End QcGp.

Module QZG.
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
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QagH QQD QbD QagI QR0 QBL Qbk QaT Qdi Qa6C Qbx Qb1I Qak QY QcX QZ.
Local Opaque Yba.
Lemma YhrE {F} high(s:state 64 F)j dst:
Ya s(strlit "index")(n2w j) ->eval s(YPC high)=Some(ValWord dst) ->
exists bo arr,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yj s bo 32=panSem.Word arr/\
dst=(arr+n2w(16*j+(if high then 8 else 0)))%w.
Proof.
intros Id V;destruct high;cbn[YPC List.app eval extra.OPT_MMAP]in V;rewrite Id in V;
destruct(eval s(Yba(strlit "bo")32))as[[[a]|xs|nm xs]|]eqn:A;try discriminate V.
all:destruct(Yaui _ _ _ A)as(bo&Bo&Cell);exists bo,a;split;[exact Bo|split;[exact Cell|]].
- change(Some(ValWord(a+((n2w j*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord dst))in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w in V;injection V as<-;replace(16*j)with(j*16)by lia;reflexivity.
- change(Some(ValWord(a+((n2w j*n2w 16)+n2w 0))%w)=Some(ValWord dst))in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w in V;injection V as<-;replace(16*j+0)with(j*16)by lia;reflexivity.
Qed.
End QZG.

Module QcGq.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa9 QbO QaT.
Import words.
Import QcU Qeq QcG Qbv QbV Qbk QaT Qgx Qcz Qai Qky QjW QaXF Qav Qae QQ Qdx QcY Qa7 Qax Qao QaV Qab Qbx QaM Qbl Qiq QfM QyP Qf0 Qaw QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QSL QmY QDh QcS QaG QY Qak QaP QaD Qah Qbf QIU QNH QZG QR0 QBL Qko Qdu QdN Qaa.
Local Opaque guestAst Yi Ybf Yeu.


Import Qak QLm QDh.
Example receipt_keeps_block_name:keeps_key(strlit "bo")Ynq Yb0=true.
Proof. vm_compute;reflexivity. Qed.
End QcGq.

Module QcGr.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa9 QbO QaT.
Import words.
Import QcU Qeq QcG Qbv QbV Qbk QaT Qgx Qcz Qai Qky QjW QaXF Qav Qae QQ Qdx QcY Qa7 Qax Qao QaV Qab Qbx QaM Qbl Qiq QfM QyP Qf0 Qaw QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QSL QmY QDh QcS QaG QY Qak QaP QaD Qah Qbf QIU QNH QZG QR0 QBL Qko Qdu QdN Qaa.
Local Opaque guestAst Yi Ybf Yeu.
Import QcGq Qb1J QNH QEb QqU Qah4 QLm QAm QzU QrZ Qgx QZ Qbw QcY.
Local Opaque guestAst Yi Ybf Yeu.
 
Example field_store_sites:YeZ YdWu Yb0=
[panLang.Store(YPC false)(YUX false);panLang.Store(YPC true)(YUX true);
panLang.Store(YPC false)(YUX false);panLang.Store(YPC true)(YUX true)].
Proof. vm_compute;reflexivity. Qed.
Lemma YhrF {F}(s w:state 64 F)a e:code s=Yi ->reached Yb0 s(panLang.Store a e)w ->
YdWu(panLang.Store a e)=true ->exists high,a=YPC high/\e=YUX high.
Proof.
intros C At Mark;pose proof(Yc5 YdWu Yb0 s w _ C At Mark)as I.
rewrite field_store_sites in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as<- <-;
[exists false|exists true|exists false|exists true];auto.
Qed.
 
Lemma YhrG {F}(caller:state 64 F)(bo arr out:word 64)(j n:N):
code caller=Yi ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->Ya caller(strlit "index")(n2w j) ->j<n ->
w2n bo+88<=w2n arr ->w2n arr+16*n+16<=w2n out ->YdXC caller bo arr.
Proof.
intros C Bo Id Count Above Room a e w dst At Mark Fw D.
destruct(YhrF caller w a e C At Mark)as(high& -> & ->).
assert(Iw:Ya w(strlit "index")(n2w j))by(unfold Ya;rewrite(YejL high caller w C At);exact Id).
destruct(YhrE high w j dst Iw D)as(b&p&B&Cell& ->).
rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ C receipt_keeps_block_name At)),Bo in B.
injection B as<-;unfold Yj in Cell;unfold field_word in Fw;rewrite Fw in Cell;injection Cell as<-.
intro E;apply(f_equal w2n)in E;pose proof(w2n_lt out)as Top.
destruct high;rewrite !Yq in E by lia;lia.
Qed.






 
End QcGr.

Module QcGs.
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
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QdP Qao Qbq Qbu QbX Qab Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK Qi2 Qbv Qam Qgx Qak Qgs Qah QdN Qdu QcS Qa6 QLm QZ0 QAv QcGo QRJ QQw QQD Qb1o QcGn QcGq QUp QZG QBL QR0 QQf QcGr QzU QagI Qb1J.
Definition YhrH {F}(s:state 64 F)frame:=forall high u dst,
reached Yb0 s(Store(YPC high)(YUX high))u ->
eval u(YPC high)=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Theorem YhrI {F}(s:state 64 F)frame:
code s=Yi ->YhrH s frame ->YdVc s frame ->
forall p,List.In p(invariant_sites YJ9 Yb0) ->YdKr p=true ->p<>YdKz ->
p<>YdLD ->YdLO p=false ->YdW Yb0 s(fun st=>holds frame(memory st))p.
Proof.
intros C Fields Slots p In Store Length Element Counter.
assert(L:YdL0 p=false)by(destruct(YdL0 p)eqn:Test;[apply YdL9 in Test;contradiction|reflexivity]).
assert(El:YdVD p=false).
{ destruct(YdVD p)eqn:Test;[|reflexivity].
assert(J:List.In p(filter YdVD(invariant_sites YJ9 Yb0)))by(apply filter_In;auto).
rewrite(proj2 remaining_stores_checked)in J;destruct J as[<-|[]];contradiction. }
assert(J:List.In p(filter YdVQ(invariant_sites YJ9 Yb0))).
{ apply filter_In;split;[exact In|unfold YdVQ;now rewrite Store,Counter,L,El]. }
rewrite(proj1 remaining_stores_checked)in J;apply in_map_iff in J as([a e] & <- &Member).
intros u r v At Live Run Flow;cbn[fst snd]in*.
apply(holds_local frame(memory u)(memory v));[|exact Live];intros addr Own.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u a)as[[[dst]| |]|]eqn:A;try solve[injection Run as _<-;reflexivity].
destruct(eval u e)as[value|]eqn:V;[|injection Run as _<-;reflexivity].
destruct(YdVR s u a e value C At Member V)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)));injection Run as _<-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|Ne];[|reflexivity].
assert(Ne:addr<>dst).
{ destruct Member as[H|[H|[H|[H|[]]]]];injection H as<- <-.
- exact(Fields false _ _ At A addr Own).
- exact(Fields true _ _ At A addr Own).
- exact(YdVg false s u frame dst C Slots At A addr Own).
- exact(YdVg true s u frame dst C Slots At A addr Own). }
congruence.
Qed.
End QcGs.

Module QcGt.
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
Import QAV Qa7 QfX QaN Qch Qbr Qag Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import Qax QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO QagI Qagc QcS Qbg QvF QagK Qage Qbw QdP QAv QaG Qak Qgs QBL.
 
Import QzU Qagf QcGs QQf.
Lemma YhrJ {F}(s:state 64 F) (out:word 64)frame p args:
mapped s ->YjA(Yks(w2n out+96))s ->YdW5 s out ->
YdXF frame(w2n YG)(w2n out) ->YN p(strlit "encode_receipt")args ->
YcE Yb0 s(fun st=>holds frame(memory st))p(strlit "encode_receipt")args.
Proof.
intros M Floor Sponge Window Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached Yb0 s(Yh guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct(YdX7 s out M Floor _ Re)as(hp&H&Low&Hi).
pose proof(YdX6 s M _ Re(proj2 Sponge))as Actual.
apply(holds_local frame(memory(set_locals ls(dec_clock u))));[|exact Live].
intros a Owned;destruct(Window a Owned)as(Bottom&Top).
exact(YdWn _ v hp _ _ _ rv(path_mapped _ _ _ _ M Re)H Hi Actual E a Bottom ltac:(lia)).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(YdWz u args ls rt err v Cu Enter E).
Qed.
Theorem YhrK {F}(s:state 64 F) (out:word 64)frame:
mapped s ->YjA(Yks(w2n out+96))s ->YdW5 s out ->
YdXF frame(w2n YG)(w2n out) ->YhrH s frame ->YdVc s frame ->
(forall p f args,List.In p(invariant_sites YJ9 Yb0) ->(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
YN p f args ->YcE Yb0 s(fun st=>holds frame(memory st))p f args) ->
YdLQ s frame.
Proof.
intros M Floor Sponge Window Fields Slots Mutators;split;[exact(YhrI s frame(proj1 M)Fields Slots)|].
intros p f args In Writer Other Here;unfold YdKs,receipt_writers in Writer.
apply existsb_exists in Writer as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In k[strlit "create_ether";strlit "lst_new";strlit "encode_receipt";strlit "lst_push";strlit "clear_account_preserving_balance"])in K.
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Mutators _ _ _ In(or_introl eq_refl)Here).
- contradiction.
- exact(YhrJ s out frame p args M Floor Sponge Window Here).
- exact(YdVf s frame p args(proj1 M)Slots In Here).
- exact(Mutators _ _ _ In(or_intror eq_refl)Here).
Qed.
End QcGt.

Module QcGu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QQ QaO QJ Qaf QN QLm QcGp Qb1o QZ0 Qaw QZ Qah Qgx Qko QAv Qbw Qdx Qft Qao Qak Qab QcY QcS QcU Qac QcGt QEb Qagf QQf Qan QcGs QR0 Qagc.
Open Scope N_scope.
Local Opaque evaluate.




Definition YhrL {F}(s:state 64 F)frame:=
YhrH s frame/\
forall p f args,List.In p(invariant_sites YJ9 Yb0) ->
(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
YN p f args ->YcE Yb0 s(fun st=>holds frame(memory st))p f args.
End QcGu.

Module QFW.
Import QaO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB.
Open Scope N_scope.

Import Qaq Qak QY Qcc QNO QSq.

Import Q0i QcS QLm QiK Qv9 Qko QAv.

Import Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7.

Import QyI QPe Qf0 QNL Qsx ProtectedGlobal Qa3 Qah QaK QaG.
Local Abbreviation body:=(Yh guestFn_lst_push).
Import Qb1j.
Definition YhrM {F}(s:state 64 F)(hp:word 64)bs pl rows n bo arr cell(read:word 64->Prop):Prop:=
(forall a,read a ->w2n a+8<=w2n hp) /\ read(bo+n2w 64)%w/\
forall(t:state 64 F)top,Yo t top ->w2n hp<=w2n top<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k Yhv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YbP t bo arr pl rows n bs cell.




Definition YhrN {F}(s:state 64 F)l bs pl rows n bo arr cells:=
exists hp data count cap,Yo s hp/\w2n hp<=w2n Yz/\16*cap<dimword 64/\count<=cap/\
Yfa s l data count cap/\forall c,cells c ->exists read,
YhrM s hp bs pl rows n bo arr c read/\
(forall off,List.In off[0;8;16] ->~read(l+n2w off)%w) /\
(count<cap ->~read(data+n2w count*n2w 8)%w).
End QFW.

Module Q1C.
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
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaG Qak QY Qan QbH Qbl Qgx QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD.
Import QFW Qcc QYP ProtectedGlobal Qa3 Qah QaK QaO.
Example raw_row_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 5)YvC)Yhv=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YhrO {F}(s t:state 64 F)hp top bs pl rows n bo arr cell read:
YhrM s hp bs pl rows n bo arr cell read ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k Yhv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YhrM t top bs pl rows n bo arr cell read.
Proof.
intros(Below&Count&Frame)Grow D B W K;split;[intros a R;specialize(Below a R);lia|split;[exact Count|]].
intros u stop H Range Du Bu Wu Ku;apply(Frame u stop H ltac:(lia)(eq_trans Du D)(eq_trans Bu B)).
- intros a R;exact(eq_trans(Wu a R)(W a R)).
- intros k In;exact(eq_trans(Ku k In)(K k In)).
Qed.

Definition YhrP {F}(s:state 64 F)bo arr pl rows n bs cell l(read:footprint):=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yan s bo 40 l/\
read(bo+n2w 40)%w/\YBP s l read/\
exists hp,Yo s hp/\YhrM s hp bs pl rows n bo arr cell read.

Lemma YhrQ {F}(s t:state 64 F)bo l read hp:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 40 l ->
YBP s l read ->Yo s hp ->evaluate(YvC,s)=(None,t) ->
exists top,Yo t top/\w2n hp<=w2n top.
Proof.
intros M Bo(Dom&Ptr) (old&data&count&cap&H&Words&Pos&Size&Head& (End&Limit) &_)Hp Run.
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(YZO false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHU _ _ _ _ _ _ _ Run)]]. }
destruct(Ya4 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YdVd false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YKW s _ _ _(Ydx s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Yba(strlit "bo")(YQE false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call;destruct Words as(Base&Len&K).
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YeB0(YLy s l)z l hp count cap 8 rv M Hp Limit ltac:(lia)Size ltac:(lia)
eq_refl eq_refl Len K Call)as(Frontier&Gain).
destruct(YcX _ _ _ _ Step)as(value&_& ->).
set(stop:=if count<?cap then hp else Yab hp(n2w(8*cap*2)))in*.
exists stop;split;[unfold Yo;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop));rewrite(proj2(Ybj _ _ _ _ Store));exact Frontier|lia].
Qed.

Theorem YhrR {F}(s t:state 64 F)bo arr pl rows n bs cell l read:
mapped s ->YhrP s bo arr pl rows n bs cell l read ->
evaluate(YvC,s)=(None,t) ->YhrP t bo arr pl rows n bs cell l read.
Proof.
intros M(Bo&Slot&R&Live&hp&H&Reads)Run.
destruct(YhrQ s t bo l read hp M Bo Slot Live H Run)as(top&T&Grow).
destruct(YfFE s t bo l read M Bo Slot Live Run)as(New&Keep).
assert(Keys:forall k,List.In k Yhv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof raw_row_catalog_globals as All;rewrite forallb_forall in All.
exact(YbG k _(Ybx k 5)YvC(All k In)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[rewrite Keys by(unfold Yhv;cbn;tauto);exact Bo|split].
- destruct Slot as(Dom&V);split;[now rewrite D|unfold Yj;rewrite Keep by exact R;exact V].
- split;[exact R|split;[exact New|exists top;split;[exact T|exact(YhrO s t hp top bs pl rows n bo arr cell read Reads Grow D B Keep Keys)]]].
Qed.
End Q1C.

Module QDu.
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
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaG Qak QY Qan QbH Qbl Qgx QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD.
Import QFW Qcc QYP ProtectedGlobal Qa3 Qah QaK QaO.
Import Q1C Q1f Q1Q Qds.
Definition YhrS {F}(s:state 64 F)bo arr pl rows n bs c raw stable read:=
YhrP s bo arr pl rows n bs c raw read/\Yan s bo 72 stable/\
YBP s raw(YfFG bo stable) /\YBP s stable read.

Lemma YhrT {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->YhrS s bo arr pl rows n bs c raw stable read ->
evaluate(YvC,s)=(None,t) ->YhrS t bo arr pl rows n bs c raw stable read.
Proof.
intros M(Raw&Slot&Peer&Stable)Run.
pose proof(YhrR s t bo arr pl rows n bs c raw read M Raw Run)as New.
destruct Raw as(Bo&RawSlot&_&Vec&hp&H&_).
destruct(YhrQ s t bo raw read hp M Bo RawSlot Vec H Run)as(top&Top&Grow).
destruct(YfFE s t bo raw _ M Bo RawSlot Peer Run)as(Next&Keep).
assert(Credit:YaJ(w2n hp)(globals t)).
{ destruct Next as(last&data&count&cap&L&_&_&_&_& (_&Limit) &_).
unfold Yo in L,Top;rewrite Top in L;injection L as<-;exists top;auto. }
split;[exact New|split;[split|split]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- unfold Yj;rewrite Keep by(right;left;reflexivity);exact(proj2 Slot).
- exact Next.
- apply(YfFJ s t stable read hp Stable H Credit).
intros off In;apply Keep;right;right;exists off;auto.
Qed.

Theorem YhrU {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->YhrS s bo arr pl rows n bs c raw stable read ->
evaluate(Ysw,s)=(None,t) ->YhrS t bo arr pl rows n bs c raw stable read.
Proof.
intros M Live Run.
set(I:=fun u:state 64 F=>mapped u/\YhrS u bo arr pl rows n bs c raw stable read).
enough(Final:I t)by exact(proj2 Final).
refine(Ybn0 I _ YvC eq_refl _ _ s t(conj M Live)Run).
- intros u Inv;exact Inv.
- intros u z(Mu&Pair)E;exact(conj(YQ _ _ _ _ E Mu)(YhrT u z _ _ _ _ _ _ _ _ _ _ Mu Pair E)).
Qed.
End QDu.

Module QXr.
Import Qak Qcc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbq QagI.

Import Qqe QvF Qcs QbN Qft QfO QaS QaU QZ Qb1g QT6 Qcb Qan QzU Qagc QOV.

Import QZo Q0J QBL QEb Qko Qbw QQw QRJ QcS QdP Qj2.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Import QXe QFz Qkd Qbr QagI QZo QQD Qb1h QagK QR0 QagJ QvF QOV QQf Qf0 Qb1i Qb1j QiG Qak QyI QBL.

Import QdP.
Definition YhrV stable tail:=DecCall(YHR stable)One(strlit "lst_push")(YZO stable)(Seq(YdVV stable)tail).
Definition YhrW stable:=match filter YdVb(invariant_sites YJ9(YekF stable))with
|[DecCall _ _ _ _(Seq _ q)]=>q|_=>Skip end.






Definition YhrX:=List.firstn 2 QXe.residual_stores.
End QXr.

Module QcGv.
Import QFW Qak Qcc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbq QagI.

Import Qqe QvF Qcs QbN Qft QfO QaS QaU QZ Qb1g QT6 Qcb Qan QzU Qagc QOV.

Import QZo Q0J QBL QEb Qko Qbw QQw QRJ QcS QdP Qj2.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Import QXe QFz Qkd Qbr QagI QZo QQD Qb1h QagK QR0 QagJ QvF QOV QQf Qf0 Qb1i Qb1j QiG Qak QyI QBL QXr Qxr Q4k Q1J QQ QdP Qbw.
Section Walk.
Context {F:Type}(stable:bool)(caller x:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation root:=(YekF stable).
Local Abbreviation inv:=(YkF bo arr pl rows n bs cells).
Hypothesis Mc:mapped caller.
Hypothesis Cells:exists c,cells c.
Hypothesis Piece:if stable then reached Yb0 caller stable_push x else x=caller.
Hypothesis Pl:w2n YG<=w2n pl.
Hypothesis Order:w2n pl+64<=w2n bo.
Hypothesis Scratch:Yb4 x Yc8 Yc7 YG.
Hypothesis Fields:forall q,List.In q YhrX ->YdW root x inv q.
Hypothesis Accounts:forall p f args,
(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
YN p f args ->forall s pc ls rt rv z,reached root x p s ->inv s ->
QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->inv z.
Hypothesis Geo:forall s l,reached root x(YhrV stable(YhrW stable))s ->inv s ->
eval s(Yba(strlit "bo")(YQE stable))=Some(ValWord l) ->YhrN s l bs pl rows n bo arr cells.




End Walk.
End QcGv.

Module QcGw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFW QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import Qko QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbw Qbq.

Import Qqe QvF Qcs QbN Qft QfO QaS QaU QZ Qb1g QT6 Qcb Qan QzU Qagc QOV Qxr Q0J QJQ Qa7 QEb QdN Qbv QeJ QbO QaB QXe Qb1h QcGv QXr Qb1j QcFh QWP Qcf QFz QR0 QBL QZo Qak QagI QQf QRF.
Section Settlement.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(first:state 64 F).
Local Abbreviation inv:=(YkF bo arr pl rows n bs cells).










End Settlement.
End QcGw.

Module QVf.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbx QbE Qax QN QT Q2N Qbl.

Local Opaque evaluate Yi guestAst.
Section Enclosing.
Variables owner mark:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint enclosing_on_spine(p:prog 64):option(prog 64):=
if owner p then Some p else if mark p then None else match p with
|Dec _ _ _ b=>enclosing_on_spine b
|Seq a b=>if excludes_site mark allowed a then enclosing_on_spine b else None
|DecCall _ _ f _ b=>if allowed f then enclosing_on_spine b else None
|_=>None end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Theorem Y2O {F} p outer:enclosing_on_spine p=Some outer ->
forall(s u:state 64 F)q,code s=Yi ->reached p s q u ->mark q=true ->
exists v,caller_path owner outer v p s/\reached outer v q u.
Proof.
revert outer;induction p;intros outer Check st last goal Code Path Hit;cbn[enclosing_on_spine]in Check;
destruct(owner _)eqn:Own in Check;try solve[injection Check as<-;exists st;split;[now apply at_mark|exact Path]];
destruct(mark _)eqn:Miss in Check;try discriminate Check;
destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&t&Edge&Within)];try solve[rewrite Miss in Hit;discriminate];
pose proof(Yfb _ _ _ _ Code Edge)as Ct.
- inversion Edge;subst;destruct(IHp outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_dec;[exact Own|eassumption|reflexivity|exact Before]|exact Inside].
- destruct(excludes_site mark allowed p1)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+pose proof(YaT mark allowed closed _ _ _ _ Ct Safe Within);congruence.
+destruct(IHp2 outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_seq;[exact Own|eassumption|exact Before]|exact Inside].
- destruct(allowed _)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allowed closed _ _ _ _ _ _ Code E Safe)as Bad end.
pose proof(YaT mark allowed closed _ _ _ _ Ct Bad Within);congruence.
+destruct(IHp outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_bind;[exact Own|eassumption|eassumption|reflexivity|reflexivity|exact Before]|exact Inside].
Qed.
End Enclosing.
End QVf.

Module Q1Y.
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
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO.
Local Lemma at_raw_binding {F}(s u:state 64 F)q:
code s=Yi ->reached YvC s q u ->YPA q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site YPA outside_transaction child=true).
{ pose proof(YaT _ _(proj1 raw_push_closed)child v q u(Yfb _ _ _ _ C E)Off Next);congruence. }
unfold YvC in E;inversion E;subst;[eapply Yeq;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem YhrY {F}(s u:state 64 F)q bo arr pl rows n bs c l read:
mapped s ->YhrP s bo arr pl rows n bs c l read ->
reached Ysw s q u ->YPA q=true ->YhrP u bo arr pl rows n bs c l read.
Proof.
intros M Live At Mark;remember(clock s)as fuel;revert s M Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Live At ->.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold Ysw in E;inversion E;subst.
- rewrite(at_raw_binding(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+match goal with Run:evaluate(YvC,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
exact(IH(clock z)ltac:(lia)z(YQ _ _ _ _ Run M)
(YhrR(dec_clock s)z bo arr pl rows n bs c l read M Live Run)Next eq_refl)end.
+exfalso;match goal with H:evaluate(YvC,_)=(Some panSem.Continue,_) |- _=>exact(YfQ YvC eq_refl _ _ _ H)end.
Qed.
Local Opaque YfFK.
End Q1Y.

Module QM2.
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
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Definition YsK(p:prog 64):=match p with Seq(While _ row)_=>YPA row|_=>false end.
Definition YhrZ:=enclosing_on_spine YsK YPA outside_transaction(YekF false).
Definition Yhra:=match YhrZ with Some(Seq _ tail)=>tail|_=>Skip end.
End QM2.

Module QZS.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbx QbE Qax QN QT Q2N Qbl.

Local Opaque evaluate Yi guestAst.
Section Replace.
Variable mark:prog 64->bool.
Variable replacement:prog 64.
Definition Yhrb(build:prog 64->prog 64)(rest:option(prog 64)):=
match rest with Some q=>if mark(build q)then None else Some(build q)|None=>None end.
Fixpoint replace_spine(p:prog 64):option(prog 64):=
if mark p then Some replacement else match p with
|Dec k sh e b=>Yhrb(Dec k sh e)(replace_spine b)
|Seq a b=>Yhrb(Seq a)(replace_spine b)
|DecCall k sh f args b=>Yhrb(DecCall k sh f args)(replace_spine b)
|_=>None end.

Theorem Yhrc {F} target(u s:state 64 F)p:
caller_path mark target u p s ->mark replacement=true ->
forall new,replace_spine p=Some new ->caller_path mark replacement u new s.
Proof.
intros Path Hit;induction Path;intros new Check;cbn[replace_spine]in Check;try rewrite H in Check.
- destruct target;cbn[replace_spine]in Check;rewrite H in Check;injection Check as<-;apply at_mark;exact Hit.
- destruct(replace_spine b)as[next|]eqn:R;cbn[Yhrb]in Check;[|discriminate Check].
destruct(mark(Dec k sh e next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_dec;[exact Off|eassumption|assumption|apply IHPath;reflexivity].
- destruct(replace_spine b)as[next|]eqn:R;cbn[Yhrb]in Check;[|discriminate Check].
destruct(mark(Seq a next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_seq;[exact Off|eassumption|apply IHPath;reflexivity].
- destruct(replace_spine q)as[next|]eqn:R;cbn[Yhrb]in Check;[|discriminate Check].
destruct(mark(DecCall k sh f args next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_bind;[exact Off|eassumption|eassumption|assumption|assumption|apply IHPath;reflexivity].
Qed.
End Replace.
End QZS.

Module QW5.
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
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Definition Yhrd:=enclosing_on_spine YsK Yqo outside_transaction Yb0.
Definition Yz7:=match Yhrd with Some(Seq _ tail)=>tail|_=>Skip end.
Example stable_loop_routes:
Yhrd=Some(Seq Ysw Yz7) /\
replace_spine YsK(Seq Ysw Yhra)Yb0=Some(YekF false) /\
enclosing_on_spine Yqo Yqo outside_transaction Yz7=Some stable_push/\
replace_spine Yqo stable_site Yz7=Some YfFK/\
excludes_site Yqo outside_transaction Ysw=true/\
excludes_site Yqo outside_transaction(Seq(YdVV true)(YhrW true))=true/\
stable_push=YhrV true(YhrW true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Example stable_copy_keys:
forallb(fun k=>globals_check k(preserves_key k 5)(before_mark Yqo Yz7))Yhv=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yhre {F}(s t:state 64 F)q:code s=Yi ->
reached stable_push s q t ->Yqo q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
destruct stable_loop_routes as(_&_&_&_&_&Safe&Shape).
exfalso;enough(Off:excludes_site Yqo outside_transaction child=true).
{ pose proof(YaT _ _(proj1 ProofBatch0082.QW3.exclude_stable_push)child v q t(Yfb _ _ _ _ C E)Off Next);congruence. }
rewrite Shape in E;unfold YhrV in E;inversion E;subst;
[eapply Yeq;[exact(proj1 ProofBatch0082.QW3.exclude_stable_push)|exact C|eassumption|reflexivity]|exact Safe].
Qed.
End QW5.

Module QcGx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFW QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import Qko QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbw Qbq.

Import Qqe QvF Qcs QbN Qft QfO QaS QaU QZ Qb1g QT6 Qcb Qan QzU Qagc QOV Qxr Q0J QJQ Qa7 QEb QdN Qbv QeJ QbO QaB QXe Qb1h QcGv QXr Qb1j QcFh QWP Qcf QFz QR0 QBL QZo Qak QagI QQf QRF QW5 QDu QW3 QcGw QM2 Q1C QZp QOT QaN.
Section Sites.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).




End Sites.
End QcGx.

Module QcGy.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qfx Qaz Qai9 Q8d Qlr Q9Y Qdq Qdw Qac Qb7.
Definition YEt {F}(sys:state 64 F):=forall target,Ya sys(strlit "target")target ->forall launch,
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycg launch ->
memory launch target=memory sys target ->YQw launch target.
Definition Yhrf {F}(start sys:state 64 F):=forall b first target,
reached QG.entry_call start YaV b ->reached YaV b(Yh guestFn_process_unchecked_system_transaction)first ->
Yl first=Yl b ->Y2l YkN b YoU first sys ->
Ya sys(strlit "target")target ->memory sys target=memory first target.
Theorem Yhrg input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock sys ->Yhrf start sys ->YEt sys.
Proof.
intros D start Sys U P T Prior target Name launch R E.
destruct(Ydb6 input ctxt s0 k sys lower target D Sys Name T U P)as(b&B&From&Miss).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcvM YkN YoU b sys(path_mapped _ _ _ _ M B)From)as(first&First&Frame&Cases).
apply(Miss Ycg launch(Yn _ _ _ _ _ _ Sys R));rewrite E.
destruct Cases as[<-|Later];[|rewrite(Prior b first target B First Frame Later Name)].
all:exact(f_equal(fun st:state 64 _=>memory st target)Frame).
Qed.
End QcGy.

Module QcGz.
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
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QdP Qao Qbq Qbu QbX Qab Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qi2 Qbv Qam Qgx Qak Qgs Qah QdN Qdu QcS Qa6 QLm QZ0 QAv.
Lemma Yhrh {F}(s t:state 64 F)bo off n name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off<dimword 64 ->n<dimword 64 ->off<>n ->
evaluate(accumulate n name,s)=(r,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros Bo Fit Bound Apart W;unfold accumulate in W.
set(e:=Op asm.Add[Yba(strlit "bo")n;Var Local name]:exp 64)in*.
pose proof(Ydx s(strlit "bo")bo n Bo)as A.
destruct(eval s e)as[v|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _<-;reflexivity. }
destruct(Yw9 s _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _<-;reflexivity].
- destruct(YbH _ _ _ _ _ _ A V W)as(_&_&Keep);apply Keep.
intro Eq;apply Apart;exact(proj1(Ydn bo off n Fit Bound)Eq).
Qed.
End QcGz.

Module QcH0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbP.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).

Import QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ QjP Qch Qbr Qxr Qlz Qb36 QcFi Qcf QcGz QcGp QcGn QaO Qco Qjw Qgx Qah QZ Qdu QdN.



Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(YkF bo arr pl rows n bs cells s/\YoV s bs bo arr).






End Pointer.
End QcH0.

Module Q1Z.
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
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Lemma Yhri {F}(s u:state 64 F)bo arr pl rows n bs c raw stable read ptr:
mapped s ->YhrS s bo arr pl rows n bs c raw stable read ->
caller_path Yqo stable_push u Yz7 s ->
eval u(Yba(strlit "bo")(YQE true))=Some(ValWord ptr) ->
YBP u ptr read.
Proof.
intros M((Bo&_&_&_&hp&H&Foot) &Slot&Peer&Stable)Path Operand.
destruct stable_loop_routes as(_&_&_&Replace&_).
pose proof(Yhrc Yqo stable_site _ _ _ _ Path eq_refl _ Replace)as Full.
pose proof(cut_path_reaches _ _ _ _ _ Full)as At.
pose proof Stable as(old&data&count&cap&Ho&Words&Pos&Size&Head& (End&Limit) &Sep).
unfold Yo in Ho;rewrite H in Ho;injection Ho as<-.
destruct(YfFX s u stable_site hp M H Limit At eq_refl)as(Credit&Keep).
assert(Keys:forall k,List.In k Yhv ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In;pose proof stable_copy_keys as K;rewrite forallb_forall in K.
exact(YbCt k _(Ybx k 5)_ _ _ _ _ Path(proj1 M)(K k In)). }
assert(D:memaddrs u=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ M At));exact(eq_sym(proj2 M))).
destruct Credit as(top&T&Gain&TopLimit).
pose proof Peer as(h&pdata&pn&pc&Hpeer&_&_&_&_&_&Psep).
unfold Yo in Hpeer;rewrite H in Hpeer;injection Hpeer as<-.
assert(CU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Keys by(unfold Yhv;cbn;tauto);exact Bo).
assert(SU:Yj u bo 72=Word stable).
{ unfold Yj;rewrite Keep by(apply(proj1(Psep _(or_intror(or_introl eq_refl)))));exact(proj2 Slot). }
pose proof(YKW u _ _ _(Ydx u _ _ _ CU)ltac:(rewrite D;exact(proj1 Slot))SU)as E.
change(eval u(Yba(strlit "bo")(YQE true))=Some(ValWord stable))in E;rewrite E in Operand;injection Operand as<-.
exists top,data,count,cap;split;[exact T|split].
- destruct Words as(W&X&Y);unfold Yfa,Yj;split;[|split];rewrite Keep;
try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros x R;destruct(Sep x R)as(Old&Hdr&Buf);split;[exact(N.le_trans _ _ _ Old Gain)|exact(conj Hdr Buf)].
Qed.

Lemma Yhrj {F}(s:state 64 F)l P:
mapped s ->YBP s l P ->YcMm s l P.
Proof.
intros M(hp&data&n&cap&Heap&Words&Pos&Size&Header& (End&Limit) &Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
apply(YdWE s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Example raw_loop_receipt_path:
enclosing_on_spine YsK YPA outside_transaction Yb0=Some(Seq Ysw Yz7) /\
excludes_site YPA outside_transaction Yz7=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q1Z.

Module QcH1.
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
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qmo Qeu QQ9 QvF Qyb QSi QUj QcG QcY QaS QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL Q1Z QcGz QBL QagI Qagc QzU QT6 QOV Qiz QLm QRJ QQw QR0 Qeq Qcb Qan Qft Qdx QcU QaeK QAv Qbw.



Section Receipt.
Context {F:Type}(s:state 64 F)(bo arr pl rows n bs c out:word 64).
Local Abbreviation word:=(bo+n2w 24)%w.
Local Abbreviation frame:=(YiB word(memory s word)).










End Receipt.
End QcH1.

Module QcH2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbP.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).

Import QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ QjP Qch Qbr Qxr Qlz Qb36 QcFi Qcf QcGz QcGp QcGn QaO Qco Qjw Qgx Qah QZ Qdu QdN QcH0 QcH1 QEb Qan Qaj QjN Q64.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(YkF bo arr pl rows n bs cells s/\YoV s bs bo arr).










End Pointer.
End QcH2.

Module QcH3.
Import Base.
Import words.
Import panLang.
Import panSem.
Import QcGw QcH2 QcH1 QcGx QM2 QXe QaN QDu QOT Q1Z QQf QaO QQ.
Open Scope N_scope.

Section SharedLoop.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).













End SharedLoop.
End QcH3.

Module QQs.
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
Import Qh4 QaA QcW Qtc QrN Qbv QeJ Qdu Qi1 Qgx QbV Qrr QnS QaT Qbk QG QJ QQ Qau Qaa Qaj QaM Qai QU Qav Qae Qac QY QiK Qlz Qf3 Qar QZ Qab Qa8 QaC Qa7 Qaz QeG QN QT Qaf Qcc QgE Qic Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yhrk {F}(site:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:=
Ya site(strlit "m")msg/\Yj site msg 24=Word ptr/\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)YbA=Some(ValWord buf) /\
w2n buf+64<=w2n tx/\w2n arr+128<=floor/\
YaU site bs tx msg fence first(fun b len=>
YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\len=Yc6 bo arr)) /\
Yf7 site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).




Theorem Yhrl input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val msg ptr tx log buf dir floor fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->
let s:=set_locals ls(dec_clock site)in evaluate(Ybf,s)=(Some(panSem.Return val),ret) ->
lower<=clock ret ->YkF bo arr pl rows n bs(fun c=>c=ws)site ->
Yhrk site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->
Yep8 bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Run Cut Inv(Named&Target&Low&Journal&Buffer&Top&Floor&Tables&Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Here:reached QG.entry_call start Ybf s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed&Root&Bad&Only&_).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Root Bad Here)as(q&out&Mark&Out&Path).
pose proof(Yc5 _ _ _ _ _(proj1 M)Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp&old&fresh&warm&Hp&_&_&_&_&_&MsgEnd&FirstEnd&Bs&_).
destruct(Yo0 input ctxt s0 k out _ s D Out Path)as(owner&Owner&Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as<-.
pose proof(Yva input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_&_&Ix&hp0&d&parts&records&zones&keybuf&fl&_&_&_&_&_&KeyEnd&_).
destruct Ix as(hi&journal&kb&items&row&_&_&Buf0&Align&Order&_).
change(FLOOKUP(globals site)YbA=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as<-.
destruct(YbiL start s lower M(Yae _ _ _ D)U P Here ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(h&fp&sp&A&O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:Ya s(strlit "msg")msg).
{ destruct Enter as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as<-.
rewrite(YP _ _(proj1 M)_ _ At)in Look.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
pose proof(f_equal(fun v=>option_map(fun data=>fst(snd data))v)Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP ls(strlit "msg")=Some(ValWord msg)).
injection Ls as Ls;rewrite<-Ls.
reflexivity. }
split;[exact SName|split].
- exists hp,fp,sp;exact(conj A(conj O(ltac:(lia):w2n msg+176<=w2n hp))).
- split;[exact Target|split;[exact Low|split]].
+constructor;try assumption;[split;lia].
+split;[exact Key|split;[exact Journal|split]].
*exact Tables.
*exact(Yz5 site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence)eq_refl Cat).
Qed.
End QQs.

Module QSl.
Import QQg QhQ Q7F QqP Qbp QMD QTT QTo Qmb Qxr QbG QsI.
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
Import Qh4 QaA QcW Qtc QrN Qbv QeJ Qdu Qi1 Qgx QbV Qrr QnS QaT Qbk QG QJ QQ Qau Qaa Qaj QaM Qai QU Qav Qae Qac QY QiK Qlz Qf3 Qar QZ Qab Qa8 QaC Qa7 Qaz QeG QN QT Qaf Qcc QgE Qic Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QQs QSz QRk QcFi QHa QcEQ QE5 QaR QiD QdN QaV QsX QPQ QcEP QFP Qah.

Import Qa9 Qas Qaq QeE.

Lemma Yhrm {F}(s:state 64 F)bs tx msg fence first regular lo base arr:
w2n lo<=w2n base ->w2n base<=w2n arr ->
YaU s bs tx msg fence first(YMY regular lo arr) ->
YaU s bs tx msg fence first(YMY regular base arr).
Proof.
intros Low Hi(hp&old&fresh&warm&Ptr&A&Cap&Bs&Tx&Fence&Msg&End&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact A|split;[exact Cap|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact End|]]]]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|split;[exact W|split;[|split;[exact ND|]]]]]]].
- split;[|exact(proj2 Group)];intros item I;destruct(proj1 Group item I)as(R&Apart);split;[exact R|].
intros b len d size[Reg|(-> & ->)]Seg;[exact(Apart b len d size(or_introl Reg)Seg)|].
pose proof(Apart lo(Yc6 lo arr)d size(or_intror(conj eq_refl eq_refl))Seg).
unfold YU,Yc6 in*;lia.
- intros b len[Reg|(-> & ->)];[exact(Bounds b len(or_introl Reg))|].
pose proof(Bounds lo(Yc6 lo arr)(or_intror(conj eq_refl eq_refl))).
unfold Yc6 in*;lia.
Qed.

Definition Yhrn {F}(s:state 64 F)(a:word 64):=
exists env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) /\a=(env+n2w 32)%w.

Import QdC QCR QNS Qjd Qan Qd0 Qbs QCy Qv7 QOD QR7 QzG QbI.
End QSl.

Module QcH4.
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
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QcFK QcFJ QpR Qlz Qc1 QPB Qb0 QmP QLK Qcc QRF Q8o QSM Qgx Qah QeE Qa9 QjY QcF6 QcF3 Qcf QcFL.
Import words.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qab Qaa Qai Qam QLK Qb0 QUV QiK QIW Qdw Qfe Qb5 Qlz Qfx QgE Qa7 Q6V QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr Qbr QaM Qay Qbo QeD Qauv Qez Qtc QaA QcW Qas Qeb Qno Qbt Qcl Qbs Qbb QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qad Qb2 Qaq Qav7 Qcw QiL QaB QcF QoK Qd2 Qwm Qcj QfZ Qgm QiM QaW QaO QEY QCQ Qb1 Qdc Qa5 QbA Qae QZ Qar.
Import panSem.
Import Qb1 Qbs Qcl Qbt Qas QaI QaW Qbb Qbd Qad Qfi Qa5 Qaq Qdc Qgj Qc6 Qf3 Qcr Qoh QQ QY QaQ Qaj Qab Qa7 Qak Qae QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qca QeR Qes Qf3 QaC QFL Qbs Qbb Qas Qaz QaI Qfj QhZ Qaq Qb2 Qae.
Import alignment.
Import QEU QbIh Qc6 QaI Qb1 QcFM QSE QcFs Qb5y Qlz QoG Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QU Qau Qaj Qbl QcH QaM Qdq Qb0 Qrm QmK Qwt QEV Qou QY Qae QeD Qax QmP Qac QIM QUV QH8 QiK QRF QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QbO QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM Qcf QcFt QcFd QcEV QcEU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation mark:=(Yfe "sender").
Local Abbreviation price:= (Yfe "price").

 
Theorem Yhro input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->Ya en(strlit "tx")decoded ->

evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path price YfP p(Yde false)m ->lower<=clock p ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
YjN en bs bo ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr ->
exists key ts log buf dir floor,
let regions:=YmN(fun b len=>YhnX bs pl rows n bo arr ts log buf decoded b len \/Yexg bs bo b len)key in
Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n ts/\
Ycx bs pl rows n bo arr ts log buf regions p/\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor/\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(YmN(Yo5 bs pl rows n bo arr ts log buf)key)key/\
Ycx bs pl rows n bo arr ts log buf(YmN(Yo5 bs pl rows n bo arr ts log buf)key)p/\
Yo en ts/\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage/\YhC ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr EnvRows KeyLo KeyBo BoArr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycu _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhoY _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yexf start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_&Inv&Word&Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YUO start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yal en(Yde false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YekQ start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old&Gap).
destruct(Y2V start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof(YhnR start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc&key&Head&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&Words&La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _(Yhom m bs pl rows n bo arr ts log buf _
(YhnU m bs pl rows n bo arr ts log buf _(YhnW m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_&_&_&_&_&_&_&Span&_);lia) (Gap ts log buf G))
(Yhon start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)EnvRows ltac:(lia)BoArr ts log buf G)
KeyLo KeyBo))Ca)as(Fit&Q&L&C&RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)
as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(Yn _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct(Yhmw start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(obj&recip&Dlo& (Obj&_) &_).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as<-.
destruct(YtI start en m lower M B Site U P Te Fresh)as(top&Htop&Tsm&_&_&_&FreshWords).
pose proof G as(h&_&_&H&_&_&_&Th&_&Gt&_);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah&_&_&Ha&_&_&_&AF&_).
unfold Yo in Heap,Ha;rewrite Heap in Ha;injection Ha as<-.
destruct Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ Code
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code
(eq_refl:keeps_key(strlit "journal")Ydj Yal=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QcH4.

Module QcH5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpR QcFr QcFt QcFu QcFc QFP QbXC QSE QpN Qa7 QbX6 QQK QcFM QcF6 QcFR Q28 Qb5y Qc1 QcDz QJ Qaf QG QU QN QT Qcf QQ Qab Qaa Qaj Qau QEH QNy QaN Qka Qgx Qaz QgG Qaq QnS Q0b QrZ QbX9 Qao Qae Qad Qn1 Qam Qai Qan QaF Qb0 QbX5 QcFq Qca QaC Qb1 QaM QPB QbXB QcP Qbk QbV QaT Q46 QcEQ QgE Qas QEU Qcj QoG.
Import List.
Import words alignment.
Import lemmas.
Import QEU Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan Qaj QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qav QbR Qs7 Qaw ProtectedGlobal Qa3 QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Q46 QcFK QcFJ QPB Q8o QSM Qgx Qah QeE Qa9 QcF6 QcF3 Qcf QcFL QpR QmP Qb5y QoG QMx Qcc Qn1 Qab Qaa Qai Qam QLK Qb0 QUV QiK QIW Qdw Qfe Qb5 Qlz Qfx QgE Qa7 Q6V QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr Qbr QaM Qay Qbo QeD Qauv Qez Qtc QaA QcW Qas Qeb Qno Qbt Qcl Qbs Qbb QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qad Qb2 Qaq Qav7 Qcw QiL QaB QcF QoK Qd2 Qwm Qcj QfZ Qgm QiM QaW QaO QEY QCQ Qb1 Qdc Qa5 QbA Qae QZ Qar.
Import panSem.
Import Qb1 Qbs Qcl Qbt Qas QaI QaW Qbb Qbd Qad Qfi Qa5 Qaq Qdc Qgj Qc6 Qf3 Qcr Qoh QQ QY QaQ Qaj Qab Qa7 Qak Qae QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qca QeR Qes Qf3 QaC QFL Qbs Qbb Qas Qaz QaI Qfj QhZ Qaq Qb2 Qae.
Import alignment.
Import QEU QbIh Qc6 QaI Qb1 QcFM QSE QcFs Qb5y Qlz QoG Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QU Qau Qaj Qbl QcH QaM Qdq Qb0 Qrm QmK Qwt QEV Qou QY Qae QeD Qax QmP Qac QIM QUV QH8 QiK QRF QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QbO QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM Qcf QcFt QcEV QcEU QRk QcFd QcH4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example price_before_environment:first_before(Yfe "price")YeB(Yde false)=Some YfP.
Proof. vm_compute;reflexivity. Qed.

 
Theorem Yhrp input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall x z r,reached QG.entry_call start Yal x ->evaluate(Yal,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->
lower<=clock e ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->
YjN en bs bo ->YjN e bs bo/\Yhll e bs arr/\
exists be he,let a:=(be+n2w 32)%w in
memory e a=memory en a/\
w2n YG<=w2n a/\w2n a+8<=w2n he/\Yo e he/\w2n he<=w2n Yz/\
forall q t,reached Yal en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yhoq t bs bo.
Proof.
intros D start guard U P Init Prior Input At Fresh Path Time Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycu _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhoY _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhmw start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Prior en At Earlier Ip)
as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(Ywy(Yfe "price")YeB _ _ _ _ _ Path price_before_environment)as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhro input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Init Prior Input At Named Fresh Head ltac:(lia)Mf Seed Low Sponge ltac:(lia)ltac:(lia)Rows ltac:(lia)ltac:(lia)Arr)
as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(ToM:reached Yal en(Yde false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Head))as ToP.
pose proof(Yn _ _ _ _ _ _ ToP(cut_path_reaches _ _ _ _ _ Tail))as ToE.
pose proof(Yn _ _ _ _ _ _ At ToP)as Rp.
destruct ProofBatch0117.QcDz.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yhok input ctxt s0 k lower en D U P At Te)
as(be&actual&ben&Word0&BenLo&BenHi&BeEnd&Loc).
set(a:=(be+n2w 32)%w)in*.
destruct(Loc _ _ ToP)as(BeP&Bo0&Lbs&Lsk&Lj).
rewrite BoP in Bo0;injection Bo0 as<-.
pose proof(proj1 L)as(h&old&fresh&Ptr&Align&Cap&BsTop&TxTop&BsName&TsName&_).
destruct(Yo0 input ctxt s0 k out YfP p D Ro Site)as(owner&Owner&Sk).
rewrite BsName in Owner;injection Owner as<-.
pose proof(Lbs bs BsName)as BsA;pose proof(Lsk _ Sk)as KeyA;pose proof(Lj _ J)as LogA.
set(reg:=YmN(fun b len=>YhnX bs pl rows n bo arr ts log buf decoded b len \/Yexg bs bo b len)key).
assert(High:forall b len,reg b len ->w2n bs<=w2n b).
{ intros b len[[[[[_ H]|[->_]]|[->_]]|[->_]]|[->_]];lia. }
assert(Own:w2n bs<=w2n(YE bs) ->reg(YE bs)64).
{ intro H;left;left;left;left;split;[apply QgG.active_key_region|exact H]. }
destruct(Yhoo input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage reg
D U P Ro Site Tail ltac:(lia)BoP J Sponge ltac:(lia)Arr ltac:(lia)Fl ltac:(lia)Low Size Fit Sender High Own Q L Qs Ls C Above Empty)
as(Le&Frame).
assert(Covers:reg(YE bs)(w2n bo-w2n(YE bs)))by(left;right;split;reflexivity).
assert(Inside:YB(YE bs)(w2n bo-w2n(YE bs))a)by(unfold YB;lia).
pose proof(Frame _ _ a Covers Inside ltac:(lia) (or_intror LogA)ltac:(lia))as Ke.
assert(BeforeOutput:w2n a<w2n bo+88)by lia.
pose proof(PriceWords a ltac:(lia) (or_introl BeforeOutput)ltac:(lia))as Kp.
pose proof(proj1 Le)as(he&_&_&He&_&HeCap&_&TsEnd&_).
split.
- intros h0 xs Bind Ready r In b0 len c size Owned Seg.
exact(Yhop e bs pl rows n bo arr ts log buf reg Le h0 xs Bind Ready r In b0 len c size(or_introl(or_intror Owned))Seg).
- split.
{ refine(Yhlm e bs pl rows n bo arr ts log buf reg Le Covers _ ltac:(lia)Arr).
left;left;right;split;reflexivity. }
exists be,he;fold a.
repeat first[split;[assumption|]|split;[lia|]|split;[exact(eq_trans Ke Kp)|]].
intros q t R;destruct(Loc q t R)as(X&Y&_&_&Journal).
split;[exact X|split;[exact Y|]];intros env Name;rewrite X in Name;injection Name as<-.
exact(conj BeEnd(conj KeyA Journal)).
Qed.
End QcH5.

Module QcH6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qaa QU Qau Qai Qan Qaz QaC QY Qlr Qanu Qana QuS Qac Qbr QaN.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import QbC QxN QbX8 Qb2K Qea Qah Qpp QqU Qb0 QaY QG QQ QN QT QJ QaM Qai Qab Qgx Qaa Qag Qa7.
Import alignment.
Import Qdw Qdq Qev QRd QcD.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QaB Qge QaY Q7I Qgt Qb5 QeD.
Import words alignment.
Import QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QaH Qcw QaO QGJ Q26 Q5I Qu2 QSr Q3R QdJ Q27 Q33 QgK Qbh Qb2.

Import Q3S Qpl Q5Y Q4V Qmo QbR Qs7 ProtectedGlobal Qa3 QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QpN Qd6 Q7q QXf Q6x Q28 Q7d Q46 QVR Qfd Q76 QOd QbJ Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD Qb2a QEH Q9d Quw Qb2d Qkd QcDz QcEJ Q8o QSM QeE Qa9 QNy Qb2L QcEL QcEM QnS Qca QcEN Qxr QCM QCA Qfe Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QRY QcEO Qb2s QcFR QpR QcF6 QcFI QPB QbX0 QcFO QIb QcFf QcFh QcFg QWP Qcf Qb36 QcFi QSz QxN Qlr QqU QHa QcFo QcFq QF7 QaE Qat Qag Qgx Qav Qcz QcG QbV QZ Qbk Qb5z Qpp QZm QZQ Qa4 Qah QLK QYb QaY QbE Qbr QaT QNH Qb1J Qb1I Qch Qao QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.

Import Qpp QxN QL2 QTM Qdw Q9A.


Open Scope N_scope.

 
Theorem Yhrq input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YcS sc ->lower<=clock sc ->
exists b sys bo arr pl rows n bs cell,reached QG.entry_call start YaV b/\lower<=clock b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys/\lower<=clock sys/\
globals sys=globals b/\memory sys=memory b/\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\
w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbP b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yh9b start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YJu start en M Ren)as(init&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Ti.
destruct(Yhoy input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia)ltac:(lia))
as(b&bret&h&hret&Rb&_&Beacon&_&_&Ch&Hist&Ci&_).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S&A).
pose proof Beacon as Run;rewrite A in Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid0&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yh guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as Eq;subst pc.
assert(Rsys:reached YaV b(Yh guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached YaV b Yj2 b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(YaE _ _ _ _ Rsys)as Tsb.
destruct(Yhov input ctxt s0 k b _ lower D Rb Rsys ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&cell&Ws&Pl&Sp&Lo&Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End QcH6.

Module Q4B.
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
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import QaB QbXC QbWY Qgx Qah QbC Qau QIZ QFP QbWf Qan Qaj QaM Qa9 QaC QbXA QQ Qab Qai QJ QqU Qaa QG Qby Qad Qam QN Qpp QIb QcFr Qb0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Yhrr {F}(start:state 64 F)lower:=forall b initial be,
reached QG.entry_call start YkH b ->reached QG.entry_call start(Seq Yek Yfp)initial ->
lower<=clock initial ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w.

Theorem Yhrs input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yal en ->lower<=clock en ->
exists be bo key,(Yey3 start lower ->Yhrr start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YG<=w2n key/\w2n key+27<=w2n bo/\
w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yal en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YJu start en M En)as(initial&head&ordinal&ls&rv&last&Init&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Te.
destruct(YgQg input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdO _ _ _ _ _ Route)as ToInit;pose proof(YaE _ _ _ _ ToInit)as Ti.
destruct(YW1 start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tb.
destruct(YXh input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&Digit&Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
assert(KeepAt:forall key allowed q t,forallb(Qah.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed Yn5=true ->reached YkH b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yak _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(Yn _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached YkH b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yak _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Ynq YkH=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached YkH b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Ynq YkH=true)R));exact BoB. }
assert(ToEnF:reached YkH b Yal en)by exact(Yn _ _ _ _ _ _ ToInit ToEn).

destruct(YgPV input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)
as(st&raw&env&hdr&_&_&_&_&EnvName&RawKey&Floor&KeyEnd&cap&Top&Limit&_).
rewrite Be in EnvName;injection EnvName as<-. unfold Yo in Hp;rewrite Hp in Top;injection Top as<-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret KW.
destruct(Yey6 input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier&Init2&_&_&Words).
assert(earlier=initial)by(exact(Yext start earlier initial M Init2 Init));subst earlier.
 
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w)
by exact(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _))).
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(Yn _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_&_&_&Skey&Jr&Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydj Yn5=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key Ydj Yn5=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")Ydj Yn5=true)R)in N;exact(Jr log N).
Qed.

Theorem Yhrt input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yey3 start lower ->Yhrr start lower ->
reached QG.entry_call start Yal en ->lower<=clock en ->
exists be bo key,memory en(be+n2w 32)%w=Word key/\w2n YG<=w2n key/\w2n key+27<=w2n bo/\
w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yal en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n(be+n2w 32)%w).
Proof.
intros D start U P Ret KW At Cut.
destruct(Yhrs input ctxt s0 k lower en D U P At Cut)as(be&bo&key&W&H).
exists be,bo,key;exact(conj(W Ret KW)H).
Qed.
End Q4B.

Module QcH7.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 Qj9 QdY Ql8 Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm.

Import QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr.



Import QjK Qt6 Qe5 QiS Qzt Qvk.
Import MessageFields Qim.
Import QNk Qll QFo.


Import QV7.


Import QJb QJU QOG Qdk QVA QcP QzH QaD QaG QaK Qqn QEG QEL Qx0 QeX QmG Qc7 Qae0 Q0f Qwj Qdh Qb4 Qx4 QnV.



Import QoI Q5g Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM QDe QP7 Qff QN4 Qym Qkw QqE QJg QbPx QxX QLn QU3 QVo.

Import QbPy Qps QnY Q9R Q9S QMU Q92 QRR QVC Qu5 Qb3t Qb3u.

Import Qcu QeN Qu1 QbCX QR3 Qet QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB QKy QlJ QXS Q0Q Q1a Qacr QQ8 QAt Qzm Qtn Qj8 QUf QCi Qcz QcO QrY QbPz QtZ.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 QAu Qi5 Qsa QbQ3.
Import Qsb BBPc.
Import Qrv QbQ4 QiR Qqk QbQ5 QbQ6 QbQ7 QUM Qlx QCZ QE0 QTj.
Import BBCopy QoC.
Import QeA Qeu QvN.

Import QOQ Q75 QdP QpP Qxw QRM QQz QGX QEz Qoy QkU QP6 Qb5C Q94 QOX QgM QX4 Q5c Q9J Qb5D Qb5E QbDB Qci Q6n Q8R Q5R QzP.



Import QIe Qd1 Qwb QoR QhB QmT Qa0 Qh0 QLZ Qpk QwR Q74 Qrb Qe6 Qcx QAM QmO QcJ QiI QaR Qb5A Q7s Q0K QcR Q5Z Q9o QP1 QoA Qk1 QOz QbAW QbQR Q7T Q7y QAs QdW QbAX Q78 Q9e Qh7 QMu QhT QRb Qqx.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR QC0 QDz Qpt QjB Qrj Qxx Qm0 QyU QBj QpO Qcg Qpe QcX Qd8 Qqg QcD QbK QQ5 Q29 QwB QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QjV.

Import Qcb Qpc QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE QaA QbG Qcl Qbs Qbj QaR Qb9 QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qe2 QOQ Qbp Qhz QkD Q5G Qkr QGX.



Import Qll Qc7 Q9H Qog QD1 Q8f Qx0 QakU QmG QaDM.

Import Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qs8 QsE Qs0 QmZ CoreSites3 QaB QqL Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8 QP6 QbQD.


Import QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QbQc QbQd QFZ QbJ QbQe QbQg QPV QbQh QbQT Qck QaT Qr7 QQe QQI QAR.

Import Qeu QfF QdT.

Import QrV.



Import Q8g QRn Qbh QOt QHJ Q5u Q6J QbLy QbK4 QbQi QbQk QbQl QbQn Q29 QuU QpG Qqc QQa QaJs.


Import QadJ QbL Qjo Qc4 Qps Qy8.

Import QNZ QmT QIe QY6 QlH QqE Qwe Qkw QBF QaMd QbQo QN5 QWN QqA Qci Qzu QHh QwW QtB Qa1 Q0m QaV.

Import Qkh QkS Qmr Qdv Qan QKL QdP QagK Qbq QcR QaqN Quh QhB QaqP QadP QadO QvN QLZ Qa9R QkB.


Import QxW QV9 QdL Qgl QVu QIu QGi QBl QpC QPs QI8 Qwf Qxq.

Import QOe QwB QQ5 QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QvX Qrj Qxx Qm0 QyU QBj QpO Qeo Qpe QcX Qd8 QhE QAs Q93 QDO QS2 QLD Qcp Qas Qkk Qsk Qwk QIg QbM QNf Qcv QiY Qax QjX QfM QcT Qbl Qk8 QSR QWp QbRD QCt QbRE Qcn Qai QBK QyA Qh9 Qde Qaa QbB Qix Qnm Qd1 QlQ Qwb QoR Qdn QbC QbH QmA QaY QaM QDk QaF QEW QaK8 QjW QEX QXJ QfW Quj Qiy Ql9 Qky QNo Qjy QnO Qyn QkN Qd4 QX0 Qk4 QQt QFo Qgp.

Import Q1G Qnc.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a QbK QYn QX3.


Import QBu QbU Qwr Qsg QxS Qb4 Qbm QGE Qvf QaX Qep Qfa Qta Qc0 QBW QBX QFt QGd QjQ Qye QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 QbY QGx QIs QzB Qxi QdG QeZ QaJ Qag Qt7 QqN QaL Qb7 QdO Qbi Qaf QG Qaj Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH QhR QbZ QbF QbI Q2P Q3q QTe Qnu Q4a Qav QYO Q3T QEk QAw QZ4 Qbz Q4l Q2e QYC QLE QTJ QDa Qy0 QLI QaO Qf0 QsJ Q2f QiP.

Import QdH QQC QSo Qmw QdX QwY QUU QU7 QSy QVb QSp QAC QA5 QtM Qi8 Qjv Qqi Qd9 QBk Qbe QoN QgA Qqx QAY Qda QuA Qy3 Q8x QbD Qam Qcx Qh0 QwT Qma Qj6 Qji QcO Qcm QcA Qro Qbn Qdg QW4 QYE QAf Qh7 Qba Qkn QbP Qqm Qcg Qb3 QKE Qrv Qau Qzj QqV QdU Qdt Qaw QfG QgM QaP Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qad QaCn Qae QeX Qlw Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import Qb9s Qb9v Q68 Q1A QbA6 Qib.



Import QPs Qoy Qkf.

Import Qmw Qae6 QSp QAC QSy Qkr QBl Qad4 QGi Qgl QkD QpU QeV QjR.


Import QVx Qd5 QR3.

Import QbCw Qiw QbD7 QbCy QEo QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 QDe QlH QD8 QUX QbDA Qu1 QbDF QbDJ.

Import Qe2 QbDI QqM Q0Z.


Import Qyx Qon QhY Qkd Qx6 QeF QhP Qo2 Qh2 QDW QbDM.


Import QbDN Qjs QbDO.

Import QJs QbHD QbCN QtZ Q6j.

Import Qad5 QqT QRR QDx QAM QdQ QbRF QfA QbRG Qqk QqV QyK Qe8 Qel QaKt Q2y Qa7b.

Import QI8 QjK Qig QIu QaK QdH Qacq Qn5 Qlc Q0y QFZ Qa62 QbZ QiW QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QMT QoU QO1 QadS QDa QEk QoA.

Import QN6 QW4 QDk.

Import QNg QmD Qda Qmr Qkh QkS QNf Qb7 QbAw QbAv QOa Qgu.

Import QlL QoQ QiT Qgp Qkg Qqi QaO Qa6 QbF QBk Qj7 QcA.

Import Qeh QAe Qyl Qdt QkY QaZ.

Import QQN Qwg.

Import Qq7 Ql5 QxO QEW QxI MessageFields.


Import QbDT Qxm QjU Qmi QsJ Q48 Qjt QbDV Qj4 QdG QbBO Qsk QBp Qkl Qk4 QaF.

Import QzA QWH Qyy QAw QVT QRq QkM QbA9 QN4 QHT Q5f QGK Qd4 QdL QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 Qaqc QHS QwY Qqm QtM Qro Qbz.

Import QN2 QU8 Qfb QjZ QfN QwG QiP Qkm QRN QbP QbDW QbEN QoB QLR Qj3 Qk1.




Import QRT Qkw QqE Qwe Qa9c QC2 QlW QjP QbDL QpW QbDK Qog Qa0 Qqx QbB QeN QqG QbEM QWI QbT Qzg.

Import QbEQ QbEP Qiu QjE Qbw Qy3 Qcm Q3k QcZ Qc4 Qpd Qb8 QIg QUL QkN QYE QJN Qb3 QoN QAt Qh7 QFh Qet Qj8 QgF QxX QSN QAf QbDP QgA QbDX QPb QKI QnH Qbe QbDa Q4m QwH QaR QmS QIi Q5m QTS QbDb QSk Qnt QTL QCi Qcz Qnz QE0 QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 QxQ.

Import Qd1 Qb4 QNZ Qps Qjo QhB QaD.

Import QaU Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7 Qa3 QQu Q2t QBX Qa61 Q5L QBW QbY QBu.


Import QbEO QqH Q7S QcK QbI Qbh Q3O Qd8 Qcg Qx7 Qa56 QNd Qa55 Qa53 Qat QaE Qc7 QcV QbS Qqt QQi Qk5 Qbi.

Import QD5 QCd QaER.

Import QbNF Qkb Qpm QyR QQ1 QbES QT3 QJd QbET Qke QVy QbEU QXU QbEV Qsu QbEW Qeb QeT QfK Qgf Qg0 Qi9 QBI QdM Qgj QaG Qqr QpF Qdj QfB Qbo Qfl QvH Qlt Qno Qfj Qb2 Qve Qfk QiB QzI Qdn Qgb Qbf Q0d QLu Qbg QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e QAI QbM QlN QaAE Qgr QS6 QgD QcN QzR.

Import QuD Qcp Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qg6 QM8 Qait Qar QaA Qbj Qcv Qdy Qais QfQ QMI QdF Qgm Qkc Qf7 Qgg.

Import QQl Qcw Qj0 QcB Qdv Qjb Qnd Qh8 QVR QcF Qbs Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QcW Qaq QaI Qfi QlS Qbp.
Import Ast HostMemory.
Import Qb1z Qu4 Qfd QdF QEN QbU Qpa QEa QDq QRZ QS6 QeP QbG QbZ Qadb Qb9 QUT Qfi QpK Qadc QjI QHk QzW Qacx Qte Qacy QuD.




Import QnT Qno QfL QhZ Qcl Qbs QfZ Qeb Qb1 Qgm QiM QgD Qbt.

Import Qaam Qacu.

Import Qoh QPZ Qkc Qdy Qcw Qj0 QgK QFb Qsm QiL QYc QAn Qa8 Qxj QBs Qca Qx1 QgG.

Import QSJ Q7m Q5P QYN QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun Qaz Q1c QMe.

Import QOs Q8I Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 QCJ QlS QP1 QoA Qbb QaA QaW Qmy Qas Qa5 QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK.

Import QcD QaP QaO QgT Qfl QdT Qdd Qbi QcU Qlf QbO QgV Qai QbH QgS QfW Qco QlC Qml Qmm Qi9 Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QhN QfK QfB Qmj QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QDD QDE QDL Qbr Qch QDc Qe6 QDd Qc8 Qa9 Qdi Qdm QaVe QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.


Import QQl QMI QajB Qb9H QVn QwZ Q47 QR1 QsN QPD Qbj QUm QWF.

Import QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix Qb9I Qb9E Qb9J Qnw QZA Qbf QBb QsS Qfo Qxo QzF Qc5 QbL QaB QHj Q2Q Q1w Qfg Qvp QG QacR QaN Qac Qb9L Qb9K QOh QgB Qqd QOd QbT.

Import Qa3 Qdk QaL Qag Qat QaE QbK Qyp Qaj8 Qdo QJ8 QfQ QfM Qsh Qbv QbX Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qad QvE QMm QiO Qft QyH QqZ Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO Qey Qgc QdR Qow QcG Qdx QiY Qgi QR3 QPM Qet Q0Z Qu1 QeN QoN QEk QaR Qbp Qae QbJ Qjd QCd Qel Qng QUX Qh2 Qx6 Qi7 Qaa QlH.

Import Qah Qaqc QHS Qaqd QGQ Qzm Qc4 QbEV QbEW Qke Qyx Qfb QwG QqH Qg7 QQ4 Qcq QFs.

Import Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QLg QeF Qe2 QbCV QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.




Import QTS.

Import QbBx QbBz QbC1 Qh2 QOU QbC0 QbC2 QiR QbC4 QbC5 QbBs QbC6 QlJ Qkf QiV QkW QhP QbC7 QbC8 QbC3 QyK QDx Qpm QbC9 Ql4 QhL QeY QbCA QbCD Qu5 QXd QJg Q4w Q6l QM7 Qff Qel Qnz QbCq QbCF QQO Qx6 QUX QDe QlH QbCI.

Import QkZ QqP QbBo Qnt Q5m Qi7 QbCr QqB QbCs QbCt QbCu QTj.

Import QAt Qcu.


Import Qb9y QYC Qy0 Qgh QbA1 Q68 QzA Qmy QjK Qsx QKD QPe Qb9h Qll QbA2 Q2f.

Import QgO QiX.



Import QbA8 QRG QAw QWH Qpt QEk QDa.

Import QmS.


Import Qmi Qsk QbAB QlL QkT Qu1 QbAO QbAN QbA6 QOK QeX Qmk QgT Qgv Qn8 QiZ Ql6 Qnv Qlw.

Import Qm4 QuW Qej Qw4 QoT QyD.

Import QO0 QKT Quy.

Import Qxy QaCj Qec Q5s QRq Q58 Q5e QaBh QSs Qyy QR4 QRt QSd QSe Qys QLq Qsp QPj QgP QRX QxG QSI QSf QTf QlP QJn QTb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 QHQ Qjx QVG QVH QTE QV2 QWm QWb.

Import QW9 QV3 QW0 QabT QXI Q3h QabZ Qabd Qaba Qib Qdo QbEV QbEW QadB QadC QadD QaAD Q6j Qaqx QtM QgA Qro QbBw QbBb Q7F Qrs QaMi.

Import QbDa QbCU QgF QkM QbCO QUy QDS QwH QbP QIi QuC Qxa QdE QhQ QMU QEo QVC Qeo Qoy Qb49 Qj7 Qo2 Qb4A QPb QPM QoN QN2 QGK Qkm QVx Q1X Qb7X QbEu QQT.




Import Q1W QaZX Qcz.

Import QLE QTJ Qjt QjU QaqR.

Import QbEw QbBO QfN QsJ QbDT QRN QiP Qj4 QU8 QwG Qet Qb3 Qh9 QkA QFh QWI QeN Qzg Q2G Qgo QfD Qg5 QgX.





Import QeK Qek.

Import Qhe QfX Qhg QgW Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg Qhk Qgt QbV QhW QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qfe QeR Qes Qf3 Qgm QiM QFb Qsm QiL.

Import Q8k QYU Q7K Q1c QXy QwP QWF QUm Q8I Q7L Q8N Q8Y Q9c QpC QBz Qmd QiG Qog QqM Qe5 Qx7 Qkl Qq7 QBN Qk4 QkQ Qs3 Qup QCK QC4 QCg Qqa QtD QEr QDF QCq QDB QDw QFS QBc QGB QG2 Qmw QGS QBp QGT.

Import QYd Qadq QajI QajN QVk QajR Q8Z.


Import Q8D QajE.


Import QadX QaMh QadY.


Import QEs Q2H Q5l Qadp Q8j QajX Qiz Qajn QajW.

Import QbF1 QAX.

Import QZA.

Import Qrb QbF2 QbGi QbEP QbGj QbGk QbGn QbGo QbGp QbGg QoU QbGq QbGu QbGx QajV QbGX QbH2 Qus Qjv QkN QbH3 QbH4 QGt.

Import QbH5 QbH6 Qps Qcm Qjo QbHI.

Import QGL QbEt QbEv.

Import QV7.

Import QM8 Qg6 QbEX QPD Qxe Qgw QD8.

Import QVw QbEr.

Import QakH QbEs Qn5 Q0R QqH Qke QIK QIf Qb9a QO5 Qqj Qfv QakQ QoR Qwb Qpd Qfb Qyr QR1 QS6.

Import QadZ QDr Qadj Qadk Qada Q9G QOs QO4 QgL QG8 QVB Qr2 QeI QajT QajU QmG QSK QWc QFs Qj8 Qd8 QbM Qh7 Qqx.


Import Qoe QB1 Qkk QUT QDq QRZ Qacp QaxW QDy QtN QaxV QED QCF QHy Qawe QHZ Qb08 QaxO Qax2.




Import Q0s QaMR QdW QfW Qsu QbHJ QKp QbNG Qjl Qmc Qkd Qor Qa9O Qr4 Qiq.

Import Qw0 QxD QaCz QaCx QaDH QaDK Qxp QaDJ QaDG QbK Qiw Qyi Qp8 Qk2 Qvt Qmg Qa3K Qkh.

Import QacL QDT.

Import QacM QEN.
Import ReachReturning QXn.


Import Qrn QVe Qsz QkE Qadl Qhz QadW QOQ Qe2.

Import QjP QhY QnE QQC QQH.

Import QWE Qgs QvX Qwr.
Import ReachKey QHR QLf QFc QEa QbU.
Import Qql Qu9 QqD QuX QeS QiY QfM QxK QAq Qo9 QAO QaCv Qyp QaMl QaMo QFJ.

Import QaMp Qgl Qxx QwW QeV QaMS QeJ Qf5 QQZ QjE Qk5.


Import QwI QbS QbRJ QSW Qqn QAh.


Import QCJ QaAm Qaco QZe QAR.


Import QbRK QEw QbRI QbRH Qiu QpW Qpa QbB Qa4 QCD Q8H QeF QkB.

Import QbBV QbBY QbBZ QbBX Qd1 QlQ Qcx.

Import Q4m Qmz QbBk QwN QayU QEe.



Import Quq QbRP QbRO QtI BBCall QbRM QbRL QbRQ QbBa QbBy QbBt QbBr QbBn QbBe QbBq QbBW Ql9.


























Import QcC4.




Import Qfh Qdu QdN Qco Qbk Qf2 QfC Qa1 Qfs Qf1 QeB QcT Qey Qd2 Qdp Qc6 Qdm QcE Qfz QeL Qfq Qf6 QdR Qf9 QeD Qg8 Qgi Qg2 QgQ Qgc Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qea QhJ Qb0 Qfx.



Import Q5V Q5O.


Import Qac0.




Import Qc7 Ql5.

Import Qauw Q90 Qfd Qtc QrN Q6H Qayz QazF QazG QazH Qi3 Qan8 QcL Qci Qgy.





Import Q6t Qv2 QQd Qabn Qxz QbO Qe0.

Import Qyh QvT.






Import Qahk Qh8 Qq2 QVW Qac4 QBJ Qabz.

Import Qgr Qad1 Q6i.



Import QCr Qac8 QaiU QaiT QwC QacA QaiV QaiW QaiX QaiY QacV QacU QacX QacZ QaiL QES Qaan.


Import Qkc QfQ Qcs Qf7 Qgg QcB Qj0.

Import QfK Qgf Qg0 Qi9 QBI QdM QpF QfB Qfl QvH Qve QzI QLu Q8e.

Import QIl QPZ QacH.

Import Q7m Q5P QacS.

Import QgD Qno.

Import QOg Qa8 QMe QgG Qac9 Q5q QacC QacE QZX QmA QYB QgV QjW Qde QNo QgS QdT QY8 Qjw Qjn QZl Qi2 QvJ QmW Qzo QfF Q0t Qr6 Qvn Q0e Q5p QnO QaX Q41 QSU QPJ QTh QTk Q15 Qfu.

Import QaZ QgB QO8 Qo0 QdI Qabv Qii QeT Qqr Qlt Q63 Qac5 Qac7 Qsg QxS Qb4 QaJ Qep Qbm Qat QGE QiN QcZ Qta Qbe QFt QGd QjQ Qye QF9 QFR Qgn Qf4 Qd3 Qi8 QGx QIs Qxi QqR.

Import Qcy QwJ QDY QnV QI2 QMH.




Import Qow.




Import Qt1.

Import QNs QNJ.






Import QacB.



Import Qdj Qft QfO Qcq QaS Qb0K Qb0M Q5X QBA QKg Q8W Qun.



Import QaiC QYc Qac3 QacF QSJ Q7J QYN Qajs Qaca Qacb QaiM QacW QacG QaiP Qb0L Q6m QacT QaiN QaiQ Qacc Q8E QcC6 QcC5.



Import Qjy Qcn.






















Import Q8P Q5r.



Import QbC.

Import QdS.



Import Qb5.

Import Qca.



Import QLA Qn4 QpH QpM QF0 Qbo Qu0 Qxj QgK Qx1 QKQ QOf QPd QAI Q7P Q6U.


Import QCb.




Import QaNZ Qb0O QrW QZn.

Import Qc1.

Import QBs QFL.





Import QjY.


Import QIk Qic QKd QNF.


Import Qa9.

Import Qc8 Qdw Qdq Qev QiB.

Import Qb0V Qb0U.


Import Qck QdO QcP QgN QaT Qc5 QcI QcS QlR QbN Qla Qlm Qcv Qb0Y Qb0Z QcC2.

Import QbRR Qjj QbPg QiU Qfa Qb0T Qpx QJ7 QvI QHa QcW QPQ Qb31 QYe.


Import QbPh.

Import QbPk QbPm Qer QcC9 QbI6 QbLT Q6a Qud QbPl QbPj Qac1 Q6k QiD QgM.

Import QuT Qk3 QwO.


Import QcCB QcCA Q8M Qd9 QaqS Qacl QdL Q0x QbAI QXp Qak2 QdK QZL QJJ QaEr Qack QVz QaA7 Q8L QaA5 QaG QhR QjD Qmp QaAB Q0D.

Import QQj Qby QwF Qy9 QbI Qjp QaEu Qjq QaMt Qabu QT1 QWM QaEw QaEx QaEy QaEv QaF3 Qnc QaF6 QaAc Qa5u Qdy QacI QNE QSH QA4 QPK QaYS QacJ Qch QAn QwM QVa QCW QgH QoQ QcA QiT Qkg Qqm Qk1 QaiO QU6 QVF Qda QrR QkS QmD QNg QnX QoF QL9 QN6 QaE.

Import QhE Qb5x Qb9b Qad3 QFG Qcg QFn Qd4 Qb0N Qayn QdH Qgp Qnu Qgu QVi QdG Qdh Qt7 QbY QaAI QV8 QUJ QeZ QaAJ Qach QaRJ Qacg Qj3 Qaci QadV QkG QzB QcC3 Qxk QdX Qid Qbu QAv.



Import Q91 Qv7 QnP QyC Qqv QPY Qce QbX QI7 QOD Qts QbZ Qbn Qau QoA QBD QcJ QiI QIp QbJh Qh4 QgE Qe3 QdQ Qks Qbp QWn QDQ Qg7 Qabt Qeh Qb7 Qdk QaL Qfc Qaj Qai Qcf Qb3E QbJp QEp QbJo QbJr Qb3O Qd0 QgZ Qcw QDn Qaz QS7 QbJs QacD QQE QGY QiW Qrq QAN QI3 QI9 QbJt QXC QbK9 QbHx QbK0 QbK2 QbJy QacN QQv QLw QbJv QbJu QbJx QK0 QtT Qb3F.

Import QXx Qbw QdP QNR QgI QcD QcR.


Import QAz Qcl Qbs QaW QcF QaQ Qbd Qwm Qb1 QoK Qh5 Qe9 QkX.

Import QawA QawC Qaw6 QVl QUi QfP QaEo Qaw5 QfV QbHe QawF QbHg Qwe Qkw Qjs Qtm QUE QbHf QqE QbI1 Qbi Qbg QbI4 Q9x QaV QOj QbNq QbT QazL.

Import Qdn QaY Qba Qa6 Qfk Qav Qhq Qm2 Qoz QoJ QmI Qdi Qhu Qe6 QrA Qdv QE8 QFE QqJ QbF Qao Qak Qe8 Qbq Qdb.
Import Qgj QxU Q0d QMt Qeb QbE QbH QaNb Q5k ProtectedGlobal Qa3.
Import Qbl QbD Qbv Qc0 QzG Qf8 QL8 Qaab QAo QwX QaAA QUx QaP Qbx QaK QjH QE7 QaF QAW QbPn QcC7 QFy QuJ QEg Qky Qi1 Qmb QNU QCk QbKl QbIa QbIb Q1B QbKA QGO Q8S QbIV Qbh QpP Qa2 QbKC QcCC QbIU Qbc Q6c Q6y Qar QcCD QcCF QbKB QMo QBw Qdc QF1 QaU Qnk QZz Qag QQm Qm6 QaB Qhw Qly QjI QbJ1 QOC QAZ Qxw QazN QOX Qw2 QzD QrX QkU QaC Qbt QiH Qb8 Qbz Qap QbA QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QZ QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qbb Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR QbR QawB QwK QaR QaA QCE Q2v QbG QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QaI QlS Qa5 Qato QhZ Qcj Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qaz Qcc Qcr QeQ Qb1 Qar Qe9 Qh5 Qmt Qic Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qje QaC QgO QmQ Qj5 QCE QPU QlS.




Import Qn6 Qb78 Qb77 Qay6 QBf Qec QCX Q8l Qty Qez QkI Qem Qbs QGO Qd2.


Import QbIb QbIZ QbKB Q6y QbIa QbIY QOj Qve Qqr Qlt Qit Qb8L Qih Q3h QV4 Qb9 QSj.


Import Qfi QcW QbKD Qjz.

Import Q6o QbKb QbM9 Qks QhE QbKW QbMD QbME QbMC QbNq QazL QcCE QcCH QbMJ QGR Q0L QcCF.

Import QcCJ Q0n QcCI.


Import Qb8 Qbz Q91 QNR QnK QeH Qh4 QfP Qf8 QAN QUx Qb3B QcR QdW Qb0F QbR Qg7 QI3 QI9 QtT Qb3C Qb3D Qb3E Qb3G QiD QbG Qhu QaN QbEI.
Import QmP ProtectedGlobal Qbv Qbr Qyg QjP.
Import Qa3 QaeU QGY Qsx QLF Qbc Qo0 QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QvF Qbo QgS Qgv QUq Qdu QT2 QVq.

Import QarK Quz QXo Qzz QR6 QRL QA2 Q1d Qn9 Q5H QarP QnQ QarQ Q6u.

Import QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qati Qat5 QatA Qsk Qat9 Qkp QatV Qatm Qatn QdI Qww Qdf Qhv QyQ Qb59 QLv QfH Qb3I QdV QbKA Qcj QbMA QbKX Qd7 QaA Qbd QcF Qbb QaI Qbt QaW Qd5 Qbj QaR QXD QRc QqP QiE QQL Qek Qno Qgb Ql2 QcE Q7D Q8B QHj Qb2 QfL Q73 Q4K Q8C QaNj Qlb QdM QcN Qfj Qdj QaH.

Import QhZ QkZ QaQ QcC.

Import Q9y QbMB QMo QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qmy Q1P Qau QbI3 QbI5 QBw Q9x QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5 QbIS QbIT QbIU Q8S QbIV QcD QgI Qac Qbh QbIW Qqv Qrq QCk Qah Qce Qdz QbU Q0D QbIX QHu Qcp QQm Qdc Q88 QbIv QbIw QbIx QbJ3 QbJY QbJR QbJS QbJU Qft QbJW Qay Qdy Qfo QbJ Qa1 Qbx Qb11 QahE QaY QayJ Qb17 QSr QE4 QbE Qck QaT QzZ QcS QFl QaKg QayG Qb1A QFq Qb1C Qb1D Ql4 Qb1E Qb1F Qb18 Qb19 QbJZ QbJa Qb1G QFO QFw Qb1B QdJ Qjp QdT QayF QBT Qyq Qm6 Qo2 Qkw Qwe QNf QN QT QJ Qaf Qao Qaa Qae QbX Qab QvB QbE7 QaCv Qa2 Quu Qam QbED QXB QbEE Qad QZ Qci QU QY QC0 QDz Qhw Qel Qm3 QA8 QQ QjV Qap QEI Qay8 QbEH QbE0 QaP QaK QbN QgC QdZ Qaw QcU QcH Qdx Qeq QcG QcY QaS Qalc Qax Qbl Q1B QjX Qql QG QcT Qan Qaj Qj2 Qcb Ql3 QfO QdP QhT QpP Qag QaU Qbq QbJN QbJO QbJ4 QbJ5 QAm Qbu QbJc QbJb QbJP QbJQ.

Import QbJF Qyq QbJJ QbJM QbJI QPr QbJB QbJD QbEF QbDx QbDw QbEC QQm Qhw Qcp QZz Qoh Qib Qly QlS Qfi Qb70 Qbt QaH Qax6 Qnk Qbl QhT.

Import QbV Qa9 Qby QcU QbJW QbI0 QUE QMo QbKb QbKa QBw QbIw Qtm QEh QgG QaC QeE Qau Qaz Qca QcG Qa8 Qar QbKg Qx8 Qjp Qdm QeL QbE QaJ Qoo Qalc QcH Qel Qa2 QdZ QOj QtS QbIt QpP QbIu QaD QUw Qp4 QtB QbH Q9x QbIz Qck QaT QGR QbIy Qm6 QbMD QbJ0 QHu QV4 QSj QaI QaA QaW QaQ Qcl Qbs QbG QbMG QcQ QcE Qc8 QdJ Qbk Qs5 QbMI QbMF QbJN Q88 QRx Qci QQL Qb8 Qbz Qjz QF1 QbQ Qas Qdc Qa5 Qdz QfZ Q9y Qbj QtT Qjd QbR Q1P QdI QaN Qyg Qds Qip QfU Qhu QaP QayI QjP QaB QbJ QiS Qb2 QbiN QbEI Q1B QbKW QbKL QbME QcCK QcCL QbIY QRc QaEv Qc6 Qve QaMo Qa7 Qbi QaMl Qva QaMs QiW QaMm QaYP QacP QacO QacN QacQ QeJ Qqd Qbo QgB QGY Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH QbA Qbb QZ QbX Qab Qaj QQv Qrq Q8Q Qbg Qac QNR Qbh Qb3e Qxo Qb0F Qam Qcw Qbq Qgj QxU Qb3f QjH QqR Qcy QwJ Qbw QaU QJ Qaf Qao Qah Qce QaO QdG Qe8 QN QU Qim Qag QcD QT.
Import ProtectedGlobal.
Import Qa0 QcZ Qap QaZ QaK QY QcCM QS7 QbMH QdW Qa3 Qcs Qqe QbN Ql3 QfO Qft QcY QaS Qdx QaM QG QuX QiY QfM Qdy Qcv Qax QcR QaV Qaa Qae Qad QbMJ Q0L.
Import HostMemory.
Import QbCK QbCJ QbCH Qbe Qcm Qr7 Qon Qe8 QqL QbCL Qbq Qd4 QQ9 QsP QIT Qa0 QaP QaG Qgs QfU QaD QbL QaZ Qdt QcK QaB Qa8g QFQ Qip QtG Qa8h Qo0 Qow QcX QQt Qa5o Qa5n Qa3 QzH Qak QaK.

Import Qa8i Qsw QBT QFA Qul QPr Qhq QdI.


Import QbCM QRl Qfo Qdy QbJ QlJ Qr5 QFU Qel QbCG.


Import Qhw.

Import QbK QnG Qgl Qeo Qd8 QUX QJs QyK Qng Qj8 Qb3 Qh2 QbM Qx6 QeF Qi7 QD8 QDe QlH Qgr QaiZ Qr2 Qa9c QuC.

Import Qb3H QiC QbKM QbMC QLv.

Import QVL QbJm Qh4 QfP QfH QcCO QcCN QbJn Qoh QbKb Qn6 QRS QkX Qjz QSj QBw QMo Qjd QaR QJn Qfi QsT QaZs QaZe QHQ QaI QoX Qcp QCJ QlS QWa QaJo Qabg QB1 Qkk Qbj QcCP QeP Qb8 Qbz QiE Q1X QiD Qap.

Import QEU Qsd Qsr Qdf Qez Qe9 QnR QbA Qbb Qbt QcF Qbs QaQ Qcl Qdc Qas Qaq Qaz Qar Qb1 QaH Qac Qje QdV QauA Qhv QbR Qh5 Qs7 QPn QgE Qmt Qa5 QGJ Qau3 QnS Qu3 QavB Q0d QLu Qu0 QEY Qno Qb2 Q2d QSM Qb2J QcN Qb2T Qb2S Qb2R QfZ Qnw Qcj Qd2 QaW Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC.


Import QoK Qbo QbKX QQL Qd7 QNG Qb9 QbMB QbMA QbMI Q9y QbHJ Q25 Qaia QkZ QXD QcCQ QbHL Q7w QgG QcCR QcCS Qeb QXy QdJ Q88 QbIv QbIw QbIx QbJ3 QbKY Qb3e Qxo Qo2 Qyq Qcs QbKZ QrV Qbc.
Import QDs QOV QAV ProtectedGlobal Qe0.
Import QbJX QbJW Qnk QZz Qay QfF QbJ5 QbJc QbI1 QUE Q1B Qa2 Qtm Q9x.


Import Qvn QD4 Qcb QgV QC5 QagR Qko Qj2 QdN QmY QIU QEb QagS QahC.


Import QbMH QGY Qxt QwX QpM QqF Qq2 Qfs Qnd Qjb Qj0 QbMJ QQl QbMK QuX Qwz Qql Q3F QyZ Qex QfE Qa1 QqE Qwe.


Import QiW Qi1 QaYS Qf8 QZ Qy9 Qb7 Qrq QaEx Qkw.

Import QbE QaT Qck Qbv Qsh Qaw QU Qbk QbO QbHh Qagd QC8 QC3 QbI Qeu Q2X Qwn Qa7 QaeI Qyp QDV Qch.


Import QbJd Qkh QVF Qda Qr4 Qdk QiY Qiq QkS QU6 Qnc QaF3 Qe3 QbHx QS7 QbHy Qzs QCL Qzo QcY Qdx.

Import QcU Qeq Qcz QgI QcD Qbg QbX QdP Qbw Qag Qbu QjD Qjp QaCw QrR Qbd QgN QbD QaEp QaEt QAN QY QcG Qby QaL QaYP QT1 QeL Qa9 Qh8 Qt1 QQj QwF Qdn QeK QzI QlK QNQ Qcd QcL Qm1 Qcq QaM QaS Qfz QT Qbl Qab Qan QdE QaWu QCr QaEu QbH QfX QaN QaYT Qax Qb3M QxK Qcw Qah QaMl Qu9 Qau Qaj QaO QQ QQv QcB Qai QaqX Qaf QfW Qao QJ Qaa QN Qad QaU QG Qam Qf7 QaYV QaqY Qae Qgg QbJe QZA QaMm QaMs Qva Qav QbJf.

Import Qap QcCT Qva QbJg QbML Q1e QVL Qb3i QRS QdA QaA QbG Qar Qvn Qbb QaQ Qbd QaW QZ Qaq QaH Qb3F QxU Qih Qck QwF Qdh QdG Q4T QiG.

Import QcCR Qb3j Qc6 Qgj.
Import Qb3O Qcw QdP Qbw Qbg QcD Qac Qbq QaU QgI QQ QG Qaf Qab Qbp Qad QcJ QaR QbR QU QN QT Qaw QS7 Qb3e Qxo QGY QdW Qa3 ProtectedGlobal Qwe QcR.
Import QcCV QcCU QcCW Q8Q QNR QbKh Q8r Qae QAH Qak Qbl QoV QaZ QvU Qax QAO QAm QJ Qaa Qao Qdv Qah QY QaP Qbu Qam QbJ QbX QcCX QcCY Q0L QCd Qhw Qag QaD Qa0 Qp4 Qjd QaV Qm6.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import QcCZ QcCc Qwe QbMC QbHp QcCX Qam Qm6.


Import Qc6 Qgj QpF QfK Qdz QfB Qlt Qdj Qqr QXv QBa Qax QZz QjD Qdh Qag QbX QaU QcCd QcCR Qnw Qve QiE QcCP Qtm QQx Qo2 Qabw Qa2 QnK QeH QfH QcCF Q9y QRc Q8S Q0L QcCE QbIu QbE QcCe QbIV QbIU QNR QaV.

Import QbiN QN5 QBF QjB QRn Qbh Qbi.
Import QbU QQu Qbu ProtectedGlobal Qa3 Qak.
Import QOt Qbo QhE QYU Qo0 Qbc QDO QaH QaK Qa1 QfE Qex Q3F Qcb QyZ Qsw QaO Qb04 Qas Qa5 Qbj Qcp QeP Qbz Qqg QbR QbiO Q6z Qjd QG QT QN QJ Qaf Qaa QQ Qap QkB QbL9 QHJ QcH QbL Qay Qyg Qeu Q7R Q5u Q6J QbLB Qbp Qac QY Qpe QU Qab Qae Qad QZ QbLA.
Import Parameters.

Import QgK QAn QcCf QbLC QfW QcCW QcCV QiC Qb2w QcJ Qb2y QCR QTd QZa Qb3l QVL QiI Qb3m QFr QEP QsI QdA QYg Qeu QB9 QVj Qbp QbKv Qb4F QaxV Qb8O QcCN QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qbj Qbt Qau9 Qxb Q1x Qab Qd5 Qn6 QfH QRc Qb35 Qb34 QlS Qb3I QbJl QRS Qoh QcCP QcCg QbJm Qnw QcCR QcCQ QaZV QcCh QcCd QQ QaH QcN QXl Qaf QfI QT QN QF2 Qbf QU QY QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaZW Qbo QcK QKg QaN QaY QrM QaC QZ QaK QlH QAE Qth QaD Qfd Qgv Qo0 Qaaf Qad QiZ QdI Qaac.

Import QgO Qaag QbD Qaah Qdb QdC QiD Qb8N QeP Qcp QIw QiX QbKu QYR QJ5.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu.
Import Qb3j QdP QgI QcCU Q8Q QNR QaV.
Import list rich_list.
Import Qxu QiA QbD QAO Qwz QqB QcCV QcCW QcCU QcCY.

Import Qm6 QbKY QbHh Qb3e Qxo Qnk Qkw Qo2 QaU Qyq Qcs QaS QbE9 QbKo QbKr QjD QZz QbLD QHJ Q6z Qao Q0D Qtm Q8M Qt1 Qo1 QbE0 QFU Qax Qan QG Qbl Qj2 Qcb Qau Qg1 Qql QjX Qiq Qcz Qai Qav QbH QcG QfM QbLE QbE8 Q2g QaB QT QU QZ QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qam Qay QbX Qae QN Qaip Qa3 QbJ QaP QcCk Qbp QbKs QcCj.

Import QcCl QcCm QcCi Q8S QcCe QdZ QcCE QbIu Qci QcCn QcCo QcCa QcCb QcCc.
Import FunctionalExtensionality PropExtensionality.
Import QcCa.

Import QbPf QbPe QaEz Qdk Q8P Qb0O Qh4 QbI Qfa QwM Q1W QvI QjW QA4 QdQ Qfc QVi QiT QbF QcI QCW QaL QlR QdG Qap Qgp QEj QxE QlK QdE QbPl Qe3 Qj0 QaY7 Qdw Qgt Qev QaNj QrW QaZF QaZI Qak Qbc QV0 QV1 Q2n Qfo QFu Qnu QLF QaNy QaO1 QaD Qa0 QaZ7 QaS2 Qq4 Q4K QMB QaZ8 QaZB QaYa QaYd QaNR QaYN QaYE QaZE Qdn QHj Q1w QLu QeK QaYA QiB Qi2 QaYD QkZ Qf3 Q2G QcCp QMo.

Import QbKf Qs5 QeL Qc8 QcY Qdx QbBl QbBm.

Import QfC QaS QbH QaZG QAx Qby QcU Qdb Qay QbKh QdC QcJ QbLD QbKr QbG QYg Qjz QLv QiC Qb8N QdA QaI QEh QgZ QbMJ.

Import QuT QcCA.

Import QcCD QVj QcN Qd2 Qbp QcCI QAW QiU QcC7 QcCJ Q0n QcCq.

Import QcCu QcDw QcD3 Q1L QcCt QcDx QcDy QZr.

Import QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QaH Qcw QaO QGJ Q26 Q5I Qu2 QSr Q3R QdJ Q33 Qbh Qb2.

Import Q3S Qpl Q5Y Q4V Qmo Qs7 ProtectedGlobal Qa3 QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL Qwl QaG QmY QFz Qka QcP Q66 Q67 QpN Qd6 Q7q QXf Q6x Q28 Q7d Q46 QVR Qfd Q76 QOd QbJ Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD Qb2a Q9d Quw Qb2d Qkd QWP QcDz QcEJ Q8o QSM QeE Qa9 QNy Qb2L QcEM QcEN Qxr QCM QCA Qfe Qb5 Qlz Qb26 Qb27 Qb1x Qb2E Qb2e QQK QcEO.

Import QPn QaC QcEP QoG QcEQ QcER QcET QaR.

Import QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY Qau Qbl QcH Qdq Qrm QmK Qwt QEV Qou QeD Qac QIM QUV QH8 QRF QjP Qbo Qaw Q22 Qc5 QbO QLG QbL QaB.

Import QcEL.

Import Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QcEV QcEU QQS Q27 Qtc QgK Qb1 Qar Qez Qan Qad Qdu Qbv QbR QU Qaj Qaf QeG QPQ QEH Qjd Qb2s Qae QsI QgE QcW QaA Qmb QY QMD QHa QE5 QcEn QcEo QcEp QcEq QiE QiK Qcc Qcr QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qaa QG Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch QeJ Qao QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.

Import Qak Qmo QaZ Qav QkH QPk Qwl Qbx QZm QYb QIM Qa4 QbE QMx Qxr QiK QUV QcEr QcEs Qb2d QbX7 QcEF QcEt QcE8 QcFN Qax Qkd QcFP QcFQ QcF5 QcFa QcFb QcFS Qox QoO Qjd QXf QPn QcFK QcFJ Q8o QSM QeE QjY QcF3.

Import QcFL Qay Qdb QcEV QcEU.


Import Qb2s QcFI QLK QmP QbX0 QcFO QcFf QcFh QcFg.




Import QcER QcFv QcFe QcFd QcFw QcFx Q6V QeQ Qahk QqF QpM QF0 Qa9 Qana QuS Qbr.

Import QbC QbX8 Qb2K Qea Qah Qag QRd QcD QaB Qge Q7I Qgt Qb5 QeD QSz QaY QqU Qpp QxN QL2 QTM Q9A QcFy QcFz QIb.

Import Qlr Qanu Qb1L QCA QZ Qd0 Qb1K Qb1d QFz QIU QmY Qfe Qb1f Qb1k Qb1j Qf0 Qfr Qb1l Q3i Qlz Qbb QaQ QbA Qd2 Qbd Qdw Qev Qac Qdq QaYE Qq4 QPl QaV QmK Qb0d QRF Qou QaZH Qg9 Qd6 QrW Qcc Qcr QY QWP Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QaO QOD Qv7 QQE QDu QcGw QcGx Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QzG Qaw1 QcFZ QdN QSl QHa QRk QIW Qfx QpR QcFr QcFt QcFu QcFc QFP QbXC QSE QpN Qa7 QbX6 QQK QcFM QcF6 QcFR Q28 Qb5y Qc1 QcDz QJ Qaf QG QU QN QT Qcf QQ Qab Qaa Qaj Qau QEH QNy QaN Qka Qgx Qaz QgG Qaq QnS Q0b QrZ QbX9 Qao Qae Qad Qn1 Qam Qai Qan QaF Qb0 QbX5 QcFq Qca QaC Qb1 QaM QPB QbXB QcP Qbk QbV QaT Q46 QcEQ QgE Qas QEU Qcj QoG.
Import List.
Import QpR QmP QMx Qcc QLK QUV QiK QIW Qdw Qfe Qb5 Qfx QgE Q6V QxN Qvb QRF QjY Qc1 QEV QmK Qv9 Qlr Qdb Qxr Qbr Qay Qbo QeD Qauv Qez Qar Qtc QaA QcW Qeb Qno Qac QaH Qav7 Qcw QiL QcF QoK Qd2 Qwm Qcj QfZ Qgm QiM QaO QEY QCQ QbA Qcl Qbt QaW Qbd Qfi Qa5 Qdc Qgj Qf3 Qcr Qoh QaQ Qak Qbs Qbb Qas Qaz Qfj QhZ Qaq Qb2 QEU QbIh Qc6 QaI Qb1 QcFM QSE QcFs Qb5y Qlz QoG QcFt QcEV QcEU QRk QcH4 Qn1 QU Qu2 QRY QNy Qka QaN QaY Qea QCl Qri QbWn QhQ Qav QaXN QbX0 Qhm QN QT QY Q6s QZ QPk Qpl QcFO Q71 Q8y Q2N QcFP QbX6 QcFH QbWy QbWz Q0F Q0b QEH QbWo QbX5 QNK QFN QbWq QbX4 QcFQ Qcz Qax Qa7 QPB QcFF Qc5 Qiq QfM Qbf Qaf Qae QcFb QcFZ QcFS QQS Qjd Qaw1 QoO Qbu QcFe QcFc QcFd.

Import QcH6 Qca QaB QbXC QbWY Qgx Qah QbC Qau QIZ QFP QbWf Qan Qaj QaM Qa9 QaC QbXA QQ Qab Qai QJ QqU Qaa QG Qby Qad Qam Qpp QIb QcFr Qb0 QcH5 Q4B.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque guestAst Yi.

 
Theorem Yhru input ctxt s0 k first en m e u lower bs pl rows n bo arr ws array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yey3 start(lower+1) ->Yhrr start(lower+1) ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall x z r,reached QG.entry_call start Yal x ->evaluate(Yal,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->
caller_path YCZ Yng u Yd9 e ->lower<=clock u ->Yo u array ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->
YjN en bs bo ->YhoV u array.
Proof.
intros D start guard U P Ret KW Init Prior Input At Fresh Path Au Time Hp Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(ToM:reached Yal en(Yde false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as ToE.
pose proof(Yn _ _ _ _ _ _ ToE(cut_path_reaches _ _ _ _ _ Au))as ToU.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Au))as Tu.
destruct(Yhrp input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Prior Input At Fresh Path ltac:(lia)Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows)
as(_&_&be&he&Ke&_&Before&He&HeCap&Loc).
destruct(Ycu _ _ _ U P)as(Up&Spair).
destruct(Yhrt input ctxt s0 k(lower+1)en D Up Spair Ret KW At
ltac:(pose proof(YhoY _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia))
as(env&output0&ben&Word0&BenLo&BenHi&_&Names).
destruct(Names _ _ ToU)as(En&Out&_);destruct(Loc _ _ ToU)as(En0&Out0&_).
rewrite En0 in En;injection En as<-;rewrite Out0 in Out;injection Out as<-.
set(a:=(be+n2w 32)%w)in*.
pose proof(YgQa start e u a he M(Yn _ _ _ _ _ _ At ToE)Au He Before HeCap)as Ku.
destruct(YdKI _ _ start u lower address_allocation_after_record M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ At ToU)Time)
as(output&top&BoU&Htop&_&Limit).
destruct(Loc _ _ ToU)as(BeU&Output&_);rewrite Output in BoU;injection BoU as<-.
unfold Yo in Hp;rewrite Hp in Htop;injection Htop as<-.
exists be,ben;split;[exact BeU|split;[change(memory u a=Word ben);rewrite Ku,Ke;exact Word0|split;[exact BenLo|lia]]].
Qed.

Theorem Yhrv input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
let inv:=YkF bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yey3 start(lower+1) ->Yhrr start(lower+1) ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->88<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(YE bs)+64<=w2n arr+128 ->
(forall pre,reached QG.entry_call start Yal pre ->lower+1<=clock pre ->inv pre ->YjN pre bs bo) ->
forall pre mid e a mv,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
caller_path Ylc Yjz a Yd9 e ->caller_path Ylc Yjz a(Yde false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YSZ e.
Proof.
intros D start guard inv U P RetAt KW Init Body Input Mf Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr Code EnvRows
pre mid e a mv At Ipre Fresh Path TimeE Msg MsgMid TimeA Ha Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tf.
destruct(Yhoa input ctxt s0 k first pre mid e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path TimeE Mf Seed Low Sponge BsBo BoArr Code)
as(Gap&RowsE&Kept&RecipientSeed&tx&ts&Name&Ne&H&Ts&Keep&Keys&Band).
split;[|exact RecipientSeed].
assert(Mid:reached QG.entry_call start(Yde false)mid)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(EnvRows pre At ltac:(pose proof(YhoY _ _ Fresh);lia)Ipre)as GapPre.
refine(YhoX input ctxt s0 k pre e a lower tx ts mv D U P Input At ltac:(lia)Name H
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path))Ne Keys Band Keep Msg TimeA Ha Limit _).
intros u array Ou Hp.
destruct(Ywy _ _ _ _ _ _ _ Msg(proj1 lr_checks))as(other&Early&Tail).
pose proof(YYB _ _ other u _ _ Early Ou)as ->.
exact(Yhru input ctxt s0 k first pre mid e u lower bs pl rows n bo arr ws array
D U P RetAt KW Init Body Input At Fresh Path Ou
ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia)
Hp Mf Seed Low Sponge Bs88 BeforeKey KeyBound BoArr GapPre).
Qed.
End QcH7.

Module QcH8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QjI QT QZ Qant Q1H Qcl Qg6 QQ Qai Qc1 QJ Qbj QN QG QaQ QdS QjY Qad QaW QeP Qct Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Yhrw {F}(start s t:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock s ->evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
(forall bs h,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yo s h ->
sourceBase<=w2n bs/\w2n bs+80<=w2n h/\YcG s bs) ->
Yaw t.
Proof.
intros M B At U P Time Run Prior bs tx BG TG.
destruct(YtI start s t lower M B At U P Time Run)as(base&H&Ts&G&Dom&Byte&Mem).
rewrite TG in Ts;injection Ts as<-;rewrite G in BG.
destruct(Prior bs tx BG H)as(Low&Above&h&r&Hr& (D&Cell) &R&W).
unfold Yo in Hr;rewrite H in Hr;injection Hr as<-.
destruct(YNr start s t M B At Run)as(owner&stop&_&Floor&Tx&Ptr&A&Cap&Rows).
rewrite TG in Tx;injection Tx as<-.
destruct(YeYJ start s t M B At Run)as(owner&Tx&Fl).
rewrite TG in Tx;injection Tx as<-.
split;[exact Fl|split].
- intros spec I.
destruct(Yduw t tx(Yab tx(n2w 72))stop stop tx_rows spec ltac:(lia)
(N.le_refl _) (tx_row_compatible _ I)I Rows)as(q&Sq&Tq&_).
exists stop,q;exact(conj Ptr(conj(proj2 Sq)Tq)).
- exists stop,r;split;[exact Ptr|split;[split;[now rewrite Dom|]|split;[|exact W]]].
+unfold sourceBase in Low;unfold Yj in*;rewrite Mem;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
+apply(Yqr t tx stop r ltac:(lia));apply(Yep s t tx r R Dom Byte).
intros b len x Seg[L End];pose proof(proj1 R)as(Base&Width&Str&Contents).
destruct(YcA s tx _ _ _ _ Contents Base Str b len Seg)as(Lb&_&Roof).
apply Mem;lia.
Qed.
End QcH8.

Module QcH9.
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
Import Qb1 QPn Qar Qka QY Qcc QEH QpN Qan QcH8 QaM Qg6 QaN QQ Qai Qn1 Qc1 QJ QWP QN QG Qad Qam QiK Qct.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import alignment.
Definition Y4u(start pre m e first:state 64 HostMemory.HostMemory)
lower bs pl rows n bo arr ws(cells:word 64->Prop):Prop:=
reached QG.entry_call start Yal pre/\
evaluate(Qc1.fresh_tx_call,pre)=(None,m) /\
caller_path YeB Yd9 e(Yde false)m/\lower<=clock e/\
mapped first/\YbP first bo arr pl rows n bs ws/\Y72 start first bs pl rows n bo arr/\
Yn4 start first bo arr/\w2n YG<=w2n pl/\
(exists c,cells c) /\(forall c,cells c ->w2n c+8<=w2n bs) /\
YkF bo arr pl rows n bs cells pre/\
Yj m bo 24=Yj first bo 24/\
(forall tx log buf,YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGq m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).

Theorem Yhrx start pre m e first lower bs pl rows n bo arr ws cells:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
YcG pre bs ->Yaw m.
Proof.
intros M B U P(At&Fresh&Path&Time&_&_&_&_&Sponge& (c&C) &_& (_&Cats) &_)Link.
assert(Fsite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Cut:lower<=clock pre)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
apply(Yhrw start pre m lower M B Fsite U P Cut Fresh).
intros block h Bg H.
destruct(Cats c C)as((Bg0&_&Pl&_) &_& (hp&log&buf&items&r&Ptr&_&_&_&_&_&_&_&_&Bounds&_) &_).
rewrite Bg0 in Bg;injection Bg as<-.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as(_&_&End).
split;[lia|exact(conj End Link)].
Qed.
End QcH9.

Module QIq.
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
Import Qaw1 QRY QY QU QEH Qjd QaN Qn1 QcW Qa7 QaR QN QNy QmE QcER.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import alignment.
Local Example sender_after_environment:
spine_slot Ylc(strlit "sender")Yd9=true/\
spine_slot Ym0(strlit "sender")Yjz=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma Yhry {F}(m e site:state 64 F):
caller_path YeB Yd9 e(Yde false)m ->
caller_path Ym0 YcS site(Yde false)m ->
FLOOKUP(locals site)(strlit "sender")=FLOOKUP(locals e)(strlit "sender").
Proof.
intros ToE Path.
destruct(Ywy Ylc Ym0 _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(Ywy YeB Ylc _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e0&Env&Tail).
pose proof(YYB _ _ _ _ _ _ Env ToE)as ->.
exact(eq_trans(Yxv _ _ _ _ _ _ After(proj2 sender_after_environment))
(Yxv _ _ _ _ _ _ Tail(proj1 sender_after_environment))).
Qed.

Definition Y32 {F}(site:state 64 F):=
exists bs tx msg fence first key,
FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
Ya site(strlit "m")msg/\Ya site(strlit "sender")key/\
Yj site msg 16=Word key/\YiF site bs tx msg fence first key.

Lemma Yhrz {F}(site:state 64 F)bs tx msg fence first key owns:
YaU site bs tx msg fence first owns ->owns key 24 ->aligned 3 key ->
Ya site(strlit "m")msg ->Ya site(strlit "sender")key ->
Yj site msg 16=Word key ->Y32 site.
Proof.
intros Tables Region Align M Name Cell.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
exists bs,tx,msg,fence,first,key.
refine(conj B(conj T(conj M(conj Name(conj Cell(conj Align _)))))).
exists owns;exact(conj(YBM site bs tx msg fence first owns Tables)Region).
Qed.
End QIq.

Module QcHA.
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
Import QCM Qb5 Qka QRY QcEO QY QU Qb26 Qcc QoG Qau QEH QpN Qjd Qan QZ Qaj QaM QCA QaN QQ QcEV QcEn QQS Qlz QJQ QcEq Qai Qn1 Qaf Qc1 QJ QWP Qa7 Qaa QN Qb2e Qb2U QG Qad Qam QiK QcEo QiE Qb2s QcET QcER QcEQ QHa QcEP Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import alignment.
Import Qct QcH9.
Definition Yhs0 {F}(sc:state 64 F):Prop:=
forall msg key,Ya sc(strlit "m")msg ->Yj sc msg 16=Word key ->aligned 3 key.

Import QIq.
Definition Yhs1(start site:state 64 HostMemory.HostMemory)lower:=
Yhs0 site/\
exists e,reached QG.entry_call start Yd9 e/\
reached Yd9 e YcS site/\lower<=clock e/\
(Yaw e ->Yaw site) /\
Y32 site/\
exists pre m first bs pl rows n bo arr ws cells,
Y4u start pre m e first lower bs pl rows n bo arr ws cells.

Theorem Yhs2 input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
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
(forall msg,Ya site(strlit "m")msg ->YbT site msg 152/\YbT site msg 160) /\
inv site/\ ((forall e,caller_path YeB Yd9 e(Yde false)m ->
lower<=clock e ->YoV e bs bo arr) ->YoV site bs bo arr) /\exists e,caller_path YeB Yd9 e(Yde false)m/\
lower<=clock e/\YeoF e site/\Yj site bo 24=Yj e bo 24/\
(forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,Yui e bs prop ->Yui site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(Yhlo e bs pl rows n bo arr protected/\YSZ e/\Yg5M e bs) ->
Yhlq e lower ->forall c,cells c ->Yhs1 start site lower).

Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YC0 input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Yqe input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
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
enough(R:(forall msg,Ya site(strlit "m")msg ->YbT site msg 152/\YbT site msg 160) /\inv site/\((forall e,caller_path YeB Yd9 e(Yde false)m ->
lower<=clock e ->YoV e bs bo arr) ->YoV site bs bo arr) /\
exists e,caller_path YeB Yd9 e(Yde false)m/\lower<=clock e/\
inv e/\YeoF e site/\YeoE e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&ToE&TimeE&Ie&Data&AtMessage&Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_&_&PlEnd&_) &_);lia|].
intros h H;pose proof(proj2 Ie c C)as(_&_& (eh&log&buf&items&r&He&_&_&_&BL&BH&_) &_).
unfold Yo in H,He;rewrite H in He;injection He as<-.
pose proof(proj1 Ie)as(h0&kb&bs0&tab0&_&_&_&Bound&_);lia.
- assert(Older:forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as<-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(Yhlk e site bs pl rows n bo arr c prop(proj2 Ie c C)_ Data Older R0).
pose proof Catalog as((_&_&EndPl&_) &_);lia. }
intros protected LoProtected HiProtected(GapE&RecipientSeed&InBlock)Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(tx&log&buf&dir&floor&key&storage&J&B&_&BufLo&EndB&Floor&_&SenderQuery&StorageLo&L&Scan&Empty&SenderE&_).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached Yal pre YcS site)
by(eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(YP _ _(proj1 M)_ _ At)as PreCode.
pose proof Data as((fence&h&Fence&Limit) &_);pose proof(proj1 L)as Group.
assert(SB:w2n YG<=w2n bs)by(pose proof Catalog as((_&_&PlEnd&_) &_);lia).
destruct(AtMessage fence Fence RecipientSeed)as(msg&YhmR&Named&WarmTables&Value&Origin).
pose proof Data as(_&_&Dom&Byte&Globals).
destruct(Yhlu e site bs pl rows n bo arr tx log buf msg fence YhmR _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In Yhv];tauto)
ltac:(apply Globals;left;reflexivity)ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)
WarmTables Origin)as(SenderCell&Query&Owned).

destruct(YhmP input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(out&p&q&tx0&log0&buf0&dir0&floor0&key0&_&_&_&Tail&Align&_&Sq&_).
assert(Se:Ya e(strlit "sender")key0)by(unfold Ya;rewrite(Yxv _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
assert(Aligned:aligned 3 key).
{ unfold Ya in SenderE,Se;rewrite SenderE in Se;now injection Se as<-. }
assert(Reserve:Y32 site).
{ refine(Yhrz site bs tx msg fence YhmR key _ Owned _ Aligned Named _ SenderCell).
- right;right;auto.
- unfold Ya;rewrite(Yhry m e site ToE Path);exact SenderE. }
split;[|exists e;split;[exact(Yn _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact TimeE|]]]].
2:{ split.
2:{ split;[exact Reserve|];exists pre,m,first,bs,pl,rows,n,bo,arr,ws,cells.
exact(conj At(conj Fresh(conj ToE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed
(conj Sponge(conj Cells(conj Low(conj Initial(conj Ptr Gap))))))))))))). }
apply(YeoH e site bs pl rows n bo arr tx log _ Group Data).
intros hh x H LowX;apply(Older hh x H);lia. }
intros m0 k0 Nm Cell.
unfold Ya in Nm,Named.
rewrite Named in Nm;injection Nm as<-.
rewrite SenderCell in Cell;now injection Cell as<-. }
assert(InvE:forall e,caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhmO input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbT site msg 152/\YbT site msg 160) /\inv site/\ ((forall e,caller_path YeB Yd9 e(Yde false)m ->
lower<=clock e ->YoV e bs bo arr) ->YoV site bs bo arr) /\
exists e,caller_path YeB Yd9 e(Yde false)m/\ lower<=clock e/\
YeoF e site/\YeoE e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch
(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yae _ _ _ D)
U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhlj e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(YeoD start e a sn s1 mv tab M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End QcHA.

Module QcHB.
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
Import words.
Import asm.
Import alignment.

Import Qb5 Qb0 Qka QU Qcc Qau QEH QpN Qjd Qan QcFx QcHA Qaj QaM Q9A QPB QcFo QaN QQ QcEV QpR Qai Qn1 Qc1 QJ QWP Qa7 QN QG Qaz Qad Qam QiK Qb2s QcER QcEQ QHa Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Theorem Yhs3 input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkF bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbP first bo arr pl rows n bs ws ->Y72 start first bs pl rows n bo arr ->
Yn4 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->Yf3 first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->Yf3 first bo arr pl rows n bs ws u ->Yf3 first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
caller_path Ylc Yjz a Yd9 e ->caller_path Ylc Yjz a(Yde false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YSZ e) ->
(forall pre mid e,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
Yhlo e bs pl rows n bo arr bo/\YSZ e/\Yg5M e bs/\Yhlq e lower) ->
forall sc,reached QG.entry_call start YcS sc ->lower<=clock sc ->
Yhs1 start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yh9b start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yexf start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUO start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(Yhs2 input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk&_&_&e&PathE&TimeE&_&_&_&_&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl).
Qed.
Theorem Yhs4 input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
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
Yhs1 start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(Yhs3 input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(Yhou input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QcHB.

Module QcHC.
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
Import QN QT QJ QQ QG Qab Qa7 Qaa Qdi Qpp QqU Qbi Qb0 QaY QaN Qag Qea QcD.
Import alignment.
Import SourceSemantics.
Import QxN Qlr Qdw Qb5 Qvb QpR Qlz QoG QiK Qou QmK Qv9 QRF QjY Qc1 QEV Qcc Qb0d QbX8 QaM Qai Qbr Qac Qaa Qaf Qad QaB Qbo Qay Qdb.
Import SourceSemantics Parameters.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG QaM Qay Qbo QeD QIb QaV Qbh Qau Qaj Qac Qbr QaN.
Import Parameters SourceSemantics.
Import QbC QxN QbX8 Qb2K Qea Qpp QqU Qb0 QaY QaM Qgx QaD Qaw QcD QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi Qlf QbO Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW QfX Qbg Qag Qbw QAv QdP Qbq Qbu QbX QvF Qft Ql3 QaS QgS QcP QQw Qll QagH QbD QRJ QQD QagI QLm QcX Qak QUp QBL QQf QagK QR0 QaU QagP QagO Qiz QagQ QagU Qby Qagc QT QN QJ Qaf Qao QgN Qa9 QrV Qax Qck Qt1 Qvn Qh8 QcB Qad QG QZ Qaa QQ QdN QU Qbc QaO QgV QC3 QbI QC8 QxK Qai QbH Qyp QfW Qu9 QDV Qwn Qa7 Qav Q64 QaN Qbr Qcz Qab Qeq QaeK QcU QaMl Qagd QEb QagS Q2X QagV QagR QaeI Qeu Qae Qva Qch QbE QzJ.
Import QDs QOV QAV Qbv Qko Qjb Qah ProtectedGlobal QcY QcG Qdx Qe0 Qam.
Import words alignment.
Import QT QN QJ Qax Qck Qzs Qvn Qae Qu9 QD4 QCL Qa1 QyZ Qex QfE Qcb Qan Qad QG QZ QgN Qaa QQ QU QaO QgV QbE QC5 QagR Qj2 Qdx QcY QcG QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby Qah QdI Qbc Qaf.
Import alist.
Import option.

Import QaB QT Qaag QagN QaO QQ Qab QJ Qac Qfd QN Qad Qam Qae QagS QEb Qagd QagU QagO QzU Qagf QEj Qh8 Qa9 Qgx Qdu QLm Qaa Qah QeE Qagg QkH QmJ Qbo Qcz Qav QcG QbV QZ QPl Qagh Qtf QmK Qb2K QbX8 QSE QbXA Qdw Qdq Qev QRd Qaf QcD QTM.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->
exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

 
Lemma Yhs5 {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop):
(forall a b,Yl b=Yl a ->P a ->P b) ->
(forall a u v,Yhow a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path YlG target fin p s ->history_tail_check p=true ->code s=Yi ->
reached root start p s ->clock fin<=clock s/\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn[history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code(reached_child _ _ _ _ _ _ Root(dec_run _ _ _ _ _ _ H0 H1)))as(Time&Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s(set_var k v s)eq_refl Init)].
- cbn[history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left&Tail).
destruct(IHWay Tail(eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root(seq_right_run _ _ _ _ H0)))as(Time&Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+eapply Same;[exact(YB9(fun x:state 64 F=>x)no_reads ltac:(intros f Bad;discriminate Bad)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

 
Theorem Yhs6 input ctxt s0 k b(first initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let J:=fun s=>Yf3 first bo arr pl rows n bs ws s/\YjN s bs bo/\memory s x=memory first x in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->88<=w2n bo ->w2n bs<=w2n bo ->w2n x+8<=w2n bo ->w2n bs+72<=w2n x ->
reached QG.entry_call start YaV b ->Yl first=Yl b ->J first ->
(forall bret,evaluate(Yj2,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached YkH b Yjl h ->evaluate(Ygr,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached QG.entry_call start(Seq Yek Yfp)initial ->lower<=clock initial ->J initial.
Proof.
intros D start J M B U P Low Before XBo XBs R Fm Initial BeaconJ HistJ Site Time.
assert(Same:forall u v,Yl v=Yl u ->J u ->J v).
{ intros u v E(G&Gap&W);split;[exact(Yexe first bo arr pl rows n bs ws u v E G)|split].
- change(YjN(Yl v)bs bo);rewrite E;exact Gap.
- change(memory(Yl v)x=memory first x);rewrite E;exact W. }
destruct(YMP start initial M Site)as(b0&At&Path).
assert(E0:b0=b)by(exact(YfG start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(Ytx _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path YlG(Seq Yek Yfp)initial(Seq Yj2 YoU)b)in Way.
destruct(YxO YlG _ initial b Yj2 YoU eq_refl Way)as(bret&Beacon&NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration YlG _ initial bret(strlit "lasth")One YcvK(Seq YC4 Yjl)eq_refl NextB)as(val&Arg&Valid&More).
destruct(YxO YlG _ initial _ YC4 Yjl eq_refl More)as(h&Hash&History).
change(caller_path YlG(Seq Yek Yfp)initial(Seq Ygr YhJ)h)in History.
destruct(YxO YlG _ initial h Ygr YhJ eq_refl History)as(hret&Run&Tail).
assert(Rb:reached YkH b YoU bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached YkH b Yjl h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached YkH b YhJ hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:Yl h=Yl(set_var(strlit "lasth")val bret)).
{ exact(YB9(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(Same first b(eq_sym Fm)Initial)as Jb.
pose proof(BeaconJ bret Beacon ltac:(lia)Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh Run ltac:(lia)Jh)as Jhret.
refine(proj2(Yhs5 _ b initial _ _ _ J Same _ Tail history_tail_checked(YP _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(Yn _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(Yexo p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as((Mu& [Out Cat] &Word&Rows) &Gap&W).
destruct(YtI start u v lower M B Visit U P ltac:(lia)Run1)as(hf&H&_&_&Dom&Byte&Older).
destruct(YekS u v bs pl rows n bo arr ws hf(Cat ws eq_refl)H Dom Byte Older Rows)as(Eq&Next).
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0&key&owner&tab&_&_&_&_& (N&_) &_);exact N. }
split;[split;[exact(YQ _ _ _ _ Run1 Mu)|split;[split|exact(conj(eq_trans Eq Word)Next)]]|split].
+exact(Ycza start u v lower bo arr(n2w 0)M B Visit U P ltac:(lia)Run1 Low Out).
+intros c C;exact(YeCS start u v lower bo arr pl rows n bs c M B U P ltac:(lia)Visit Run1(Cat c C)).
+exact(proj2(YekR u v bs pl rows n bo arr ws hf _(Cat ws eq_refl)H Dom Byte Older Gap)).
+rewrite(YgQe start u v lower bo x M B U P Visit ltac:(lia)BoU XBo Run1);exact W.
- destruct Old as((Mu& [Out Cat] &Word&Rows) &Gap&W).
pose proof(Cat ws eq_refl)as C;pose proof(proj1(proj1 C))as Bs.
assert(Bo:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0&key&owner&tab&_&_&_&_& (N&_) &_);exact N. }
split;[split;[exact(YQ _ _ _ _ Run1 Mu)|split;[split|split]]|split].
+apply(Yefl u v bo arr(n2w 0));[|exact Mu|exact Run1|exact Out].
intros q Bq;rewrite Bs in Bq;injection Bq as<-;exact Before.
+intros c Wc;exact(YeaN u v bo arr pl rows n bs c Mu Run1(Cat c Wc)).
+exact(eq_trans(YgQd input ctxt s0 k u v lower bo 24 D M B U P Visit ltac:(lia)Bo ltac:(lia)Run1)Word).
+exact(Yexs u v bo arr pl rows n bs ws Mu Run1 C Rows).
+exact(Yexr u v bo arr pl rows n bs ws _ Mu Run1 C Gap).
+rewrite(YgQf input ctxt s0 k u v lower x D M B U P Visit ltac:(lia)
ltac:(intros bs' Hb;rewrite Bs in Hb;injection Hb as<-;exact XBs)Run1);exact W.
Qed.
End QcHC.

Module QLW.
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
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QaB Qge QaY Q7I Qgt Qb5 QeD Qev Qac Qdw Qdq.
Open Scope N_scope.
Local Opaque guestAst Yi.

Example history_call_is_system:exists args,Ygr=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args.
Proof. eexists;reflexivity. Qed.

 
End QLW.

Module QcHD.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw QdS Qc2A Q4U QjY Q2h Qgx QrZ QZ Qc2C Qc2B QiL Qf7 Qgg QbIh Qc6 Qgj Qbo Qay QcU.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import QaYI.


Import QzI Qgb Qfj Qoh QaI QlS Qve Qno.

Import Qc2G.

 
Definition Yhs7 {F}(en:state 64 F)bo owner tab(gb:word 64)(gn:N):=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yan en bs 72(Yx r) /\
Yo en hp/\w2n hp<=w2n Yz/\Ybe en hp r/\Qas.table_stride r=24/\24<=gn/\
forall base bytes,(base=bo/\bytes=72) \/ (base=owner/\bytes=72) \/ (base=tab/\bytes=88) \/ (base=gb/\bytes=gn) ->
88<=w2n base/\w2n base+bytes<=w2n hp/\let ar:=table_arrays_at r in
YnB base bytes(Yx r)(array_keys ar)(array_nodes ar)(array_order ar)(YcZ ar)(Qas.table_stride r).

Theorem Yhs8 {F}(en:state 64 F)bo owner tab gb gn:
Yhs7 en bo owner tab gb gn ->YhRd en bo owner tab.
Proof.
intros(bs&hp&r&Bs&Slot&H&Cap&Ready&Stride&_&Outside).
exists bs,hp,r;repeat(split;[eassumption|]);intros base bytes In;apply Outside;intuition.
Qed.

Theorem Yhs9 {F}(en fin:state 64 F)bo owner tab gb gn val(a:word 64):
mapped en ->Yhs7 en bo owner tab gb gn ->YB gb gn a ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->memory fin a=memory en a.
Proof.
intros M(bs&hp&r&Bs&Slot&H&Cap&Ready&Stride&Wide24&Outside)Cell Mark.
destruct(YoQ en fin bs(Yx r)val(proj1 M)Bs Slot Mark)as(u&z&rv&key&Entry&Exit&Addr&T&K&V&Call).
destruct(Outside gb gn ltac:(intuition))as(Lo&Hi&Apart).
change(memory(Yl fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:Ybe u hp r).
{ destruct Ready as(Low&Width&Wide&Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Yly en u hp hp(Yx r) (Yau r) (Qas.table_stride r)3(table_arrays_at r)Content(N.le_refl _)Width Stride).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cell Seg At;change(memory(Yl u)cell=memory en cell);now rewrite Entry. }
assert(Hu:Yo u hp)by(change(Yo(Yl u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Entry).
rewrite(Ykj u z hp r key(n2w 1)rv Ru Hu Cap Mu T K V Call gb gn a Lo Wide24 Hi Apart Cell).
change(memory(Yl u)a=memory en a);now rewrite Entry.
Qed.
End QcHD.

Module QcHE.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw QdS Qc2A Q4U QjY Q2h Qgx QrZ QZ Qc2C Qc2B QiL Qf7 Qgg QbIh Qc6 Qgj Qbo Qay QcU.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Qc2F QLu.


Import Qc2H.

Import QzI Qgb Qfj Qoh QaI QlS Qve Qno Qc2G Qbj Qio QcHD Qc2I.

 
Definition YhsA {F}(sys:state 64 F)lower bo(gb:word 64)(gn:N):=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->Ya st(strlit "addr")target ->Ysn st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals st) ->
Yo sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->
Ya en(strlit "addr")target ->Yhs7 en bo owner tab gb gn.

Lemma YhsB {F}(sys:state 64 F)lower bo gb gn:
YhsA sys lower bo gb gn ->YhRi sys lower bo.
Proof.
intros Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
right;right;exact(Yhs8 _ _ _ _ _ _(Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key)).
Qed.

 
Definition YhsC {F}(s:state 64 F)cap bo(gb:word 64)(gn:N):=exists bs r,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72(Yx r) /\
88<=w2n bs/\w2n bs+80<=w2n cap/\88<=w2n bo/\
Ybe s cap r/\Qas.table_stride r=24/\
(let ar:=table_arrays_at r in YnB bo 72(Yx r)(array_keys ar)(array_nodes ar)(array_order ar)(YcZ ar)(Qas.table_stride r)) /\
88<=w2n gb/\24<=gn/\w2n gb+gn<=w2n bo/\
let ar:=table_arrays_at r in YnB gb gn(Yx r)(array_keys ar)(array_nodes ar)(array_order ar)(YcZ ar)(Qas.table_stride r).

Theorem YhsD {F}(s en:state 64 F)bo owner tab(stop:word 64)gb gn:
YhsC s owner bo gb gn ->block_prefix_frame s en owner ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->w2n tab+88<=w2n stop ->
YaJ(w2n stop)(globals en) ->Yhs7 en bo owner tab gb gn.
Proof.
intros(bs&r&Bs&Slot&BL&BH&BoL& (Low&Width&Wide&Content) &Stride&Outside&GLo&GW&GHi&GOut)
(G&Dom&Byte&Cells)Old Gap Tab(hp&H&Bound&Cap).
pose proof(YcA s owner(Yx r) (Yau r) (Qas.table_stride r) (table_arrays_at r)Content Low Wide)as Bounds.
assert(R:Ybe en hp r).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Yly s en owner hp(Yx r) (Yau r) (Qas.table_stride r)3(table_arrays_at r)Content ltac:(lia)Width Stride Dom Byte).
intros b n a Seg[L Hi];destruct(Bounds b n Seg)as(Lb&_&End);apply Cells;lia. }
assert(Loaded:Yan en bs 72(Yx r)).
{ destruct Slot as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Cells;[exact Val|rewrite Yq by(pose proof(w2n_lt owner);lia);lia|rewrite Yq by(pose proof(w2n_lt owner);lia);lia]]. }
exists bs,hp,r;split;[now rewrite G|split;[exact Loaded|split;[exact H|split;[exact Cap|split;[exact R|split;[exact Stride|split;[exact GW|]]]]]]].
intros base bytes Region;destruct Region as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat first[exact Outside|exact GOut|split;[lia|]].
all:unfold YnB;repeat split;right;apply N.le_trans with(w2n owner);try lia.
all:apply Bounds;unfold YJQ,YtE;auto 8.
Qed.

Lemma YhsE {F}(sys:state 64 F)lower bo gb gn:
(forall owner,Yo sys owner ->YhsC sys owner bo gb gn) ->
YhsA sys lower bo gb gn.
Proof.
intros Entry st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
apply(YhsD sys en bo owner tab stop gb gn(Entry owner H));try assumption.
- change(block_prefix_frame sys(Yl en)owner);now rewrite Frame.
- exact(proj1(proj2(proj2 Row))).
- change(YaJ(w2n stop)(globals(Yl en)));now rewrite Frame.
Qed.
End QcHE.

Module QcHF.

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

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ Qaa Qac.

Import Qcy.

Import Qam QQ Qab.

Import Qay.

Import QaM.

Import QU.

Import QQ QG Qaf QJ Qac QN QT Qaa.

Import Qah.

Import Qai Qew Qam Qac.



Import QT Qai Qew Qaf QJ Qac QN QG.

Import Qcy QdK QQ Qaj Qab.


Import Base.
Import SourceSemantics.

Import QT QU Qan Qaj QQ Qab Qai Qaf QJ Qaa QN QG Qaz Qam.

Import Parameters.
Import extra.

Import Qac.

Import Qew Qcy QdK.

Import Qaa Qah Qau.



Import Qer.

Import Qah QJ Qaf Qaa QG Qac QN QT Qai Qcy.

Import Qac.


Import QG Qaf QJ Qaa QN QT QQ.


Import QG QJ Qaf QN QT Qaa Qah.



Import list.

Import Qah QG QJ Qaf QN QT Qaa.



Import QeC.


Import QdK.


Import QG QT QN QQ QJ Qaf Qaa Qac QaB Qay Qam QU.


Import Qab.







Import Qai.

Import QdK QkN Qcy Qaj Qau QaM.


Import QkN QdK QG Qai Qaj Qau QQ QT QN.

Import QT QN QU QJ Qac.

Import QQ Qah Qaa.



Import Qam Qab Qaf.










Import Qai QG Qaf Qau Qaj.


Import Qcy QkN Qcn.





Import QaM.




Import Qwo QeC QbPv.

Import QdK Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import Qxl QvQ Qew Qcy QwL QkN Qis QjC QjJ QG Qnh QjS QeA Qb5 Qcn Qau Qaj QQ QT QN QJ.


Import Qer Qaa.


Import QdK QG QQ QT QN QJ Qau Qaj QU Qaa Qac Qai Qaf Qah.


Import QeC.

Import Relations.

Import Qai QaM QU Qaa Qab Qwo.

Import Qcy.
Import panSem.

Import Qac.

Import lemmas.

Import QT QN QU QQ.
Import asm.









Import alignment.




Import QJ Qay.

Import Qac.


Import Qaa Qaf Qab.


Import Qah.

Import Qab.

Import Qah.






Import Qai.

Import QT QN.

Import QU QQ.


Import Qay QJ.

Import Qam.


Import Qaf Qab Qaa Qaj QG QJ.



Import Qah.





Import Qac.










Import QkN.



Import QkN.
Import finite_map alist.
Import QN QT QJ Qaf QU.






Import QG.




Import Qam.


Import QQ.





Import Qaa.

Import Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qnh QG QT QQ QJ.

Import Qb0 QN.





Import Qam.


Import QJ.






Import Qcy.



Import QN QT QJ Qaf QU Qay.

Import Qaa QaM.

Import QN QU.

Import QQ QT.


Import QJ.

Import Qay.

Import alist.
Import panProps.
















Import Qan QG Qaj Qau.


Import QaM.

Import Qaa Qah.

Import QaM.

Import Qaf.

Import Qai.


Import QT QN QU Qay.







Import QQ.


Import QN QT QJ Qaf.



Import QG Qdw Qb5.




Import QT QU Qay QN QQ.





Import Qac.



Import QJ Qaa.


Import Qai.



Import QkN.






























Import QJ Qaf QN QT QQ Qah QeA Qaa.


Import Qab QN QT Qac Qaa QG QQ QJ.

Import Qab Qaa Qaf.

Import QU QN QT QJ Qaf Qab QQ Qah Qac.


Import Qah QJ.

Import Qaa.

Import QT QN QU QJ Qac.


Import Qah Qam QaB.

Import Qaa.

Import Qah.



Import Qab.







Import QQ QN QT QJ QU Qab Qaa.

Import QQ QN QT QJ QU Qab Qaa Qac Qah Qay.




Import QT QN QU.

Import QJ Qac.

Import QQ Qah Qaa.


Import Qam Qab Qaf.








Import QaB.

Import QG.



Import Qan.

Import Qaj QaM Qa9.


Import Qai.


Import Qay.





Import Qau.


Import Qaz.

Import Qca.




Import Qdb.






Import Qb0 Qb5.

Import Qdw Qdq Qev.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qa9.












Import ZArith.











Import Classical.


Import QN QQ QJ QU.


Import Qan.

Import Qay.


Import QN.

Import Qay Qac.


Import Qab.

Import Qac.




Import Qah.

Import Qa9 Qah QQ QaB.
























Import QQ.



Import Qaf.



Import Qah.


Import QT QN QU Qay Qam QQ Qah.







Import Qam QaB Qah.



Import QU QJ QQ QT QN Qaa Qab Qah.













Import Qah.


Import Qcn Qaj Qau Qai.








Import QG QJ Qaf Qab QQ QN QT QU Qac Qaj Qah Qaa.

Import Qai.



Import Qay Qac QJ QN QG QT Qaf.



Import QT QN Qaa QJ.



Import Qaf.

Import QQ.




Import QaM Qai.

Import Qan QJ.

Import Qah Qac QJ Qaf QG QQ QN QT Qaa Qam QU Qab.











Import QQ QN QT QJ QU Qab Qaa.

Import Qay.

Import Qac.

Import Qaj Qcn QkN QG.

Import Qau.


Import Qcn.

Import QG Qai QJ Qaf Qaa Qaj Qau Qac QQ Qab QN QT QaM QU Qah.


Import QkN.


Import QQ.





Import QQ.

Import QT QN QU QQ.

Import Qac.




Import QN QT QU Qac.

Import QJ QQ.




Import QJ QQ.



Import QQ.

Import Qac.


Import Qay Qaf QG Qaj Qam.

Import Qah.

Import Qcy.

















Import Qam.






Import Qau.


Import QT QN QU Qac.







Import QQ.

Import QJ.


Import Qay.


Import QU Qay QN QT QQ.


Import QQ Qac.

Import Qab.
Import SourceAllocation.























Import QQ Qay.

Import Qab Qaa.

Import Qac.




Import QaB.















Import Qam QU QJ QT QN QQ Qac Qaa.


Import QfA.


Import Qay.






Import Qah.


Import Qac.



Import Qac.





Import QkN.




Import QaM.



Import QT QQ QN QJ QU.





Import Qay.




Import QaM.


Import QN QT QJ Qah Qaa QQ Qab.

Import QQ.

Import QkN.








Import QQ.

Import QkN.








Import QaB.



Import QkN Qai QG Qaa Qaj QQ.


Import QaM.






Import QkN.







Import Qaz.








Import Qac.




Import Qac.



Import Qah.




















Import QaB.



Import QT QQ.

Import QN QJ.










Import QN QT QJ QG QQ Qac QU.



Import QaB.

Import Qah.



Import Qam Qaf Qab.





Import Qaz.















Import Qah Qau Qan Qaj QaM QQ Qai Qaf QJ QN QG.


Import QT Qah Qa9 Qaf QJ QN QG.



Import Qaz.


Import Qai.

Import QN QT QJ Qaf Qah QU.

Import Qa9 QG Qay Qam QQ.

Import Qaa Qdb QG.

Import Qab Qaj QG.



Import Qau QU Qan.

Import Qab Qam.

Import Qan.



Import Qan.


Import QaM.

Import QaB.

Import Qay.

Import Qah.

Import Qb0.

Import Qb5.



Import Qdw Qdq Qev Qac.

Import Qaz.

Import Qca.






Import Ast HostMemory.

Import QaB QT QU Qau Qan Qaj QQ Qab Qac QJ Qaa QN QG Qam.









Import QT QU QQ Qac QN.


Import QaB QT QU QQ Qab QJ Qac QN.
















Import Qca.




Import Qaz.








Import QN QT.





Import QN QT QU QQ.

Import QJ Qaf Qai QG.


Import Qaa.

Import Qac.















Import QaB Qah.




Import Qab.

Import Qa9 Qan Qab.















Import QN QT QQ QU Qam.

Import QaB.

Import Qah.


Import Qaf QG Qau QJ QQ Qac.

Import QJ Qac QU.

Import QN QT.


Import QT QQ QN.


Import QN QJ Qaf.

Import Qah.

Import QaM.


Import Qaa.

Import Qan.

Import Qam.








Import Qab Qaa.


Import Qah.






Import Qau Qaj.
















Import QN QT QU QQ.



Import QJ Qaf Qab.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn Qnh.

Import QjS QeA Qb5.






Import Qaj Qau QQ.








Import QT QN QJ QU QQ.







Import Qaz.












Import QN QT QU.

Import Qay QQ.




Import QT QU QQ Qab Qac QJ QN.










Import QU QN QT.

Import QQ QJ.

Import QQ Qah.





Import QT QU QN QQ.

Import Qay QN QT.









Import Qac.


























Import Qaj Qau Qah.





Import QQ QG QN QT Qaj Qau QJ.

Import Qab Qaa Qac Qam QU Qah Qaf.







Import Qab.



Import Qaa Qai Qau Qcn.




Import QdK.


Import QkN Qcy.




Import Qai QN QT.

Import QJ Qaf Qah.

Import QU Qa9.

Import QG Qay QQ Qam Qaa.

Import Qdb.

Import Qab Qaj.

Import Qau Qan.



Import QaM.

Import QaB.

Import Qb0 Qb5.


Import Qdw Qdq Qev Qac Qaz Qca.









































Import Qaf Qaa.






Import Qau.

Import QkN.











Import Qac.




Import Qaj QG.

Import Qan Qai.









Import QaB.





Import Qaz.







Import Qah.






Import QN.

Import QJ.

Import QJ QN.



Import Qaa.







Import QN QT QQ.


Import Qai Qau.

Import QN QJ Qaf.


Import QN QT QJ.

Import Qac.


Import QU.


Import Qab.







Import QJ.


Import QQ.



Import QN QT QJ Qaf.

Import QU.


Import QN QQ QJ QG Qaa Qaf.

Import QT QU.

Import Qay Qam.



Import QJ.







Import Qac.


Import QN QQ.













Import Qau Qaj.


Import Qac QN QT QJ Qaf QG Qam.


Import QaM Qaf QJ QN QG.

Import Qjj QbRP QbRO QtI.


Import QN QT QJ QU.

Import QG QQ.

Import Qab Qaj.

Import Qan.












Import Qcn.



Import Qah QaM Qaf.





Import QG Qaj QQ Qab QT QN Qay Qac Qcn QJ Qau QaB.

Import Qer QdK.



Import Qaz.

Import QN QT QJ Qaf Qah QU.

Import Qa9 QG Qay Qam QQ.

Import Qaa Qdb.

Import Qab Qaj.

Import Qau Qan.






Import Qb0.















Import Qcc.












Import Qca.




Import Qab.











































































Import Qcy.





































Import QG QQ.

Import QN QT QJ QG.

Import QU.

Import Qaj QQ Qab Qcn.


Import QN QJ QG.


Import Qaf.


















Import Qaa.


Import QN QT QJ Qaf Qah QU.

Import QG QQ.

Import Qaa.

Import Qab Qaj.


Import Qau Qan QaM.

Import Qb5 Qdw Qdq Qac.

Import Qca.


























Import Qdq QaM.










Import QN QT QJ Qaf Qah QU.

Import Qa9 QG QQ Qab.

Import Qan Qdw Qdq Qev.


Import Qcc.




Import QN QT QJ Qaf QG Qam.

Import Qaf QU.



Import QaM.

Import QG.


Import QaM.


Import Qjj.

Import Qah Qai QJ Qaf QG QQ QN QT Qab Qaj QU.

Import Qau.

Import Qaa QaM.




Import QaM.



Import Qaa Qer.

Import Qau.





Import QwO.

Import Qac Qaa QU Qah QJ Qaf Qab QQ QG QN QT Qam.




Import QU Qah QJ Qaf Qab QQ QG QN QT Qam.

Import Qaj Qau Qaa QaM Qai.

Import QdK QJ Qau.





Import Qaa.

Import Qaj Qau.







Import Qai.


Import QaM QaB Qaa.





Import Qah QN QQ QG Qaa QJ QU.



Import QQ QU Qac QJ QN QT Qay.


Import QQ.


Import Qac.





Import Qay.

Import QN QT Qah.




Import Qau Qaa Qac QJ Qaf QG QQ QN QT Qab QU Qaj Qai Qah.



Import Qan Qaz Qam.



Import Qab QQ QG Qaf QJ Qaa.

Import QN QT Qam.



Import QQ QG QJ Qaf Qaa Qac Qab QU QT QN Qah.




Import Qah Qac.




Import QaB.








Import QQ.


Import Qah.

Import Qab.

Import QG QJ Qaf QQ Qab QT QN Qay Qdb.

Import Qaa QU Qam Qah.


Import Qah.


Import Qah.






Import QU QaB QQ QJ QN QT.

Import QN QT QQ Qac QJ QaB QU.







Import Qka QT Qah QU Qcc Qan QaM QQ Qab QJ Qaa QN Qam QiK Qay.

Import Qay Qac.








Import Qah QQ QG QN QT QJ Qaf QU Qab Qaa.




Import QJ Qaa Qac QQ QG QN QT QU.











Import pan_commonProps.

Import Qaz Qcc Qan.



Import QU Qaa QQ QN QT Qaf QJ.










Import QU.





Import QG Qah Qam QJ.












Import Qaa Qab Qam Qah.



Import Q0n.

Import Qah.







Import QJ.

Import Qab.

Import Qah QG QU Qac QQ Qaj Qaf.

Import QN QT Qam QaB Qaa QJ.


Import QQ Qay.

Import QaB.






Import QJ Qac.






Import Qaa Qah.










Import Qah.












Import Qan.











Import QG Qaa Qaf QJ QU QQ QN QT Qab Qau Qaj.

Import Qay.


Import Qac.

Import Qah.



Import Qan.


Import QG QJ Qaf QN QT Qay QU Qab Qam.

Import QQ QG.

Import Qaa.







Import QN QT QJ Qaf Qaa Qab QQ QG Qam QU.

Import QQ.


Import QG Qan Qaj.





Import QU QaB QQ QJ QN QT.

Import Qac QN QJ Qaf.


Import QaM Qab Qaa QJ.

Import QN QT QJ QQ.

Import QN QT Qah Qa9 QQ Qaf QJ Qaa QG.

Import Qau Qaj Qaz Qca QQ.

Import QU.

Import QaB.


Import QU QJ Qaf.

Import Qam.

Import QT QQ Qab QN Qac.


Import Qaa QG.






Import QT QU QJ QQ QG Qaf Qab.


Import QN QT QJ Qaf QQ Qam Qab Qaa Qac Qah QU Qaj.




Import QG QaB.








Import QJ QQ QU Qab Qaj QN QT.

Import Qac Qah QaM Qam.



Import Qcy QJ Qaf QN Qah.

Import QN QU.

Import QT.





Import QaM QG Qaa.

Import HostMemory.

Import Qaf.


Import QT QN QU.

Import QaB QQ.

Import Qay.




Import QN.

Import Qam.


Import Qan.


Import Qay.


Import Qay Qam.


Import Qab Qaa.



















Import Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qaz Qac QU Qab.




Import QT.
























Import QT QN QJ Qaf Qa9 QG Qaa QQ QU.

Import Qah Qam.

Import Qay.

Import Qan.

Import QT QN QJ Qaf QG QQ Qaa QU.


Import Qan.

Import Qah.












Import Qam.

Import Qai.

Import Qaj Qau.

Import Qah Qaa Qab.


Import QT QN QJ Qaf QG QQ Qaa QU.


Import QJ.



Import QN QJ Qaf Qaa QaM.







Import Qaf Qah.




Import Qam Qa9 Qab.

Import Qah.

Import QaM Qai Qah QQ QG QJ Qaf QN QT Qab Qaa Qaj Qau Qan.




Import Qah Qau Qaj QQ Qai Qaf QJ Qaa QN QG Qam.







Import Qab QQ QJ Qaf Qaa QU QN QT Qam.


Import QN QU QJ QT.



Import Qac Qaa QJ QQ QG Qaf Qab QU QN QT Qam Qah.






Import QJ Qaa Qah Qam.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qam.



Import QJ Qaa.














Import Qay QJ.



Import Qac.


Import QG QT QN QJ Qaf Qaa QQ QU Qay.


Import Qac QU Qab.
Import Parameters.




Import QJ.



Import Qab Qac.








Import QG Qac Qab.

Import Qah.






Import QU QQ QJ Qac QN.


Import QQ Qaf QT QN QU.

Import QJ QG Qaa Qac Qay.

Import Qdb Qam QaB.







Import Qdb.





Import Qah Qam QaB.




Import list rich_list.

Import QJ QN QT QU.







Import Qan.

Import QT.

Import Qaa Qam.


Import QU.

Import QT QN QJ Qan QG Qaa QQ.

Import Qau.

Import Qai.


Import QaB QT QU QQ Qab Qac Qaf QJ Qaa Qam Qay QN.








Import FunctionalExtensionality PropExtensionality.


Import Qau.


Import QG QT QN QJ Qaf Qab QQ Qaj Qau Qai QU.





Import Qdw Qb5 Qev Qdq Qac.

Import Qca Qaz.



Import QN QT Qaa.

Import QN QT QU QaB QQ.


Import Qay QaB QJ QU.

Import Qam QG QJ Qaf Qay Qdb Qab.


Import Qaz Qca.






Import Qca Qa9 Qah QG Qaf QJ QQ QT QN Qaa Qaz Qau Qaj.

Import Qaz.

Import QT Qah Qa9 QQ Qaf QJ Qaa QN QG Qdb Qam Qay.





Import Q0n.

Import Q0n.


Import QU Qac.


Import Q0n.




Import QcDy QZr.


Import Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qaz Qac QU Qab.

Import Qau QT.

Import QaM.

Import Qam.

Import Qka.

Import QiK QpN.



Import QeA QaB.



Import QWP Qcc.

Import Qah Qa9 QiK.

Import Qca.

Import Qdq Qb5.









Import Qca.


Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qaf Qai QaM Qam Qdq Qb0 Qcc.

Import Qac.

Import QiK QaB.

Import Qcc Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaB.







Import Qcc Qan QG QJ Qaa QaM Qai QU QN QT QQ Qaj Qaf Qab.









Import QiK Qcc.

Import QT QN QJ Qb0 Qab QQ Qai Qam Qaa QG.

Import QaM Qah.



Import Qam.


Import QN QT QU QQ Qab QG QJ Qam Qay.

Import Qb0.

Import Qaa Qac QaM.

Import Qai QiK Qcc.

Import Q9A QpR.



Import QpR Qb0 QPB Qay.





Import QpR QPB Qb0 Qcc.

Import Qah Qa9.



Import Qam Qcc QaB Qay Qdb Qai.





Import QpR QPB Qb0.

Import QIb QWP.



Import QcFo.

Import QSE.




Import Qcc QG Qdw Qb5 Qdq Qca Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz.

Import Qlr.



Import Qah QqU Qb0 QG QQ QN QT QJ QaM Qai Qab Qaa.

Import Qdw Qdq Qev Qaf.

Import QaB.

Import Qb5.

Import Qlr QqU.

Import Q9A.

Import Qdw Q9A QcFy QcFz QIb.


Import Qlr QaM Qv9.


Import Qcc QWP.


Import Qdw Qev Qac.

Import Qdq QaM Qai.


Import Qcc QWP QpN QIW Qug Qv9.





Import QFP.


Import QIW Qug Qv9.


Import Qca Qaz.


Import QcFo.

Import QFP.

Import QSE QIW QpR.

Import QpR QFP QSE QpN QJ Qaf QG QU QN QT QQ Qab Qaa Qaj Qau Qka Qaz Qam Qai Qan Qb0 Qca.

Import QaM QPB.

Import List.

Import QpR Qcc QJ Qaf QG QQ Qab Qaa Qai Qam Qb0 Qac QiK.

Import QIW Qdw Qb5 Qaz Qv9 QN QT.

Import QqU Qv9 Qlr Qdb QG QaM Qay.

Import Qaz QU Qac QN QT QJ Qaf QQ QG.

Import QaB.

Import QT QU QJ QQ Qaj Qab.

Import Qaz.


Import QSE.



Import QG QJ Qaa QU Qam Qka Qan QaM Qai QQ QN QT Qau Qaj Qab.


Import QaM QPB Qb0.

Import Qaf.



Import QcH6 Qca.

Import QIb Qau Qaj.


Import Qah QaM.



Import Qa9 Qah Qaa Qca.

Import QSE QFP.

Import QaB QbWY Qah Qau QIZ QFP Qan Qaj QaM Qa9 QQ Qab Qai QJ QqU Qaa QG Qam.

Import QIb.

Import Qb0.

Import Q4B.

Import QN QT QJ QQ QG Qab Qaa QqU Qb0.

Import Qlr Qdw Qb5 QpR QiK Qv9 Qcc QaM Qai Qac Qaa Qaf QaB Qay Qdb.




Import Qab Qam.









Import Qab.


Import QT QN QJ Qaf Qan QG Qaa QQ QU.

Import Qah.


Import Qam.

Import Qab.


Import Qa9 Qah Qaf.

Import QaB QT QQ Qab Qaf QJ Qac QN Qam.


Import Qa9 Qaa Qah.





Import QSE.

Import Qcn Qam.

Import Qb0 Qab QU.


Import Qay.

Import QqU Qah.


Import Qb0.

Import QaB.

Import Qb0 QaM.


Import Qcn.


Import QN QT Qaf QJ QG Qa9.



Import Qai QQ Qab QaM QU.

Import Qah.

Import Qaa QaB.

Import Qay.

Import QqU.

Import QN QT QJ Qaf QG QQ Qam Qay Qcn.

Import QaB Qb0 Qaa QU Qaj Qau Qan QT QN.

Import QaB.


Import QT QN QaB QQ.


Import QJ Qah Qam Qay.

Import QG Qam.

Import Qaf.

Import Qa9 Qaa QJ Qaf QG QT QN QU.


Import Qan Qaj.

Import Qca Qah Qa9.

Import QcH7 Q4B QbWY QIZ.

Import QcHC.

Import Qdw Qdq Qev Qcn Qai.












Import Qay.












Import Qam Qv9 Qdb Qac.

Import Qdq Qdw Qb5 QU QaB Qac Qai Qaj Qab Qaa QG QQ QN QT Qaf QJ.

Import Qcc Qau.

Import Qay.






Import QSE.

Import QJ.

Import Qay.

Import QpR.


Import QLW Qdq Qay Qdw QaM Qb5 QTl.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Lemma YZy {F}(u v:state 64 F)args:
panSem.code u=Yi ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
exists ls rv z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
v=set_locals(locals u)z/\
reached(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u body(set_locals ls(dec_clock u)) /\
Yyv args u(set_locals ls(dec_clock u)).
Proof.
intros Code Run.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code Fn Look)as Eq;subst pc.
exists ls,rv,mid;split;[exact Body|split;[reflexivity|split]].
- eapply reached_child;[apply reached_root|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Run)]].
- exists vs,body,ls,rt;split;[exact Args|split;[exact Look|reflexivity]].
Qed.

 



 



 
End QcHF.

Module QcHG.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw QdS Qc2A Q4U QjY Q2h Qgx QrZ QZ Qc2C Qc2B QiL Qf7 Qgg QbIh Qc6 Qgj Qbo Qay QcU.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import QLu.





Import Qoh QaI QlS Qve Qbj Qio QcHD Qc2I.

Import QcHE Qc2H Qc2C Qgg Qf7 Qc2F QcB QaYI QzI Qgb Qfj Qno Qc2G.

 
Theorem YhsF input ctxt s0 k sys result fin lower bo off target ret owner tab stop(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals result) ->
Ysn result owner tab stop ->Yd7X sys result fin target ret ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->w2n x+8<=w2n bo ->
exists ready last,reached body sys Yla ready/\evaluate(Yla,ready)=(Some(panSem.Return ret),last) /\
Yl fin=Yl last/\clock fin=clock last/\memory ready(bo+n2w off)%w=memory result(bo+n2w off)%w/\memory ready x=memory result x.
Proof.
intros D start Sys U P Time Run Name Small Old Gap(hp&H&Bound&Cap)Row
(lookup&codefin&cv&At&Code&Key&Done&Keep)XBuf XBo.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Sys)as C.
assert(G:FLOOKUP(globals lookup)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Ynq body=true)At));exact Name).
pose proof(YaO _ _ _ _ At)as End;rewrite Run,Code in End;cbn[snd]in End.
destruct(YhRZ _ start sys lookup lower bo(proj2(proj2 lookup_workspace_sites))M(Yae _ _ _ D)U P Sys At ltac:(pose proof(evaluate_clock _ _ _ _ Code);lia)G)
as(_&Front&buf&nib&Klo&Nlo&Live).
destruct(Keep hp H Cap)as(next&New&Sizes&Ts&Dom&_&Cells).
pose proof(proj1(proj2(proj2 Row)))as Fit.
assert(Look:Ysn lookup owner tab stop).
{ apply(YcaO result lookup owner tab stop Row Ts Dom);unfold Yj.
- apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros n Sm;apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply Yq;pose proof(w2n_lt hp);lia).
pose proof(YhRc lookup codefin next owner tab stop buf cv a(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)
New(proj2 Sizes)Look ltac:(lia)Gap ltac:(lia) (proj1(Live _ _(reached_root _ _)))ltac:(lia)ltac:(lia)ltac:(lia)Code)as W.
pose proof(XBuf _ _ _ At(proj1(Live _ _(reached_root _ _))))as XB.
pose proof(YhRc lookup codefin next owner tab stop buf cv x(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)
New(proj2 Sizes)Look ltac:(lia)Gap ltac:(lia) (proj1(Live _ _(reached_root _ _)))ltac:(lia)ltac:(lia)ltac:(lia)Code)as WX.
destruct Done as(ready&finish&Visit&Eq&Tail&Frame&Clock);exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- change(memory(Yl ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a);rewrite W;apply Cells;lia.
- change(memory(Yl ready)x=memory result x);rewrite Eq;change(memory codefin x=memory result x);rewrite WX;apply Cells;lia.
Qed.

Theorem YhsG input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals st) ->
Ysn st owner tab stop ->Ya st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->
Ya en(strlit "addr")target ->Yhs7 en bo owner tab gb gn) ->
YB gb gn x ->w2n x+8<=w2n bo ->w2n YG<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaH=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
memory last x=memory st x.
Proof.
intros D start Sys At U P Time Name Old Gap Credit Row Addr Run Own XGap XBo XSp XNib.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Ms.
destruct(Yph _ st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)
as[Eq|(en&fin&before&done_&val&MarkAt&Entry&Key&Mark&Next&_&ReadAt&Read&Exit)].
- change(memory(Yl last)x=memory st x);now rewrite Eq.
- pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof(Yhs9 en fin bo owner tab gb gn val x Me(Own en MarkAt Entry Key)XGap Mark)as W.
assert(Ce:YaJ(w2n stop)(globals en))by(change(YaJ(w2n stop)(globals(Yl en)));now rewrite Entry).
pose proof(Ycvv(w2n stop)_(proj2 mark_heap_checks)en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:YaJ(w2n stop)(globals before))by(change(YaJ(w2n stop)(globals(Yl before)));now rewrite Next).
destruct Cb as(hp&H&Bound&Cap).
pose proof(Qaa.Yn _ _ _ _ _ _ At ReadAt)as Here.
pose proof(YaO _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")Ynq body=true)Here));exact Name).
destruct(YhRZ after_block_read start sys before lower bo(proj1(proj2 lookup_workspace_sites))M(Yae _ _ _ D)U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia)G)
as(_&Front&buf&nib&Klo&Nlo&Live).
pose proof(XNib _ _ _ Here(proj1(proj2(Live _ _(reached_root _ _)))))as XN.
pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib x lower rv D(Qaa.Yn _ _ _ _ _ _ Sys Here)H Cap ltac:(lia)
(proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)U P Read ltac:(lia))as Witness.
change(memory(Yl last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x).
rewrite(YjQ before done_ x rv(YP _ _(proj1 Ms)_ _ ReadAt)Witness Read).
change(memory(Yl before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite W.
change(memory(Yl en)x=memory st x);now rewrite Entry.
Qed.

Theorem YhsH input ctxt s0 k sys fin lower bo off ret gb gn(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->YhsA sys lower bo gb gn ->
YB gb gn x ->88<=w2n x ->w2n x+8<=w2n bo ->w2n YG<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaH=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->
exists ready last,reached body sys Yla ready/\evaluate(Yla,ready)=(Some(panSem.Return ret),last) /\
Yl fin=Yl last/\clock fin=clock last/\memory ready(bo+n2w off)%w=memory sys(bo+n2w off)%w/\memory ready x=memory sys x.
Proof.
intros D start Sys U P Time Run Name Small OwnG XGap X88 XBo XSp XNib XBuf.
pose proof(YhsB sys lower bo gb gn OwnG)as Own.
destruct(YhRX input ctxt s0 k sys fin lower bo off ret D Sys U P Time Run Name Small)
as(st&last&rv&target&At&Read&Cut&Addr&Fresh& (owner&tab&stop&Row&Old&Gap&Credit&Base&Prefix) &result&Exit&Carry).
destruct(YhRh input ctxt s0 k sys st last lower bo off target owner tab stop rv D Sys At U P ltac:(rewrite Run;exact Time)Name Small Old Gap Credit Row Addr Read
(Own st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix))as(Rlast&Word).
pose proof(YhsG input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn x D Sys At U P ltac:(rewrite Run;exact Time)Name Old Gap Credit Row Addr Read
(OwnG st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix)XGap XBo XSp XNib)as WordX.
assert(PreX:memory st x=memory sys x)by(apply(proj2(proj2(proj2 Prefix)));lia).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR guestAst _ s0 D)]).
pose proof(Yho block_lookup_tail st last(w2n stop)rv(YP _ _(YP _ _(proj1 M)_ _ Sys)_ _ At)eq_refl eq_refl eq_refl Credit Read)as Limit.
assert(R:Ysn result owner tab stop)by(change(Ysn(Yl result)owner tab stop);now rewrite Exit).
assert(Cr:YaJ(w2n stop)(globals result))by(change(YaJ(w2n stop)(globals(Yl result)));now rewrite Exit).
destruct(YhsF input ctxt s0 k sys result fin lower bo off target ret owner tab stop x D Sys U P Time Run Name Small Old Gap Cr R Carry XBuf XBo)
as(ready&finish&Visit&Tail&Frame&Clock&End&EndX).
exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- rewrite End;change(memory(Yl result)(bo+n2w off)%w=memory sys(bo+n2w off)%w);rewrite Exit;exact(eq_trans Word Fresh).
- rewrite EndX;change(memory(Yl result)x=memory sys x);rewrite Exit;exact(eq_trans WordX PreX).
Qed.
End QcHG.

Module QcHH.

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

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ QaL QaF Qaa Qac.

Import Qcy.

Import Qam QQ Qab.


Import QaM.

Import QU.

Import QaF QQ QG Qaf QJ Qac QN QT Qaa.

Import Qah.

Import Qai Qew Qam Qac.



Import QT Qai Qew Qaf QJ Qac QN QG.

Import Qcy QdK QQ Qaj Qab.


Import Base.
Import SourceSemantics.

Import QT QU Qan Qaj QQ Qab Qai Qaf QJ Qaa QN QG Qaz Qby Qam.

Import QaF.
Import Parameters.
Import extra.

Import Qac.

Import Qew Qcy QdK.

Import Qaa Qah QaF Qau.



Import Qer.

Import Qah QJ Qaf Qaa QG Qac QN QT Qai Qcy.

Import Qac.


Import QG Qaf QJ Qaa QaF QN QT QQ.


Import QG QJ Qaf QN QT Qaa Qah.



Import list.

Import Qah QG QJ Qaf QN QT Qaa.



Import QeC.


Import QdK.


Import QG QT QN QQ QaF QaL QJ Qaf Qaa Qac QaB Qam QU.


Import Qab.

Import QaI.






Import Qai.

Import QdK QkN Qcy Qaj Qau QaM.


Import QkN QdK QG Qai Qaj Qau QQ QT QN.

Import QT QN QU QaF QaL QJ Qac.

Import QQ Qah Qad Qaa.



Import Qam Qab Qaf.










Import Qai QG Qaf Qau Qaj.


Import Qcy QkN Qcn.





Import QaM.




Import Qwo QeC QbPv.

Import QdK Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import Qxl QvQ Qew Qcy QwL QkN Qis QjC QjJ QG Qnh QjS QeA Qb5 Qcn Qau Qaj QQ QT QN QJ.


Import Qer Qaa.


Import QdK QG QQ QT QN QJ Qau Qaj QU Qaa Qac Qai QaL Qaf Qah.

Import QaF QaL.

Import QeC.

Import Relations.

Import Qai QaM QU QaF Qaa Qab QaL Qwo.

Import Qcy.
Import panSem.

Import Qac.

Import lemmas.

Import QT QN QU QQ.
Import asm.









Import alignment.




Import QJ.

Import Qac.

Import QaF.

Import Qaa Qaf Qab.


Import Qah.

Import Qab.

Import Qah.






Import Qai.

Import QT QN.

Import QU QQ.


Import QJ.

Import Qam.


Import Qaf Qab Qaa Qaj QG QJ.


Import Qad.

Import Qah Qas.





Import Qac.










Import QkN.



Import QkN.
Import finite_map alist.
Import QN QT QJ Qaf QU.






Import QG.




Import Qam.


Import QQ.





Import Qaa.

Import Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qnh QG QT QQ QJ.

Import Qb0 QN.





Import Qam.


Import QJ.






Import Qcy.



Import QN QT QJ Qaf QU.

Import Qaa QaM.

Import QN QU.

Import QQ QT.


Import QJ.


Import alist.
Import panProps.
















Import Qan QG Qaj Qau.


Import QaM.

Import Qaa Qah.

Import QaM.

Import Qaf.

Import Qai.


Import QT QN QU.







Import QQ.


Import QN QT QJ Qaf.



Import QG Qdw Qb5.


Import QaL.


Import QT QU QN QQ.





Import Qac.



Import QJ Qaa.


Import Qai.



Import QkN.









Import Qad.





















Import QaF QJ Qaf QN QT QQ Qah QeA Qaa.


Import Qab QN QT Qac Qaa QG QQ QJ.

Import Qab Qaa Qaf.

Import QaF QU QN QT QJ Qaf Qab QQ Qah Qad Qac.


Import Qah QJ.

Import Qaa.

Import QT QN QU QaF QaL QJ Qac.


Import Qah Qam QaB.

Import Qaa.

Import Qah.


Import Qad.

Import Qab.







Import QaF QQ Qad QN QT QJ QU Qab Qaa.

Import QaF QQ Qad QN QT QJ QU Qab Qaa Qac Qah.




Import QT QN QU.

Import QaF QaL QJ Qac.

Import QQ Qah Qad Qaa.


Import Qam Qab Qaf.








Import QaB.

Import QG.



Import Qan.

Import Qaj QaM Qa9.

Import QcB.

Import Qai.

Import QaI.






Import Qau.


Import Qbs Qaz.

Import Qca Qby.


Import Qbt Qaq.

Import Qbd Qas.







Import Qb0 Qb5.

Import Qcr Qdw Qdq Qev Qf3.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qa9.

Import Qjb.











Import ZArith.










Import Qad.

Import Classical.


Import QN QQ QJ QU QaI.

Import Qbd.

Import Qby Qan.


Import Qbd Qby.

Import QN Qby.

Import Qas Qaq Qac.


Import Qab.

Import Qac.

Import Qas Qbs QaI.



Import Qah QaI.

Import Qa9 Qah QQ QaB.

Import Qbt.

Import Qaq.








Import Qbt.














Import QQ.

Import Qad.


Import Qaf.



Import Qah.


Import QT QN QU QaF Qam QQ Qah.







Import Qam QaB Qah.



Import QU QaF QJ QQ QT QN Qaa Qab Qah.













Import Qah.


Import Qcn Qaj Qau Qai.





Import Qad.



Import QG QJ Qaf Qab QQ QN QT QU Qac QaF Qaj Qah Qaa QaL.

Import QaF Qai.



Import Qac QJ QN QG QT Qaf.



Import QT QN Qaa QJ.



Import Qaf.

Import QQ.




Import QaM Qai.

Import Qan QJ.

Import Qah Qac QJ Qaf QG QQ QN QT Qaa Qam QU Qab.



Import QaF.








Import QaF QQ Qad QN QT QJ QU Qab Qaa.

Import Qas.

Import Qac.

Import QaL Qaj Qcn QkN QG.

Import Qad Qau.


Import Qcn.

Import QG Qai QJ Qaf Qaa Qaj Qau Qac QQ Qab QN QT QaL QaM QU QaF Qah.


Import QkN.


Import QQ.





Import QQ.

Import QT QN QU QQ.

Import Qac.




Import QN QT QU Qac.

Import QJ QQ.




Import QJ QQ.



Import QQ.

Import Qac.


Import QaL Qaf QG Qaj Qam.

Import Qah.

Import Qcy.






Import Qad.











Import Qam.






Import Qau.


Import QT QN QU Qac.







Import QQ.

Import QJ.




Import Qad QU Qaq QN QT QQ.


Import QQ Qac.

Import Qab.
Import SourceAllocation.




Import Qaq.









Import Qaq Qad.

Import QaF.




Import Qbd QaI.





Import QQ.

Import Qab Qaa.

Import Qac.




Import QaB.





Import QaF.










Import Qam QU QJ QT QN QQ Qac Qaa.


Import QfA.








Import Qah.


Import Qac.



Import Qac.



Import Qad.


Import QkN.




Import QaM.



Import QT QQ QN QaF QJ QU.









Import QaM.


Import QN QT QJ Qah QaF Qaa QQ Qab.

Import QQ.

Import QkN QaF.



Import Qad.





Import QQ Qaq Qad.

Import QkN.

Import Qaq.







Import QaB.



Import QkN Qai QG Qaa Qaj QQ.


Import QaM.






Import QkN.







Import Qaz.








Import Qac.




Import Qac.



Import Qah.




















Import QaB.



Import QT QQ.

Import QN QJ.










Import QN QT QJ QG QQ Qad Qac QU Qaq.



Import QaB.

Import Qah.


Import Qaq.

Import Qam Qaf Qab.





Import Qaz.

Import Qbs.


Import QaI.

Import Qas Qbt.






Import Qbd.




Import Qbd Qbs QaI Qaq Qas Qad Qbt.

Import Qah Qau Qan Qaj QaM QQ QcB Qai Qaf QJ QaI QN QG Qad Qaq.

Import QT Qah Qa9 QcB Qaf QJ Qjb QN QG.


Import Qbd.

Import Qbs Qaz.


Import Qai.

Import QN QT QJ Qaf Qah QU Qby.

Import Qa9 QG Qam QQ.

Import Qaa QG Qad.

Import Qab Qaj Qbd QG.



Import Qau QU Qan.

Import Qab Qam.

Import Qan.



Import Qan.


Import QaM.

Import QaB.


Import Qah.

Import Qb0.

Import Qb5.



Import Qcr Qdw Qdq Qev Qac.

Import Qaz.

Import Qas Qca Qf3.


Import Qbt.



Import Qaq QaI.

Import Ast HostMemory.

Import QaB QT QU Qau Qan Qaj QQ Qab Qac QJ Qaa QaI QN QG Qad Qam.


Import Qas Qaq QaF.

Import Qbd Qbt QaI.





Import Qbd.

Import Qbd QT QU QQ Qac QaI QN Qaq Qas Qad Qbt.


Import QaB QT QU QQ Qab QJ Qac QaI QN.


Import Qaq.

Import Qbs.

Import Qbt.


Import Qbt.



Import QaI.




Import QcB.



Import Qca.




Import QaI Qaz.








Import QN QT Qbd QaI Qas Qaq Qad.





Import QN QT QU QQ Qad.

Import QJ Qaf Qai QG.


Import Qaa Qad.

Import Qac.








Import Qaq.







Import QaB Qah.


Import Qbd.


Import Qab.

Import Qa9 Qan Qab.




Import Qjb QcB.






Import Qaq.

Import QaI.




Import QN QT Qad QQ QU Qam.

Import QaB.

Import Qah.


Import Qaf QG Qau QJ QQ Qac.

Import QJ Qac QU.

Import QN QT.

Import QaL.

Import QT QQ QN.


Import QN QJ Qaf.

Import Qah.

Import QaM.


Import Qaa Qad.

Import Qan.

Import Qam.








Import Qab Qaa.


Import Qah.






Import Qau Qaj.
















Import QN QT QU QQ QaF.



Import QJ Qaf Qab.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn Qnh.

Import QjS QeA Qb5.






Import Qaj Qau QQ.








Import QT QN QJ QU QaF QQ.






Import Qaq.

Import Qaq Qbt QaI Qaz.


Import Qaq.







Import Qad.



Import QN QT QU.

Import QQ.

Import Qad QaI Qas.


Import Qaq.

Import QT QU Qcr QQ Qab Qbs Qac QJ QaI QN Qaq Qad.

Import Qbd Qbt.


Import Qaq QaI.


Import Qad.




Import Qad.

Import QU QN QT.

Import QQ QJ.

Import QQ Qah.




Import Qad.

Import QT QU QN QQ.

Import Qad QN QT.









Import Qac.




Import Qaq.






Import Qas QaI.







Import Qaq.









Import Qaj Qau Qah.





Import QQ QG QN QT Qaj Qau QJ Qad.

Import Qab Qaa Qac Qam QU Qah QaF Qaf Qas.


Import Qaq.





Import Qab.



Import Qaa Qai Qau Qcn.




Import QdK.


Import QkN Qcy.



Import Qbs Qcr Qf3.

Import Qai QN QT.

Import QJ Qaf Qah.

Import QU Qby Qa9.

Import QG QQ Qam Qaa.

Import Qad.

Import Qab Qaj Qbd.

Import Qau Qan.



Import QaM.

Import QaB.

Import Qb0 Qb5.

Import Qcr.

Import Qdw Qdq Qev Qac Qaz Qas Qca.

Import Qf3 Qaq.

Import Qbs Qbt.

Import QcB.



Import QaI.
































Import QaL.



Import Qaf Qaa.






Import Qau.

Import QkN.



Import QaF.








Import Qbd Qac QaI Qaq Qas Qad Qbt.




Import Qaj QG.

Import Qan Qai.








Import Qas Qaq QaF.

Import QaB.





Import Qaz.







Import QaI Qah.






Import QN.

Import QJ.

Import QJ QN.



Import Qaa.







Import QN QT QQ.


Import Qai Qau.

Import QN QJ Qaf.


Import QN QT QJ.

Import Qac.


Import QU.


Import Qab.

Import QaI.

Import Qaq QaI.



Import QaF.


Import QJ.


Import QQ.



Import QN QT QJ Qaf.

Import QU.


Import QN QQ QJ QG Qaa Qad Qaf.

Import QT QU.

Import Qam.



Import QJ.







Import Qac.


Import QN QQ.

Import Qbs.


Import QaI Qad.

Import Qaq.




Import QaF.




Import Qau Qaj.


Import Qac QN QT QJ Qaf QaL QG Qam.


Import QaM QaL Qaf QJ QN QG.

Import Qjj QbRP QbRO QtI.

Import QaL QN QT QJ QU.

Import QG QQ.

Import Qab Qaj.

Import Qan.












Import Qcn.



Import Qah QaM Qaf.

Import Qad.


Import QaF.


Import QG Qaj QQ Qab QaL QT QN Qac Qcn QJ Qau QaB.

Import Qer QdK.



Import QaL Qaz.

Import QN QT QJ Qaf Qah QU Qby.

Import Qa9 QG Qam QQ.

Import Qaa Qad.

Import Qab Qaj Qbd.

Import Qau Qan.






Import Qb0.


Import Qaq.










Import QaF.



Import Qcc.












Import Qca.




Import Qab QaF.








Import Qbs.


Import Qbs.


Import Qas Qad.



Import QaI.



Import QaF.


Import Qbs.

Import Qbs Qaq.



Import QcB.

















Import Qas Qbt.






Import QaL.



Import QaF.

























Import Qcy.





































Import QG QQ.

Import QN QT QJ QaL QG.

Import QU.

Import Qaj QQ Qab Qcn.


Import QN QJ QaL QG.


Import Qaf.


















Import Qaa.


Import QN QT QJ Qaf Qah QU.

Import QG QQ.

Import Qaa Qad.

Import Qab Qaj Qbd.


Import Qau Qan QaM.

Import Qb5 Qdw Qdq Qac.

Import Qas Qca.


Import Qbs.
























Import Qdq QaM.





Import Qbs.



Import Qbs.


Import QN QT QJ Qaf Qah QU.

Import Qa9 QG QQ Qab.

Import Qan Qdw Qdq Qev.


Import Qcc.




Import QN QT QJ Qaf QaL QG Qam.

Import Qaf QU.



Import QaM.

Import QG.


Import QaM.


Import Qjj.

Import QaL Qah Qai QJ Qaf QG QQ QN QT Qab Qad Qaj QU.

Import Qau.

Import Qaa QaM.



Import Qas QaI.

Import QaM QaF.



Import Qaa Qer.

Import Qau.


Import QaI.



Import QwO.

Import QaF Qac Qaa QU Qah QJ Qaf Qab QQ QG QN QT Qam.

Import Qad QfP Qaq.

Import QaF.


Import QU Qah QJ Qaf Qab QQ QG QN QT Qam.

Import QaF Qaj Qau Qaa QaM Qai.

Import QaL QdK QJ Qau.





Import Qaa.

Import Qby Qaj Qau.


Import QaF.





Import Qai.


Import QaM QaB Qaa.

Import Qad QaF.




Import Qah QN QQ QG Qaa QJ QU.



Import QaI QQ Qas Qad QU Qac QJ QN QT QaF.


Import QQ.


Import Qac.






Import QN QT Qah.




Import Qau QaI QfP Qaq Qad QaF Qaa Qac QJ Qaf QG QQ QN QT Qab QaL QU Qaj Qai Qah.



Import Qan Qaz QaF Qam.



Import Qab QQ QG Qaf QJ Qaa.

Import QN QT Qam.



Import Qas Qaq Qad Qbs Qbt Qbd QQ QG QJ Qaf Qaa Qac Qab QU QT QN Qah.


Import QaI.

Import QfP.

Import Qah Qac.




Import QaB.








Import QQ.


Import Qah.

Import Qab.

Import QG QJ Qaf QQ Qab QT QN.

Import Qaa QU Qam Qah.

Import QaF.

Import Qah.


Import Qah.

Import Qas Qaq.

Import Qad.




Import Qas Qaq QU QaB Qad QQ QJ QN QT.

Import QN QT Qad QQ Qac QJ Qas Qaq QaB QU.



Import QaI.

Import Qaq Qas Qad.

Import Qbt.


Import Qka QT Qah QU Qcc Qan QaM QQ Qab QJ Qaa QN Qaq Qas Qad Qam QiK.

Import QaI Qas Qac Qaq.



Import QaI.





Import Qas Qaq Qah QQ QG QN QT QJ Qaf QU Qad Qab Qaa.

Import QaI.



Import Qas QaI Qaq Qad QJ Qaa Qac QQ QG QN QT QU.











Import pan_commonProps.

Import Qaz Qcc Qcr Qan.

Import Qas Qbs Qnl Qaq Qad.

Import QaI.

Import Qbt QU Qaa QQ QN QT Qaf QJ.

Import Qbd Qbt.









Import QaI Qbt Qad Qaq Qas QU.

Import Qbs.

Import Qbd.



Import QG Qah Qam QJ Qas.


Import Qbd.


Import Qas.

Import QaI.





Import QaI.


Import Qaa Qab Qam Qah.



Import Q0n.

Import Qah.



Import QfP Qaq Qad.




Import QJ.

Import Qab.

Import Qah QG QU Qac QQ Qaj Qaf.

Import QN QT Qam QaB Qad Qaa QJ.


Import QQ Qad.

Import QaB.






Import QJ Qac.






Import Qaa Qah.

Import Qaq.









Import Qah.








Import Qbd Qaq Qas QaI Qad Qbt.




Import Qan.








Import Qas.

Import Qas.


Import Qad QG Qaa Qaf QJ QU QQ QN QT Qab Qau Qaj.


Import Qas Qaq.

Import Qac.

Import Qah.



Import Qan.


Import QG QJ Qaf QN QT QU Qab Qam.

Import QQ QG.

Import Qaa.







Import QN QT QJ Qaf Qaa Qab QQ QG Qam Qad QU.

Import QQ.


Import QG Qan Qaj.





Import Qas Qaq QU QaB Qad QQ QJ QN QT.

Import QaI Qac QN QJ Qaf.

Import Qbt.

Import QaM Qab Qaa QJ.

Import QN QT QJ QQ.

Import QN QT Qah Qa9 QQ Qaf QJ Qaa QG Qby Qad.

Import Qau Qaj Qaz Qca QQ Qaq Qas.

Import QU.

Import QaB.


Import QU QJ Qaf.

Import Qam.

Import QT QQ Qab QN Qac Qaq.


Import Qaa QG Qad.


Import QaI Qaq Qas Qbs.



Import Qas Qaq Qad.

Import QT QU QJ QQ QG Qaf Qab.


Import QN QT QJ Qaf QQ Qam Qab Qaa Qac Qad Qah QU Qaj.




Import QG QaB Qaq.








Import QJ QQ QfP Qaq Qad QU Qab Qaj QN QT.

Import Qac Qah QaM Qam.



Import Qcy QJ Qaf QN Qah.

Import QN QU.

Import QT.





Import QaM QG Qaa Qad.

Import HostMemory.

Import Qad Qaf.


Import QT QN QU.

Import QaB QQ.





Import QN.

Import Qam.


Import Qan.




Import Qam.


Import Qab Qaa.

Import QaI.








Import Qaq Qas.

Import QfP.

Import Qbt.




Import QaI Qas.




Import QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbt Qbs Qbd Qas Qaq Qaz Qac QU Qab.




Import QT.
























Import QT QN QJ Qaf Qa9 QcB Qad QG Qaa QQ QU.

Import Qjb Qah Qam.


Import Qan.

Import QT QN QJ Qaf QG QQ Qaa Qad QU.


Import Qan.

Import Qah.






Import QcB Qjb.

Import QcB.

Import QcB.




Import Qam.

Import Qai.

Import QaL Qaj Qad Qau.

Import Qah Qaa Qab.


Import QT QN QJ Qaf QG QQ Qaa Qad QU.


Import QJ.



Import QN QJ Qaf Qaa QaM.







Import Qaf Qah.

Import Qbd.



Import Qam Qby QaL Qa9 QcB Qab.

Import Qah.

Import QcB QaM Qai Qah QQ QG QJ Qaf QN QT Qab Qaa Qaj Qau Qad Qan.

Import QcB.



Import Qah Qau Qaj QQ QcB Qai Qaf QJ Qaa QN Qad QG Qam.







Import Qab QQ Qbd QJ Qaf Qaa QU QN QT Qad Qaq Qam.


Import QN QU QJ QT.



Import Qac Qaa QJ QQ QG Qaf Qab Qad QU QN QT Qam Qah.






Import QJ Qaa Qah Qam.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qam.



Import Qad QJ Qaa.














Import Qad QJ.

Import Qas.


Import Qac.


Import QG QT QN QJ Qaf Qaa QQ QU.


Import Qac QU Qab Qad.
Import Parameters.




Import QJ.



Import Qab Qac.







Import QaI.

Import Qbt QG Qac Qab.

Import Qah.






Import QU QQ QJ Qac QN Qad.


Import QQ Qaf QT QN QU.

Import QJ QG Qaa Qac.

Import Qam QaB.




Import Qad.








Import Qah Qam QaB.




Import list rich_list.

Import QJ QN QT QU.







Import Qan.

Import QT.

Import Qaa Qam.


Import QU.

Import QT QN QJ Qan QG Qaa QQ.

Import Qau.

Import Qai.


Import QaB QT QU QQ Qab Qac Qaf QJ Qaa Qad Qam QN.








Import FunctionalExtensionality PropExtensionality.


Import Qau.


Import QG QT QN QJ Qaf Qab QQ Qaj Qau Qai QU QaL.





Import Qdw Qb5 Qev Qdq Qac.

Import Qca Qaz.

Import Qf3.


Import QN QT Qaa.

Import QN QT QU QaB QQ.

Import Qad.

Import QaB QJ QU.

Import Qam QG QJ Qaf Qab.


Import Qaz Qca.



Import Qcr Qf3 Qbs.



Import Qca Qa9 Qah QG Qaf QJ QQ QT QN Qaa Qaz Qby Qau Qaj QaI.

Import Qbd Qaz.

Import QT Qah Qa9 QQ Qaf QJ Qaa QN QG Qby Qad Qam.

Import QaI.




Import Q0n.

Import Q0n.


Import Qbt Qas Qad QU Qac.


Import Q0n.




Import QcDy QZr.


Import QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbt Qbs Qbd Qas Qaq Qaz Qac QU Qab.

Import Qau QT.

Import QaM.

Import Qam.

Import Qka.

Import QiK QpN.



Import QeA QaB.



Import QWP Qcc.

Import Qah Qa9 QiK.

Import Qca.

Import Qdq Qb5 Qlz.









Import Qca.


Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qaf Qai QaM Qam Qdq Qb0 Qcc Qad.

Import Qac.

Import QiK QaB.

Import Qcc Qam QG QN QT QJ Qaf QQ Qab Qaa Qai Qad QaB.







Import Qcc Qan Qad QG QJ Qaa QaM Qai QU QN QT QQ Qaj Qaf Qab.








Import QiK Qcc Qcr.

Import QT QN QJ Qb0 Qab QQ Qai Qam Qaa QG.

Import QaM Qah.



Import Qam.


Import Qad QN QT QU QQ Qab QG QJ Qam.

Import Qb0.

Import Qaa Qac QaM.

Import Qai Qlz QiK Qcc.

Import Q9A QpR.



Import QpR Qb0 QPB.




Import Qlz.

Import QpR Qlz QPB Qb0 Qcc.

Import Qah Qa9.



Import Qam Qcc QaB Qai.





Import QpR QPB Qb0.

Import QIb QWP.



Import QcFo.

Import QSE.




Import Qcc Qcr QG Qdw Qb5 Qdq Qca Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz.

Import Qlr.



Import Qah QqU Qb0 QG QQ QN QT QJ QaM Qai Qab Qaa.

Import Qdw Qdq Qev Qaf.

Import QaB.

Import Qb5.

Import Qlr QqU.

Import Q9A.

Import Qdw Q9A QcFy QcFz QIb.


Import Qlr QaM Qv9.


Import Qcc QWP.


Import Qlz Qas Qbd Qdw Qev Qac.

Import Qdq QaM Qai.


Import Qcc Qcr QWP QpN QIW Qug Qv9.





Import QFP.


Import QIW Qug Qv9.


Import Qca Qaz.


Import QcFo.

Import QFP.

Import QSE QIW QpR.

Import QpR QFP QSE QpN QJ Qaf QG QU QN QT QQ Qab Qaa Qaj Qau Qka Qaz Qaq Qad Qam Qai Qan QaF Qb0 Qca.

Import QaM QPB.

Import Qas.
Import List.

Import QpR Qcc Qaq Qas Qad QJ Qaf QG QQ Qab Qaa Qai Qam Qb0 Qac QiK.

Import QIW Qdw Qb5 Qlz Qaz Qv9 QN QT.

Import QqU Qv9 Qlr QG QaM.

Import Qas Qbt Qbs Qbd Qaz QU Qac QN QT QJ Qaf QQ QG Qad Qaq.

Import QaB.

Import Qbs Qbt Qas QaI Qbd Qad Qaq Qf3 Qcr QT QU QJ QQ Qaj Qab.

Import Qbs Qas Qaz QaI Qaq.

Import QaI.

Import QSE Qlz.



Import QG QJ Qaa QU Qam Qka Qan QaM Qai QQ QN QT Qau Qaj Qab Qad.


Import QaM QPB Qb0.

Import Qaf.



Import QcH6 Qca.

Import QIb Qau Qaj.


Import Qah QaM.



Import Qa9 Qah Qaa Qca.

Import QSE QFP.

Import QaB QbWY Qah Qau QIZ QFP Qan Qaj QaM Qa9 QQ Qab Qai QJ QqU Qaa QG Qby Qad Qam.

Import QIb.

Import Qb0.

Import Q4B.

Import QN QT QJ QQ QG Qab Qaa QqU Qb0.

Import Qlr Qdw Qb5 QpR Qlz QiK Qv9 Qcc QaM Qai Qac Qaa Qaf Qad QaB.




Import Qab Qam.







Import Qby.


Import Qab.


Import QT QN QJ Qaf Qan Qad QG Qaa QQ QU.

Import Qah.


Import Qam.

Import Qab.


Import Qa9 Qby Qah Qaf.

Import QaB QT QQ Qab Qaf QJ Qac QN Qad Qam.


Import Qa9 Qaa Qah.





Import QSE.

Import Qcn Qam.

Import Qad Qb0 Qab QU.



Import QqU Qah.


Import Qb0.

Import QaB.

Import Qb0 QaM.


Import Qcn.


Import QN QT Qaf QJ QG Qa9.



Import Qai QQ Qab QaM QU Qad.

Import Qah.

Import Qaa QaB.


Import QqU.

Import QN QT QJ Qaf QG QQ Qam Qcn.

Import QaB Qb0 Qaa QU Qaj Qau Qan QT QN.

Import QaB.


Import QT QN Qad QaB QQ.


Import QJ Qah Qam.

Import Qjb QG Qam.

Import QcB Qaf.

Import Qa9 Qaa QJ Qaf QG QT QN QU.


Import Qan Qad Qaj.

Import Qca Qah Qby QcB Qjb Qa9.

Import QcH7 Q4B QbWY QIZ.

Import QcHC.

Import Qbs Qcr QaI Qdw Qdq Qev Qcn Qai Qaq.















Import QaI.


Import QaI.

Import QaI.






Import Qam Qv9 Qac.

Import Qdq Qdw Qb5 QaL QU QaB Qac Qai Qaj Qab Qaa QG QQ QN QT Qaf QJ.

Import Qcc Qau.

Import QfP.




Import QaF.


Import QSE Qlz Qas.

Import QJ.


Import QpR.

Import Qdw Qdq QLW.

Import Qdq Qdw QaM Qb5 QTl.


Import QcHE.

Import QcB.


Import Qnl.

Import Qbs.

Import Qaq QcHF QcHG QcHE.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Lemma YhsI(first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws(s:state 64 HostMemory.HostMemory):
Yf3 first bo arr pl rows n bs ws s ->YjN s bs bo ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->
forall owner,Yo s owner ->YhsC s owner bo(YE bs)(w2n bo-w2n(YE bs)).
Proof.
intros(Ms& [O C] &Ptr&RowsR)Env K88 KBo owner H.
destruct(C ws eq_refl)as((BsG&_) &_&Ix&_).
destruct Ix as(h&log&buf&items&r&Hh&_&_&_&_&_&Bl&Gr&ND&Bounds&_).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-.
pose proof(Env owner items Bl(fun q In=>proj1(proj1 Gr q In)))as Apart.
destruct(Ybl s bs _ _ YaF Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(pre&r0&post& -> &Slot&Width&Stride).
assert(In0:List.In r0(pre++r0::post))by(apply List.in_or_app;right;left;reflexivity).
destruct(proj1(Y3Y _ _ _ _ Gr)r0 In0)as(Ready&Sep).
assert(OwnBs:YC2 bs pl rows n log bo arr buf bs 80)by(unfold YC2,Ybq;tauto).
assert(OwnBo:YC2 bs pl rows n log bo arr buf bo 72)
by(unfold YC2,Ybq,journal_output_regions,YKd;tauto).
destruct(Bounds _ _ OwnBs)as(Lo&_&Hi);destruct(Bounds _ _ OwnBo)as(BLo&_&_).
exists bs,r0;split;[exact BsG|split;[exact Slot|split;[exact Lo|split;[exact Hi|split;[exact BLo|split;[exact Ready|split;[exact Stride|split]]]]]]].
- exact(proj1(Yfg _ _)Sep bo 72 OwnBo).
- split;[exact K88|split;[lia|split;[lia|]]].
exact(proj1(Yfg _ r0)(Apart r0 In0)_ _(conj eq_refl eq_refl)).
Qed.

 
Lemma YhsJ(before sys:state 64 HostMemory.HostMemory)(x:word 64):
panSem.code before=Yi ->reached Yn5 before body sys ->YgQm before x ->
w2n YG<=w2n x/\
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaH=Some(ValWord nib) ->w2n nib+64<=w2n x) /\
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x).
Proof.
intros CodeB Rs(Sp&_&Nib&Sk&_).
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
split;[exact Sp|split].
- intros q u nib Ru Hn;pose proof(Yn _ _ _ _ _ _ Rs Ru)as Rq.
rewrite(proj2(Yak _ _ CNib _ _ _ _ CodeB(eq_refl:keeps_key YaH YsP Yn5=true)Rq))in Hn.
exact(Nib nib Hn).
- intros q u buf Ru Hb;pose proof(Yn _ _ _ _ _ _ Rs Ru)as Rq.
change(FLOOKUP(globals u)sk_key=Some(ValWord buf))in Hb.
rewrite(proj2(Yak _ _ CSk _ _ _ _ CodeB(eq_refl:keeps_key sk_key Ydj Yn5=true)Rq))in Hb.
pose proof(Sk buf Hb);lia.
Qed.

 





 



 
End QcHH.

Module QcHI.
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
Import extra.
Import asm.
Import SourceSemantics Parameters.
Import Qai QZ QN QT QJ Qaf Qah QU QG QQ Qaj QY Qb5 Qac Qaz Qgx QiB QpR Qv9 QaL QfP QaF QSE QsX Qc2t Qc2Q.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QNh.
Theorem YhsK input ctxt s0 k b sys fin rv(first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
88<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
Yf3 first bo arr pl rows n bs ws sys ->YjN sys bs bo ->memory sys x=memory first x ->
 
w2n(YE bs)+52<=w2n x ->
(forall s t child,reached body sys prepared s ->YF s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,YgS pl bo a ->memory t a=memory s a) ->
YPr sys fin rv bs pl rows n bo arr ws ->
 
YPy start sys lower(bo+n2w 24)%w ->YPy start sys lower x ->
(exists ready last,reached body sys Yla ready/\evaluate(Yla,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
memory ready(bo+n2w 24)%w=memory sys(bo+n2w 24)%w/\memory ready x=memory sys x) ->
Yf3 first bo arr pl rows n bs ws fin/\YjN fin bs bo/\memory fin x=memory first x.
Proof.
intros D start Pr Sv Rb Pl Sys Run Tfin BoLo KeyBo BoTop XBo WsBs G Gap W XKey Keep Inc CB24 CBx(ready&last&R&Tail&Frame&Clock&Prefix&PreX).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof G as(Ms& [O C] &Ptr&Rows).
destruct(YhWO input ctxt s0 k b sys fin rv lower bs pl rows n bo arr ws D Rb Pl Sys Run Tfin Pr Sv WsBs Keep Inc(C ws eq_refl))
as(Cz&Count&RowsF0&IKeep).
pose proof(YhT9 start sys lower _(YP _ _(proj1 M)_ _ Sys)CB24(fun u v Ru Ev=>proj1(IKeep u v Ru Ev)24 ltac:(lia)))as L24.
pose proof(YhT9 start sys lower _(YP _ _(proj1 M)_ _ Sys)CBx(fun u v Ru Ev=>proj2(IKeep u v Ru Ev)x XKey XBo))as Lx.
assert(Bo:FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo)).
{ destruct O as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_);exact N. }
assert(BoArr88:w2n bo+88<=w2n arr)by(destruct O as(h1&buf1&bs1&tab1&_&_&_&BA&_);exact BA).
pose proof(YP _ _(proj1 M)_ _ Sys)as Code.
assert(Name:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")Ynq body=true)R));exact Bo).
assert(Tl:lower<=clock last)by lia.
pose proof(YhRq input ctxt s0 k sys ready last lower bo(bo+n2w 24)%w rv D Pr Sv Sys R Tail Tl Name
ltac:(rewrite Yq by(pose proof(w2n_lt arr);change(dimword 64)with 18446744073709551616 in*;lia);lia)L24)as K24.
pose proof(YhRq input ctxt s0 k sys ready last lower bo x rv D Pr Sv Sys R Tail Tl Name ltac:(lia)Lx)as Kx.
assert(F24:memory fin(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
{ change(memory(Yl fin)(bo+n2w 24)%w=memory sys(bo+n2w 24)%w);rewrite Frame;change(memory last(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
rewrite K24;exact Prefix. }
assert(Fx:memory fin x=memory sys x).
{ change(memory(Yl fin)x=memory sys x);rewrite Frame;change(memory last x=memory sys x).
rewrite Kx;exact PreX. }
destruct(YeyC sys fin bs bo arr KeyBo BoTop(fun _=>RowsF0)Gap Rows)as(GapF&RowsF).
split;[|split;[exact GapF|rewrite Fx;exact W]].
split;[exact(YQ _ _ _ _ Run Ms)|split;[split|split]].
- exact(YP6 fin bo arr pl rows n bs ws _ Cz(eq_trans Count(Yefm sys bo arr _ O))).
- intros c ->;exact Cz.
- unfold Yj;rewrite F24;exact Ptr.
- exact RowsF.
Qed.
End QcHI.

Module QcHJ.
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

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ QaL QaF Qaa Qac Qcy Qam Qab QaM QU Qew QdK Qan Qaz Qby Qer QeC QaB QkN Qcn Qwo QbPv Qxl QvQ QwL Qis QjC QjJ Qnh QjS QeA Qb5 Qb0 Qdw Qa9 Qca Qaq Qdq Qev QfA Qjj QbRP QbRO QtI Qcc QwO QfP Q0n QcDy QZr QiK QpN QWP Q9A QpR QPB QIb QcFo QSE Qlr QqU QRd QcFy QcFz Qv9 QIW Qug QFP QcH6 Q4B QcH7 QbWY QIZ QcHC QLW QTl QcHE QcHF QcHG QcHH Qc2t.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QNh QcHI.
Definition YhsL(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(sys fin:state 64 HostMemory.HostMemory)(rv:panSem.v 64):Prop:=
(forall s t child,reached body sys prepared s ->YF s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,YgS pl bo a ->memory t a=memory s a) /\
YPr sys fin rv bs pl rows n bo arr ws/\
YPy start sys lower(bo+n2w 24)%w/\
YPy start sys lower x.
Definition YhsM(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(first u:state 64 HostMemory.HostMemory)args:Prop:=
forall ls rv z,let sys:=set_locals ls(dec_clock u)in
Yyv args u sys ->reached QG.entry_call start body sys ->
Yf3 first bo arr pl rows n bs ws sys ->YjN sys bs bo ->memory sys x=memory first x ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
YhsL start lower bo arr pl rows n bs ws x sys z rv.

 
Theorem Y13 input ctxt s0 k b(u v first:state 64 HostMemory.HostMemory)args lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
88<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
reached QG.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->panSem.code u=Yi ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->lower<=clock v ->
YhsM start lower bo arr pl rows n bs ws x first u args ->
forall before:state 64 HostMemory.HostMemory,panSem.code before=Yi ->
reached Yn5 before(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->YgQm before x ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n(YE bs)+52<=w2n x ->
Yf3 first bo arr pl rows n bs ws u/\YjN u bs bo/\memory u x=memory first x ->
Yf3 first bo arr pl rows n bs ws v/\YjN v bs bo/\memory v x=memory first x.
Proof.
intros D start U P Rb Pl BoLo KeyBo BoTop XBo WsBs Ru Code Run Tv CW before CodeB RuB Loc K88 KBo KX(G&Gap&Wx).
destruct(YZy u v args Code Run)as(ls&rv&z&Body& -> &Rs&Ent).
assert(Tz:lower<=clock z)by exact Tv.
assert(E1:Yl(set_locals ls(dec_clock u))=Yl u)by reflexivity.
pose proof(Yexe first bo arr pl rows n bs ws u _ E1 G)as Gs.
assert(Gaps:YjN(set_locals ls(dec_clock u))bs bo)by(change(YjN(Yl(set_locals ls(dec_clock u)))bs bo);rewrite E1;exact Gap).
assert(Ws:memory(set_locals ls(dec_clock u))x=memory first x)by(change(memory(Yl(set_locals ls(dec_clock u)))x=memory first x);rewrite E1;exact Wx).
destruct(CW ls rv z Ent(Yn _ _ _ _ _ _ Ru Rs)Gs Gaps Ws Body Tz)as(Keep&Inc&CB24&CBx).
destruct(YhsJ before _ x CodeB(Yn _ _ _ _ _ _ RuB Rs)Loc)as(XSp&XNib&XBuf).
assert(Bo:FLOOKUP(globals(set_locals ls(dec_clock u)))(strlit "bo")=Some(ValWord bo)).
{ pose proof Gs as(_& [O _] &_);destruct O as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_);exact N. }
pose proof(YhsE _ lower bo _ _(YhsI first bo arr pl rows n bs ws _ Gs Gaps K88 ltac:(lia)))as Own.
assert(XGap:YB(YE bs)(w2n bo-w2n(YE bs))x)by(unfold YB;lia).
pose proof(YhsH input ctxt s0 k _ z lower bo 24 rv _ _ x D(Yn _ _ _ _ _ _ Ru Rs)U P Tz Body Bo ltac:(lia)
Own XGap ltac:(lia)XBo XSp XNib XBuf)as Dec.
destruct(YhsK input ctxt s0 k b(set_locals ls(dec_clock u))z rv first lower bo arr pl rows n bs ws x D U P Rb Pl
(Yn _ _ _ _ _ _ Ru Rs)Body Tz BoLo KeyBo BoTop XBo WsBs Gs Gaps Ws KX Keep Inc CB24 CBx Dec)as(Gz&Gapz&Wz).
assert(E2:Yl(set_locals(locals u)z)=Yl z)by reflexivity.
split;[exact(Yexe first bo arr pl rows n bs ws z _ E2 Gz)|split].
- change(YjN(Yl(set_locals(locals u)z))bs bo);rewrite E2;exact Gapz.
- change(memory(Yl(set_locals(locals u)z))x=memory first x);rewrite E2;exact Wz.
Qed.

 
Definition YhsN(eligible:word 64->Prop)(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
YbP b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->eligible ws ->
let guard:=Yf3 b bo arr pl rows n bs ws in
let inv:=YkF bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
YhsM start lower bo arr pl rows n bs ws(be+n2w 32)%w b b YkN/\
forall h hargs,reached YkH b Yjl h ->
Ygr=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
YhsM start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
YjN u bs bo ->(guard v/\YjN v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter/\iteration_descriptor_ceiling iter).



Theorem YhsO input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YG<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YhsN eligible start(lower+1) ->YhlQ start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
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
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc&JB&Lk).
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,ws,bo;split;[exact Wc|split;[lia|exact JB]].
Qed.
End QcHJ.

Module QlU.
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

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ QaL QaF Qaa Qac Qcy Qam Qab QaM QU Qew QdK Qan Qaz Qby Qer QeC QaB QkN Qcn Qwo QbPv Qxl QvQ QwL Qis QjC QjJ Qnh QjS QeA Qb5 Qb0 Qdw Qa9 Qca Qaq Qdq Qev QfA Qjj QbRP QbRO QtI Qcc QwO QfP Q0n QcDy QZr QiK QpN QWP Q9A QpR QPB QIb QcFo QSE Qlr QqU QRd QcFy QcFz Qv9 QIW Qug QFP QcH6 Q4B QcH7 QbWY QIZ QcHC QLW QTl QcHE QcHF QcHG QcHH Qc2t.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QNh QcHI QcHJ QcC1.
Definition Yhu(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
YbP b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->w2n YG<=w2n ws ->
let guard:=Yf3 b bo arr pl rows n bs ws in
let inv:=YkF bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
forall h hargs,reached YkH b Yjl h ->
Ygr=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
YhsM start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
YjN u bs bo ->(guard v/\YjN v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter/\iteration_descriptor_ceiling iter).

Import QbXE QcBo.
Theorem YhsP input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yhu start(lower+1) ->YhlQ start(lower+1).
Proof.
intros D start U P Res.
refine(YhsO input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws)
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
End QlU.

Module QcHK.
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
Import QaB QbXE QcC1 QcBo Qc2u Qdw QcH7 Qb5 QbWY Qb0 QT Qah Qdq Qau Q4B QIZ QFP QIW QpN Qug Qan QIb QcHA QcHB Qaj QaM Qv9 Qev Qa9 Qca Q9A QcHC QQ QLW QpR Qab Qai Qaf QJ QqU QWP Qa7 Qaa QN QG Qaz Qby QcH6 QcHJ QlU QSE Qam QRd QiK Qlr.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YhsQ(start:state 64 HostMemory.HostMemory)lower:=
forall sc,reached QG.entry_call start YcS sc ->lower<=clock sc ->Yhs1 start sc lower.
Theorem YhsR input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YG<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YhsN eligible start(lower+1) ->YhsQ start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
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
exact(Yhs4 input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem YhsS input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yhu start(lower+1) ->YhsQ start(lower+1).
Proof.
intros D start U P Res.
refine(YhsR input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws)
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
End QcHK.

Module QcHL.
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
Import QY QT QeZ QBo QZ QbF Qap QaMR QaF QdH Qad5 QdX QQ QdG Qcg QJ QaV Qac Qag QqR QN Qxi.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Parameters.

Theorem YhsT {F}(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
let Live:=fun u=>YgT u ev rec bs pl rows n bo arr tx log builder msg fence first a b in
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Live s ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->
Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yb68 r ->clock t<=clock z ->Live z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros Live M Fr Low Gap Init Pro Run.
destruct(YcLO _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Visit&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run in Time.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(Pre:exists u,Live u/\Yy before=Yy u/\memaddrs t=memaddrs u/\be t=be u).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)];
rewrite Body in Time;destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
- exists z;refine(conj(Pro en z _ Visit Entry Body Logic.I Time)(conj Eq _)).
rewrite Dt,Bt,Dz,Bz;split;[symmetry;exact(f_equal(@memaddrs _ _)Entry)|symmetry;exact(f_equal(@be _ _)Entry)].
- destruct(Yhs handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(Yil z st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst
(Pro en z _ Visit Entry Body eq_refl Time))as((V&R&B&P) &L).
exists u;split.
+exact(conj(YVY st u ev rec err rv Mst B V Fr R Gap P Loc Hand)
(YdDE st u ev rec err rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mst L B V Fr R Low Gap Loc Hand)).
+split;[exact(f_equal(@Yy F)Res)|].
destruct(evaluate_invariants _ _ _ _ Hand)as(Du&_&Bu&_).
assert(Ds:memaddrs st=memaddrs z)by exact(f_equal(@memaddrs _ _)Hst).
assert(Bs:be st=be z)by exact(f_equal(@be _ _)Hst).
rewrite Dt,Bt,Du,Bu,Ds,Bs,Dz,Bz.
split;[symmetry;exact(f_equal(@memaddrs _ _)Entry)|symmetry;exact(f_equal(@be _ _)Entry)]. }
destruct Pre as(u& (Stack&L) &Data&Dom&Byte).
pose proof(YhZ u before ev rec Data Stack)as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YJD _ _ _ _ R Tail)as(Gl&Keep).
assert(W:forall i,i<=232 ->Yj last ev i=Yj before ev i).
{ intros i Small;unfold Yj;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- apply(YhZ last t ev rec End).
split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
- injection End as Mt Gt;injection Data as Mu Gu.
apply(YyL u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);try assumption.
+intros;now rewrite Gt,Gl,Gu.
+intros addr H;rewrite Mt,<-Mu;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;subst addr;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros i I;unfold Yj;rewrite Mt,<-Mu;apply W;lia.
Qed.
End QcHL.

Module QcHM.
Import QY.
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
Import QG Qiy Ql9 Qai Qah Qce Qb7 Qcm QJ Qaf QT QN Qaj QbI Qau QQ Qap QdO QaL QaF Qaa Qac Qbe QaX.

Import Qag QU Qab Qfc QgH QCW Qfk Qdn Qa7 Qfa QaY Qar Qxk Qak QFn Qay Qid QdX QdH Qcg QcHL QdG QqR Qdb.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qas Qao QaU QbAx Q48 QQb.
Section Step.
Context {F:Type} (p:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Local Abbreviation Live:=(fun u:state 64 F=>YgT u ev rec bs pl rows n bo arr tx log builder msg fence first a b).

Definition YhsU f:=forall site args x body ls rt r y,
YN site f args ->reached prologue p site x ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->
Live x ->Live y.

Theorem YhsV z outcome:
mapped p ->Live p ->evaluate(prologue,p)=(outcome,z) ->Yb68 outcome ->lower<=clock z ->
YhsU(strlit "move_ether") ->
YhsU(strlit "emit_transfer_log") ->
YhsU(strlit "run_precompile") ->Live z.
Proof.
intros M Init Run Exit Time Move Emit Pre.
set(Inv:=fun u:state 64 F=>exists w,Live w/\Yy u=Yy w/\memaddrs w=memaddrs p/\be w=be p).
assert(Get:forall u,memaddrs u=memaddrs p ->be u=be p ->Inv u ->Live u).
{ intros u Dom Byte(w&L&E&D&B).
exact(YdDD w u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E(eq_trans Dom(eq_sym D))(eq_trans Byte(eq_sym B))L). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Get z D B).
apply(YfG7 p z Inv lower outcome(proj1 M)Run Exit Time).
- intros u t E(w&L&A&Rest);exists w;exact(conj L(conj(eq_trans E A)Rest)).
- exists p;auto.
- intros site f args x body ls rt r y Wr Here At En Call Good Low Old.
assert(Dx:memaddrs x=memaddrs p)by exact(eq_trans(proj2(path_mapped _ _ _ _ M At))(eq_sym(proj2 M))).
pose proof(reached_byte_order _ _ _ _ At)as Bx.
destruct(evaluate_invariants _ _ _ _ Call)as(Dy&_&By&_).
exists y;refine(conj _(conj eq_refl(conj(eq_trans Dy Dx)(eq_trans By Bx)))).
pose proof(Get x Dx Bx Old)as L.
destruct(Y3g f Wr)as[->|[->| ->]].
+exact(Move site args x body ls rt r y Here At En Call Good Low L).
+exact(Pre site args x body ls rt r y Here At En Call Good Low L).
+exact(Emit site args x body ls rt r y Here At En Call Good Low L).
Qed.
End Step.
End QcHM.

Module QcHN.
Import QY.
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
Import QG Qiy Ql9 Qai Qah Qce Qb7 Qcm QJ Qaf QT QN Qaj QbI Qau QQ Qap QdO QaL QaF Qaa Qac Qbe QaX.

Import Qag QU Qab Qfc QgH QCW Qfk Qdn Qa7 Qfa QaY Qar Qxk Qak QFn Qay Qid QdX QdH Qcg QcHL QdG QqR Qdb.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcHN.

Module QcHO.
Import QY.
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
Import QG Qiy Ql9 Qai Qah Qce Qb7 Qcm QJ Qaf QT QN Qaj QbI Qau QQ Qap QdO QaL QaF Qaa Qac Qbe QaX.

Import Qag QU Qab Qfc QgH QCW Qfk Qdn Qa7 Qfa QaY Qar QcHM QcHN Qxk Qak QFn Qay Qid QdX QdH Qcg QcHL QdG QqR Qdb.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcHO.

Module QcHP.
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
Import QFa QbVu QPp QeE QY QT Qah Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF QI0 QbWR QbWT Qjt Qa3 QwZ Qy0 Qbp QZ QdH QdX Qcg Qbj Qrn QbXV QbF Qd4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YhsW input ctxt s0 k(x y:S)child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YH child ->scratchStart<=w2n floor ->YgM x child floor ->
YgT x child rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->
YgT y child rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D start M Reach Fr Lo Fresh((Ev&Cur& (w&Empty) &base&sp&cap&fp&top0&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest) &
R& (oldhp&Access) &Link)Run.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOV x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 Fr)as Bottom.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall addr,w2n addr+8<=w2n hp \/w2n child<=w2n addr ->memory y addr=memory x addr).
{ intros addr Zone.
refine(YgRT input ctxt s0 k x y child hp rv addr D M Reach Fr Ev Ptr Lim ltac:(lia)_ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Capacity).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Capacity))_)).
change(w2n hp<=scratchStart)in Lim.
specialize(Off 88 ltac:(lia)).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia. }
assert(Fields:forall i,i<=232 ->Yj y child i=Yj x child i).
{ intros i H;unfold Yj;apply Keep;rewrite Off by lia;lia. }
split.
- unfold YF in Ev;unfold Ya3,YF,Ybh,Ygq.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top0;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:lazymatch goal with|- FLOOKUP _ ?key=_=>
rewrite(YbG _ _(Ybx key 10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run);assumption end.
- destruct(YdCz x y _ _ _ _ _ _ _ _ _ _ _ _ child oldhp a b hp R Ptr Access Link Dom Byte
(fun addr Bound0 _=>Keep addr(or_introl Bound0)) (fun i I=>Fields i ltac:(lia)))as(A&L).
split;[|split;[exists hp;exact A|exact L]].
refine(YVb x y _ _ _ _ _ _ _ _ _ _ _ _ hp top R Ptr Stop Align Span _ _ Dom Byte(fun addr H=>Keep addr(or_introl H))).
+exact(YbG _ _(Ybx(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
+exact(YbG _ _(Ybx(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
Qed.
End QcHP.

Module QcHQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbK QT QU QQ4 Qdo QQ Qaw QJ8 QN QaZ Qay QiS.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import QbHY QbU6 QbU8 QJ.
Import ListNotations.


Import Qdv Qah QbU.
Definition YhsX:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"u256_lt";"acct_copy";"u256_sub";"jset";"set_account";"u256_is_zero";"acct_is_empty";"htab_item";"htab_del";"jdel";"destroy_storage";"destroy_account";"modify_state_commit";"u256_add"].
Definition YhsY:=Eval vm_compute in fold_left Yqa YhsX storage_seed.
Lemma YgTm:arena_check YhsY(Yh guestFn_move_ether)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YhsZ {F}(s t:state 64 F)sp v:
mapped s ->YlB sp(globals s) ->evaluate(Yh guestFn_move_ether,s)=(Some(panSem.Return v),t) ->YlB sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yoz Yqa(@Yso(YlB sp)F) (@YCx(YlB sp)(YTK sp)F)YhsX storage_seed(YfhK sp))as Env.
exact(YpB _(YTK sp)_ Env _ YgTm s t _ M Sp Run Logic.I).
Qed.
Definition Yhsa:=List.map strlit["ev";"cur_cont";"frame_mem_ptr";"evm_empty"].
Definition move_names:=Eval vm_compute in Ydr(call_closure 5000[](Qdv.callees(Yh guestFn_move_ether))).
Lemma Yhsb:forallb(fun key=>forallb(entry_ok key move_names)(functions guestAst) &&
keeps_key key move_names(Yh guestFn_move_ether))Yhsa=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhsc {F}(s t:state 64 F)r:
code s=Yi ->evaluate(Yh guestFn_move_ether,s)=(r,t) ->
forall key,List.In key Yhsa ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)Yhsb key K)as H;apply andb_true_iff in H as(A&B).
exact(Yap key move_names A(Yh guestFn_move_ether,s)C B r t Run).
Qed.
End QcHQ.

Module QcHR.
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
Import QFa QbVu QPp QeE QY QT Qah Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF QI0 QbWR QbWT Qjt Qa3 QwZ Qy0 Qbp QZ Qbe9 Qe2 QwJ Q48 Qj4 QX7 QkT QjU Qaf QcR QdW Qe8 Qci Qbw QcHP QdX QcHM Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcHQ Qcg Qd4 QbF.
Theorem Yhsd {F}(en x t:state 64 F)ev rec site args body ls rt r:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->Ywz en cell) ->
reached prologue en site x ->YN site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
Ya3 x ev rec ->Ya3 t ev rec.
Proof.
intros M Fr Gap Cells At Here Enter Run Flow(Ev&R& (w&E) &base&sp&cap&fp&top&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x t(strlit "move_ether")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Fn:body=Yh guestFn_move_ether)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)Enter);reflexivity).
subst body.
pose proof(Yhsc(set_locals ls(dec_clock x))t _(proj1 Mx)Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Fields:forall i,i<=232 ->Yj t ev i=Yj x ev i).
{ intros i H;unfold Yj;refine(Cells _ _ site x args _ ls rt At Here Enter _ t Run Flow).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Ev;unfold Ya3,YF,Ybh,Ygq.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
4:exact(YhsZ(set_locals ls(dec_clock x))t top rv Mx Top Run).
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End QcHR.

Module QcHS.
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
Import QFa QbVu QPp QeE QY QT Qah Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF QI0 QbWR QbWT Qjt Qa3 QwZ Qy0 Qbp QZ Qbe9 Qe2 QwJ Q48 Qj4 QX7 QkT QjU Qaf QcR QdW Qe8 Qci Qbw QcHP QdX QcHM Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcHQ Qcg Qd4 QbF.

Import QcHR QdH QaI QhE Qb8 Qbz Qaq QeP.
Section Move.
Context {F:Type} (en:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition Yhse:=forall site args x ls rt rv y,
YN site(strlit "move_ether")args ->reached prologue en site x ->
QJ.entry_call x(strlit "move_ether")args(Yh guestFn_move_ether)ls rt ->
evaluate(Yh guestFn_move_ether,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->
lower<=clock y ->YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
Yam y bs pl rows n bo arr tx log builder msg fence first/\
(forall i,i=152 \/i=160 ->Yj y msg i=Yj x msg i) /\
forall base len addr,(YZ a base len \/YZ b base len) ->
YB base len addr ->memory y addr=memory x addr.

Theorem Yhsf:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->Ywz en cell) ->
Yhse ->YhsU en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "move_ether").
Proof.
intros M Fr Gap Cells Regions site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x y(strlit "move_ether")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Fn:body=Yh guestFn_move_ether)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)Enter);reflexivity).
subst body.
destruct(Regions site args x ls rt rv y Here At Enter Run Time Live)as(Tables&Handles&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Live as(Stack&_& (floor&Pa&Pb&Wa&Wb&Ra&Rb&Apart) &Links).
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(C:forall i,i=168 \/i=176 ->Yaa(memory y)ev i=Yaa(memory x)ev i).
{ intros i H;unfold Yaa;f_equal;refine(Cells _ _ site x args _ ls rt At Here Enter _ y Run Flow).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(H:forall i,i=152 \/i=160 ->Yaa(memory y)msg i=Yaa(memory x)msg i).
{ intros i I;unfold Yaa;f_equal;exact(Handles i I). }
split;[exact(Yhsd en x y ev rec site args _ ls rt _ M Fr Gap Cells At Here Enter Run Flow Stack)|].
refine(conj Tables(conj _ _)).
- exists floor;unfold YeT;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+exact(Yep x y floor a Ra Dom Byte(fun p n c S=>Keep p n c(or_introl S))).
+exact(Yep x y floor b Rb Dom Byte(fun p n c S=>Keep p n c(or_intror S))).
- unfold Ybg;rewrite !C,!H by auto;exact Links.
Qed.
End Move.
End QcHS.

Module QcHT.
Import QY.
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
Import QG Qiy Ql9 Qai Qah Qce Qb7 Qcm QJ Qaf QT QN Qaj QbI Qau QQ Qap QdO QaL QaF Qaa Qac Qbe QaX.

Import Qag QU Qab Qfc QgH QCW Qfk Qdn Qa7 Qfa QaY Qar QcHM QcHN Qxk Qak QFn Qay Qid QdX QdH Qcg QcHL QdG QqR Qdb.
Import List.
Import ListNotations.
Import QcHO QdK Qer QeC Qew.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcHT.

Module QcHU.
Import QY.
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
Import QG Qiy Ql9 Qai Qah Qce Qb7 Qcm QJ Qaf QT QN Qaj QbI Qau QQ Qap QdO QaL QaF Qaa Qac Qbe QaX.

Import Qag QU Qab Qfc QgH QCW Qfk Qdn Qa7 Qfa QaY Qar QcHM QcHN Qxk Qak QFn Qay Qid QdX QdH Qcg QcHL QdG QqR Qdb.
Import List.
Import ListNotations.
Import QcHO QdK Qer QeC Qew QcHS QcHT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcHU.

Module QcHV.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbd QcF Qbb Qbj QaI QN Qaq Qas Qad Qbt QaW Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.

Import QaQ Qbk5 QhE Qb8 Qb9 Qbz Qap QZ QY.
Import List.
Import ListNotations.
Lemma Yhsg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YeT s floor child a b ->
Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->
(forall hp,Yo s hp ->Ygu8 s t bs tx msg hp owns) ->
forall base len addr,(YZ a base len \/YZ b base len) ->
YB base len addr ->memory t addr=memory s addr.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)C Ac St.
intros Cells.
pose proof(proj2(Cells hp H)old fresh warm Block Tx Warm Group)as Keep.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold Yaa in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yx a=Yx ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yx b=Yx ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(Ya7 s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Ya7 s floor hp b storage(proj1 Rb)Bready Pb)).

rewrite Aeq,Beq;intros base len addr[Seg|Seg]Word.
- exact(Keep account base len addr Ia Seg Word).
- exact(Keep storage base len addr Ib Seg Word).
Qed.
End QcHV.

Module QcHW.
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
Import alignment.
Import Qiq Qkh QT QxD Qr4 Qci Qau Qax QrR Qaj QaM QaU QVe QQ Qai Qcz QfM QRx Qaf Qao QJ QN QG QjX Qad Qav Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Yhsh(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")
|_=>false end.
Example pre_watch_checks:
forallb(YaG Yhsh YlV)(functions guestAst)=true/\
forallb(YaG Yhsh Yje)(functions guestAst)=true/\
excludes_site Yhsh Yje YfX=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma Yhsi:Yqc(Yh guestFn_run_precompile).
Proof. unfold Yqc,YbL6;intros k I;cbn[YIe map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yhsj:complete_pairs(Yh guestFn_run_precompile)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhsk input ctxt s0 k lower site x args body ls rt r y hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start site x ->YN site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->
Yo x hp ->w2n hp<=w2n Yz ->
exists top,Yo y top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz.
Proof.
intros D start U P At Here Entry Run Flow Time Ptr Lim.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YXT x y _ args body ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Entry
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&Stop&Span).
assert(Fn:body=Yh guestFn_run_precompile)by(rewrite(Qci.entry_body x _ _ _ _ _ C Entry);reflexivity).
subst body.
assert(Edge:child_run site x(Yh guestFn_run_precompile)(set_locals ls(dec_clock x))).
{
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Entry. }
destruct pre_watch_checks as(C1&C2&C3).
assert(Ar:Y8 x).
{ refine(YkR Yhsh start x site lower C1 C2 eq_refl eq_refl C3 _ _ M(Yae _ _ _ D)U P _ At _).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(evaluate_clock _ _ _ _ Run)(YAD _ _ _ _ Edge))). }
destruct(YgBS input ctxt s0 k lower _ y _ r D U P(reached_child _ _ _ _ _ _ At Edge)Yhsi Yhsj Run Flow Time
ltac:(destruct Ar as(h&f&sp&T);exists h,f,sp;exact T))as(h&fp&sp& (Hh&_) &_&_&_&_&_&Ah&_).
rewrite Stop in Hh;injection Hh as<-;exists top;auto.
Qed.
End QcHW.

Module QcHX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QY Qah Qci QZ QbF Qap QaF QR2 QaU Qns Qd4 QgI Qcg Qao QJ QN QG.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import ListNotations.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Definition pre_keys:=List.map strlit["ev";"cur_cont";"frame_mem_ptr";"evm_empty";"scratch_ptr";"bs";"ts"].
Definition Yhsl:=List.map strlit["add_sat";
"alloc";
"be_top_bit";
"bit_length64";
"blake2_g";
"blake2b_f";
"bls_fp_add";
"bls_fp_add_raw";
"bls_fp_decode64";
"bls_fp_encode64";
"bls_fp_eq";
"bls_fp_from_be48";
"bls_fp_from_mont";
"bls_fp_half_can";
"bls_fp_inv";
"bls_fp_inv_raw";
"bls_fp_is_high";
"bls_fp_is_zero";
"bls_fp_lt_raw";
"bls_fp_mul";
"bls_fp_neg";
"bls_fp_pow";
"bls_fp_sgn0";
"bls_fp_shr1";
"bls_fp_sqr";
"bls_fp_sub";
"bls_fp_sub_raw";
"bls_fp_to_be48";
"bls_fp_to_mont";
"bls_g1_add_exec";
"bls_g1_msm_discount";
"bls_g1_msm_exec";
"bls_g2_add_exec";
"bls_g2_msm_discount";
"bls_g2_msm_exec";
"bls_map_fp2_to_g2_exec";
"bls_map_fp_to_g1_exec";
"bls_pairing_exec";
"bn254_g1_add";
"bn254_g1_mul";
"bn254_g1_to_bytes";
"bn254_init";
"bn254_miller_raw";
"bn254_pairing_check";
"bn254_parse_g1";
"bn254_parse_g2";
"bn_divmnu";
"bn_from_be";
"bn_mod";
"bn_mul";
"bn_to_be";
"bswap64";
"buffer_read";
"ceil32";
"charge_gas";
"digits_divmod";
"digits_len";
"digits_to_u256";
"div64by32";
"divmnu";
"ec_add_affine";
"ec_double";
"ec_is_infinity";
"ec_mul2";
"ec_set_affine";
"ec_set_infinity";
"ec_to_affine";
"ecp_add";
"ecp_double";
"ecp_is_inf";
"ecp_linefunc";
"ecp_mul";
"ecp_set_inf";
"fe_add";
"fe_eq";
"fe_is_zero";
"fe_mul";
"fe_mul_small";
"fe_neg";
"fe_set_one";
"fe_set_zero";
"fe_sqr";
"fe_sub";
"fn_inv";
"fn_mul";
"fp12_conj";
"fp12_copy";
"fp12_exp_x";
"fp12_final_exp";
"fp12_frob";
"fp12_inv";
"fp12_is_one";
"fp12_mul";
"fp12_pow_absx";
"fp12_set_one";
"fp2_add";
"fp2_conj";
"fp2_copy";
"fp2_eq";
"fp2_inv";
"fp2_is_zero";
"fp2_mul";
"fp2_mul_xi";
"fp2_neg";
"fp2_pow";
"fp2_scale";
"fp2_set_one";
"fp2_set_zero";
"fp2_sgn0";
"fp2_sqr";
"fp2_sub";
"fp6_add";
"fp6_copy";
"fp6_inv";
"fp6_mul";
"fp6_mul_v";
"fp6_neg";
"fp6_set_one";
"fp6_set_zero";
"fp6_sub";
"fp_add";
"fp_inv";
"fp_mul";
"fp_neg";
"fp_pow";
"fp_reduce";
"fp_sqr";
"fp_sqrt";
"fp_sub";
"fq12_cast";
"fq12_frob";
"fq12_inv";
"fq12_mul";
"fq12_pow_words";
"fq12_reduce";
"fq12_sqr";
"fq12_twist";
"fq2_mul";
"fq_add";
"fq_from_mont";
"fq_inv";
"fq_mul";
"fq_mul_small";
"fq_neg";
"fq_poly_deg";
"fq_poly_submul";
"fq_sub";
"fq_to_mont";
"g1_add";
"g1_copy";
"g1_decode";
"g1_double";
"g1_encode";
"g1_is_inf";
"g1_mul";
"g1_normalize";
"g1_on_curve";
"g1_set_inf";
"g1_subgroup_check";
"g2_add";
"g2_copy";
"g2_decode";
"g2_double";
"g2_encode";
"g2_is_inf";
"g2_mul";
"g2_neg";
"g2_normalize";
"g2_on_curve";
"g2_set_inf";
"g2_subgroup_check";
"heap_mark";
"heap_release";
"is_zero_bytes";
"iso_horner_fp";
"iso_horner_fp2";
"iso_map_g1";
"iso_map_g2";
"keccak256";
"keccak_absorb_block";
"keccak_f1600";
"kzg_decompress_g1";
"kzg_load_g1";
"kzg_neg_scalar";
"kzg_point_evaluation_exec";
"kzg_verify";
"map_fp2_to_g2";
"map_fp_to_g1";
"max";
"memcpy";
"memeq";
"memzero";
"min";
"mod_half";
"mod_sub";
"modexp";
"modexp_gas";
"modinv_bin";
"mul64x64";
"nlz32";
"p256_ec_add_affine";
"p256_ec_double";
"p256_ec_mul2";
"p256_fp_add";
"p256_fp_mul";
"p256_fp_reduce";
"p256_fp_sqr";
"p256_fp_sub";
"p256_on_curve";
"p256_set_affine";
"p256_set_infinity";
"p256_verify";
"pair_accumulate";
"pair_addition_step";
"pair_doubling_step";
"pair_ell";
"pair_miller_loop";
"pre_alt_bn128_add";
"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";
"pre_blake2f";
"pre_bls_g1_add";
"pre_bls_g1_msm";
"pre_bls_g2_add";
"pre_bls_g2_msm";
"pre_bls_map_fp2_to_g2";
"pre_bls_map_fp_to_g1";
"pre_bls_pairing";
"pre_ecrecover";
"pre_identity";
"pre_kzg_point_evaluation";
"pre_modexp";
"pre_p256verify";
"pre_ripemd160";
"pre_sha256";
"ripemd160";
"ripemd160_block";
"rmd_f";
"rmd_k";
"rmd_kp";
"run_precompile";
"sat_word";
"secp256k1_address_of_point";
"secp256k1_decompress_r";
"secp256k1_ecrecover";
"secp256k1_recover";
"sha256";
"sha256_block";
"sha256_finish";
"sha256_state_init";
"st_be32";
"st_be64";
"st_le32";
"st_le64";
"swu_g1";
"swu_g2";
"swu_sqrt_division_fp";
"swu_sqrt_division_fp2";
"trap_with";
"u256_add";
"u256_add_carry";
"u256_bit";
"u256_bit_length";
"u256_divmod";
"u256_eq";
"u256_fits_word";
"u256_from_be";
"u256_is_zero";
"u256_limb";
"u256_lt";
"u256_mod";
"u256_mul_full";
"u256_mulmod";
"u256_sub";
"u256_to_be32";
"u256_to_digits";
"udivmod";
"words_of"].

Import Ascii.
Fixpoint pre_eq(x y:list ascii):bool:=
match x,y with
|[],[]=>true
|h::xs,k::ys=>if Ascii.eqb h k then pre_eq xs ys else false
|_,_=>false end.
Definition pre_names(f:mlstring):=existsb(fun g=>pre_eq(explode f)(explode g))Yhsl.
Lemma Yhsm:forallb(fun key=>forallb(entry_ok key pre_names)(functions guestAst) &&
keeps_key key pre_names(Yg8))pre_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhsn {F}(s t:state 64 F)r:
code s=Yi ->evaluate(Yg8,s)=(r,t) ->
forall key,List.In key pre_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)Yhsm key K)as H;apply andb_true_iff in H as(A&B).
exact(Yap key pre_names A(Yg8,s)C B r t Run).
Qed.

Local Opaque guestAst Yi evaluate.
Theorem Yhso input ctxt s0 k site x child rec args b ls rt outcome y:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
code x=Yi ->reached QG.entry_call(set_clock k s0)site x ->
YN site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
Ya3 x child rec ->YH child ->
evaluate(b,set_locals ls(dec_clock x))=(outcome,y) ->Yaf outcome ->
Ya3 y child rec.
Proof.
intros D Code At Call Entry(Active&Cur& (w&E) &base&sp&cap&fp&top&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest)Fr Run Flow.
assert(Body:b=Yg8).
{ rewrite(Qci.entry_body x _ _ _ _ _ Code Entry);reflexivity. }
subst b.
pose proof(Yhsn(set_locals ls(dec_clock x))y outcome Code Run)as Keep.
assert(Fields:forall off,off=8 \/off=16 \/off=232 ->Yj y child off=Yj x child off).
{ intros off Off.
assert(Above:scratchStart<=w2n(child+n2w off)%w).
{ destruct Fr as(Bottom&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YfHu input ctxt s0 k site x args ls rt child(child+n2w off)%w
outcome y D At Call Entry Active Fr Above(or_intror(ex_intro _ off(conj(or_intror Off)eq_refl)))
(Y1m _ Above)Run Flow). }
unfold YF in Active;unfold Ya3,YF,Ybh,Ygq.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End QcHX.

Module QcHY.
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
Import QaA Qar QhE Qb8 Qci QZ Qap Qaj QaU QcHM QdX QQ Qai QgI QdG Qaf Qao QJ Qbz Qaa QcHV Qbk5 QN Qaq Qas QG QcHW QbNp QcHX Qad QeP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Pre.
Context(en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition Yhsp:=forall site args x ls rt r y hp,
YN site(strlit "run_precompile")args ->reached prologue en site x ->
QJ.entry_call x(strlit "run_precompile")args Yg8 ls rt ->
evaluate(Yg8,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->
lower<=clock y ->YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
Yo x hp ->
Ygu8 x y bs tx msg hp(YS bs pl rows n bo arr tx log builder fence first).

Theorem Yhsq input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->YH ev ->
Yhsp ->YhsU en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "run_precompile").
Proof.
intros D start U P Reach Fr Cells site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(Yn _ _ _ _ _ _ Reach At)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Rx)as Cx.
assert(Fn:body=Yg8)by(rewrite(Qci.entry_body x _ _ _ _ _ Cx Enter);reflexivity).
subst body.
pose proof Live as(Stack&Tables& (floor&Pa&Pb&Wa&Wb&Ra&Rb&Apart) &Links).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(Cells site args x ls rt r y hp Here At Enter Run Flow Time Live Ptr)as Frame.
pose proof(Yhsg x y bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables
(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Apart)))))) (proj1 Links)(proj2 Links)
(fun h H=>Cells site args x ls rt r y h Here At Enter Run Flow Time Live H))as Keep.
destruct(Yhsk input ctxt s0 k lower site x args _ ls rt r y hp D U P Rx Here Enter Run Flow Time Ptr Lim)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yhsn(set_locals ls(dec_clock x))y r Cx Run)as Keys.
assert(C:forall i,i=168 \/i=176 ->Yaa(memory y)ev i=Yaa(memory x)ev i).
{ intros i H;unfold Yaa;f_equal;exact(Yg1K input ctxt s0 k site x ev args _ ls rt r y i D Rx Here Enter(proj1 Stack)Fr H Run Flow). }
assert(H:forall i,i=152 \/i=160 ->Yaa(memory y)msg i=Yaa(memory x)msg i).
{ intros i I;unfold Yaa;f_equal;apply(proj1 Frame);right;right;unfold YB.
destruct Tables as(h&_&_&_&_&_&_&_&_&_&Top&First&_).
pose proof(w2n_lt h);rewrite Yq by lia;lia. }
split;[exact(Yhso input ctxt s0 k site x ev rec args _ ls rt r y D Cx Rx Here Enter Stack Fr Run Flow)|].
refine(conj(Ygu9 x y _ _ _ _ _ _ _ _ _ _ _ _ hp top Tables Ptr Stop Align Span
(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte Frame)(conj _ _)).
- exists floor;unfold YeT;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+exact(Yep x y floor a Ra Dom Byte(fun p n c S=>Keep p n c(or_introl S))).
+exact(Yep x y floor b Rb Dom Byte(fun p n c S=>Keep p n c(or_intror S))).
- unfold Ybg;rewrite !C,!H by auto;exact Links.
Qed.
End Pre.
End QcHY.

Module QcHZ.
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
Import List.
Import ListNotations.
Import Qar QY Qxk QU Qap QcHU QaY QdH Qfk QaL Qdn Qai QdG Qcg QJ Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHS QcHY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcHZ.

Module QcHa.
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
Import QaA Qar QhE Qb8 Qci QZ Qap Qaj QaU QcHM QdX QQ Qai QgI QdG Qaf Qao QJ Qbz Qaa QcHV Qbk5 QN Qaq Qas QG QcHW QbNp QcHX Qad QeP QcHY QqP QbeD QcR Qbj QaI Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Pre.
Context(en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).

Theorem Yhsr input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)prologue en ->YH ev ->
Yhsp en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D Root Fr site args x ls rt r y hp Here At Enter Run Flow Time(Stack&Tables&_)Ptr.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Tables as(h&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory y addr=memory x addr).
{ intros addr Above Below.
exact(YghA input ctxt s0 k en(set_locals ls(dec_clock x))ev bs hp addr r y D Root Visit(proj1 Stack)Fr Bs Ptr Lim Above Below Run Flow). }
split.
- intros addr[[L E]|[[L E]|[L E]]];apply Keep;lia.
- intros old' fresh' warm' _ _ _ Group row base len addr I Seg[Low End].
destruct(proj1 Group row I)as(Ready&Apart).
pose proof(Yka bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yet3 x hp row bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
destruct Ready as(Base&Width&Wide&Rep).
destruct(YcA x hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Upper).
apply Keep;lia.
Qed.
End Pre.
End QcHa.

Module QcHb.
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
Import List.
Import ListNotations.
Import Qar QY Qxk QU Qap QcHU QaY QdH Qfk QaL Qdn Qai QdG Qcg QJ Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHS QcHY QcHZ QcHa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcHb.

Module QcHc.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qd5 Qac Qad Qae.
Open Scope N_scope.


Import QaR Qad QVM Qn6 QmS.

Import QKq QbXP QCe.

Lemma Yhss {F}(x:state 64 F)bs tx msg fence first owns fence' first' hp:
Y7 x bs tx msg fence first owns ->Yo x hp ->
w2n tx+72<=w2n fence' ->w2n fence'<=w2n msg ->w2n msg+176<=w2n first' ->
w2n first'+88<=w2n hp ->Y7 x bs tx msg fence' first' owns.
Proof.
intros(h&os&fs&ws&H&Al&Max&BsTx&_&_&_&_&Rest)Ptr A B C D.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists hp,os,fs,ws;exact(conj Ptr(conj Al(conj Max(conj BsTx(conj A(conj B(conj C(conj D Rest)))))))).
Qed.
End QcHc.

Module QcHd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R.

Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Import QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qac QQx Q4y Qbh.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
reached prologue en site caller ->YN site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(Ydcb en caller site args msg(proj1 M)At Here
(YWs en ev msg E(Ycf en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(YdcW en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(Ydqm caller _ _ from(Ybd _ _ _ _ Msg)A)
|exact(Ydqm caller _ _ to(Ybd _ _ _ _ Msg)B)].
Qed.
Import Qbj QbYf QcHc QeC QaA QaI.
End QcHd.

Module QOE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qax Qak Qdh Qbl Qdv Qaw Qj4 QdG Qaf Qao QJ QbH QN.

Import extra.
Import Q9U Qacf QGw Qj3.
Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qdv.callees Ykh).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(YaG move_site dispatch_name)(functions guestAst)=true/\
excludes_site move_site dispatch_name Ykh=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(Yba(strlit "ev")112)(Seq YuK Ykh)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match YuK with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
YuK=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate Yi.


Local Lemma zero_test_entry {F}(s:state 64 F)body ls rt:
code s=Yi ->
QJ.entry_call(set_var(strlit "v")YI1 s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->
body=Yh guestFn_u256_is_zero/\FLOOKUP ls(strlit "a")=Some YI1.
Proof.
intros C(vs&Args&Lookup&_).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")YI1 s))[Var Local(strlit "v")]=Some[YI1]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _;split;reflexivity|discriminate Lookup].
Qed.

Local Lemma Yhst {F}(s caller:state 64 F)site:
code s=Yi ->eval s Yd9s=Some YI1 ->
reached guarded_transfer s site caller ->move_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_move_away_from_transfer_branch as(Closed&_).
destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb[One;One;One;One])Yd9s
(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s Yd9s=Some _|-_=>rewrite V in Eq;injection Eq as<- end.
destruct(Ya2 _ _ _ _ Rest)as[(<- & <-)|(p&u&Edge&Within)];[discriminate Move|].
cbv beta iota delta[guarded_transfer YuK prologue guestFn_frame_prologue Yh body]in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &_)end.
pose proof(YaT move_site dispatch_name Closed(Yh guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")YI1 s)))site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &Arg)end.
match goal with E:evaluate(Yh guestFn_u256_is_zero,?st)=_|-_=>
rewrite(Yd9t st Arg)in E;injection E as<- <- end.
destruct(Ya2 _ _ _ _ Within)as[(<- & <-)|(p' &u' &Branch&Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E;
destruct(decide(strlit "z"=strlit "z"))in E;[injection E as<-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;
pose proof(YaT move_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.

Theorem Yhsu {F}(en caller:state 64 F)site args ev msg:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->Yiw en msg ->
reached prologue en site caller ->YN site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag&Field& [->|Value]).
{ exact(Yfvo en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:move_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaT move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya2 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YWs en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Yba _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YCK en msg)in*.
destruct(Ya2 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya2 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s Yd9s=Some YI1).
{ unfold Yd9s;cbn[eval];rewrite(Ybd s(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached(if ?test then _ else _)_ _ _=>destruct test in After end.
+exact(Yhst s caller site Code V After Move).
+pose proof(YaT move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaT move_site dispatch_name Closed Ykh at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End QOE.

Module QcHe.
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
Import List.
Import ListNotations.
Import Qar QY Qxk QU Qap QcHU QaY QdH Qfk QaL Qdn Qai QdG Qcg QJ Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHS QcHY QcHZ QcHa Qaf QT QcHb QcHd QeC Qj3 QOE Qao QdX Qaq Qas Qaa QQ QaF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcHe.

Module QcHf.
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
Import List.
Import ListNotations.
Import Qar QY Qxk QU Qap QcHU QaY QdH Qfk QaL Qdn Qai QdG Qcg QJ Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHS QcHY QcHZ QcHa Qaf QT QcHb QcHd QeC Qj3 QOE Qao QdX Qaq Qas Qaa QQ QaF QcHe QdK Qer.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcHf.

Module QcHg.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbd QcF Qbb Qbj QaI QN Qaq Qas Qad Qbt QaW Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.

Import QaQ Qbk5 QhE Qb8 Qb9 Qbz Qap QZ QY.
Import List.
Import ListNotations.

Import QlS Qbp QaH QmS.

Import Qbk6 QBM QdH.
Lemma Yhsv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YH4 s t msg ->
forall base len addr,(YZ a base len \/YZ b base len) ->
YB base len addr ->memory t addr=memory s addr.
Proof.
intros((hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_) &
(floor&Access) &Links)(_&_&_&Keep).
destruct(YTG s hp floor ev msg old fresh warm a b _ Rows Group Access Links)as(-> &_).
destruct(Keep hp Ptr)as(stop&_&_&W).
specialize(W[a;b]Rows(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))).
intros base len addr[Seg|Seg]Word.
- exact(W a(or_introl eq_refl)base len addr Seg Word).
- exact(W b(or_intror(or_introl eq_refl))base len addr Seg Word).
Qed.
End QcHg.

Module QcHh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QbXS QbYV QbXP QbYd QbXO QT QCB QU QcR Qan Qaj Qu4 Qm5 QaC QbLu QQ QbT Qa8 Qe8 QbLw Qab Qai QdW Qaf QJ Qaa QN QdF QG Qaz Qby Qam Q1R QKq QCe QbYY QYh QbYZ.
Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Import Qbk6 Qbp Qad.
End QcHh.

Module QcHi.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R.

Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Import QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qac QQx Q4y Qbh.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
reached prologue en site caller ->YN site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(Ydcb en caller site args msg(proj1 M)At Here
(YWs en ev msg E(Ycf en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(YdcW en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(Ydqm caller _ _ from(Ybd _ _ _ _ Msg)A)
|exact(Ydqm caller _ _ to(Ybd _ _ _ _ Msg)B)].
Qed.
Import Qbj QbYf QcHc QeC QaA QaI.

Import Qbk6 QcHh QmU.
End QcHi.

Module QcHj.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEh Qs5 Qca QxE Qa9 Qbk QeL QaT Qc8 Qah QG Qaf QJ QQ QT QN Qaz Qby QaC QeE Qau Qaj QaI Qae QdG QmU QdF Qm5 QY QgZ Qa8 QcE.
Open Scope N_scope.
Local Opaque evaluate.

Import QeC Qan.


Import QmE.
Definition Yhsw {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,
Ybu en bs pl rows n bo arr tx log builder msg fence first/\
w2n YG<=w2n bs/\Yj en msg 16=panSem.Word sender/\
Yj en msg 32=panSem.Word recipient/\
(YcL bs sender \/YiF en bs tx msg fence first sender) /\(YcL bs recipient \/YiF en bs tx msg fence first recipient) /\
Yaj bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)).

Definition Yhsx {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,
Ybu en bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
Yj en msg 16=panSem.Word sender/\Yj en msg 32=panSem.Word recipient/\
(YcL bs sender \/YiF en bs tx msg fence first sender) /\(YcL bs recipient \/YiF en bs tx msg fence first recipient).

Theorem Yhsy input ctxt s0 k en msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue en ->Yhsx en msg ->Yhsw en msg.
Proof.
intros D start At(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&recipient&
Live&Journal&From&To&Sender&Recipient).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good prologue_requires_initialization At)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Msg&Bound&B&T&_).
destruct(YCd input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(buf&G&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
exists block,pl,rows,n,bo,arr,tx,j,builder,fence,first,sender,recipient.
split;[exact Live|split;[exact Sponge|split;[exact From|split;[exact To|split;[exact Sender|split;[exact Recipient|]]]]]].
split;[split;lia|split;[rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key|]].
split;[lia|split;[exact BeforeTx|split]].
- rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J.
- rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap.
Qed.
End QcHj.

Module QcHk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QaA QgG Qbg QY QT QbLa QbLd Qb06 Qax QdI Qain QQ Qa8 Qdv Qe8 Qab QdW QGU Qaf Qao QacM QJ QeI Qag QaI QN Qaq Qbk6 Qbk9 Qbk8 Qbk7 Qaz Qby QaQ Qad Qee Qam QlF QaW QB9.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yuk:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdv.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yuk,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem Yhsz {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->
YH4 en caller msg.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.

set(P:=fun s=>YH4 en s msg).
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Cov;exact(YNV en s t msg Cov(YguA s t msg(f_equal fst Data)(f_equal snd Data)Dom Byte)). }
assert(Seed:P en)by exact(YguD en en msg eq_refl).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\YbW s bs tx/\YbY s tx/\
(forall spec,List.In spec tx_rows ->YfW s tx spec) /\
(forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,YB msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(YzE s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yj t tx off=Yj s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(YhD s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YA6 s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydcc clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydk _(@YbQ F 10)p Good s t r
(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbQ F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcF s t(strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YS9 en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).

pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y0H en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
refine(YNV en z t msg(Same s z eq_refl eq_refl eq_refl Live)_).
refine(YguC z t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)
storage_mark_row tab key(n2w 1)ret Tables _(or_introl(conj MemberMark Field))
(path_mapped _ _ _ _ Map Entered)T K V Run).
right;auto.
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcF s t(strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yuk z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YS9 en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym3 en z clear_storage Yuk
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YfuN z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(Yjp z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).

exact(YNV en z t msg(Same s z eq_refl eq_refl eq_refl Live)
(YguG z t bs pl rows n bo arr tx log builder msg fence first hp hp(YE bs)64
Tables Ptr Stop(N.le_refl _)Buffer(proj2 Order)Domain Byte Writes)).
Qed.
End QcHk.

Module QcHl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QY QT QU QZ QQ Qn6 Qkk QlP QaI QN Qaq Qas QfZ Qbk6 QaQ Qad Qbt QaW.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import lemmas.
Local Opaque evaluate Yi.
Theorem Yht0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec dst ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->
Yj s tx(record_offset spec)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YH4 s t msg.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T Run.
destruct(Ybl s tx _ _ spec Tx Member)as(pre&target&post&Fresh& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.

assert(U:List.In target(front++target::tail))by apply in_elt.
pose proof(YvG s t target hp ret(proj1(proj1 Gr target U))(proj1 M)T Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(conj Domain(conj Byte(conj _ _))).
{ intros i Off;apply Keep;intros(c&k&Hit& [Lo Hi]).
assert(Owner:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
pose proof(proj2(proj1 Gr target U)_ _ c k Owner Hit)as Sep.
unfold YU in Sep;rewrite Yq in Lo,Hi by(pose proof(w2n_lt hp);lia);lia. }
intros h H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Stop:Yo t hp)
by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact Ptr).
exists hp;split;[exact Stop|split;[apply N.le_refl|]].
intros ws Binding Live r InR b len a Seg Cell.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(Yhp s hp hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R.
assert(Ne:Yx target<>Yx r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yx front)(map Yx tail)(Yx target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }

apply Keep;intros(c&k&Hit& [Lo Hi]).
pose proof(proj2 Gr target r U R Ne b len c k Seg Hit)as Sep.
unfold YU in Sep;unfold YB in Cell;lia.
Qed.
End QcHl.

Module QcHm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import QaA QY QT QSg QaC QgO QQ QQq Qab Qbs QJ QeI Qazx QaI Qbk6 QcHl Qbk9 Qbk8 QaQ Qee QlF QaW.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem Yht1 {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
YH4 s t msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YW7 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yect clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&
hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YguA s t msg(f_equal fst Early)(f_equal snd Early)Domain Byte).
- assert(Frame:Yxi s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTo s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).

refine(YNV s z t msg _(YNV z last t msg _(YguD last t msg Exit))).
+exact(YguG s z bs pl rows n bo arr tx log builder msg fence first hp stop log YJ Layout Ptr Stop(proj1 Span)
Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia))).
+exact(Yht0 z last bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab value
Tables Member Slot(path_mapped _ _ _ _ Map Seen)T Eval).
Qed.
End QcHm.

Module QcHn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QbXS QbYX QbXP QY QT QbLd QaC QQ Qa8 QGU QeI Qac Qag QaI Qaz QbLi Qby QaQ Qee QlF QaW QB9 QKq QCe QbYY QYh QbYZ.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).

Import Qbk6 Qbk8 QcHk QcHm.
Theorem Yht2 {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
YH4 en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfuj en t ret(proj1 Map)Run)
as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YguA en t msg(f_equal fst Early)(f_equal snd Early)Domain Byte).
- destruct(YS9 en caller(YH5)(strlit "jdel")Y6f
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym3 en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).

refine(YNV en caller t msg _(YNV caller z t msg(YguD caller z msg Entry)
(YNV z last t msg _(YguD last t msg Exit)))).
+exact(Yhsz en caller YH5(strlit "jdel")Y6f
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(Yht1 en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval).
Qed.
End QcHn.

Module QcHo.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbYa Qhh QbeW Qb6 QKq QT QbKq QU QaC QQ Qa8 Qab QGU QeI Qac Qag Qeu QbLk QbLj QaI QN Qaq Qaz Qby QaQ Qee QlF QaW QB9.
Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Import QmE QbkA Qbk6 Qbk8 QcHn.
Theorem Yht3 {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya en(strlit "addr")ca ->YiF en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec) /\
Yb6 en t bs tx msg fence first/\
YH4 en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec) /\
Yb6 en st bs tx msg fence first/\
YH4 en st msg).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Warm);split.
- exact(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(YuP u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
exact(YNV en u v msg Warm(YguA u v msg(f_equal fst Data)(f_equal snd Data)Dom Byte)). }
assert(Writers:Yxc commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Warm).
pose proof(Ym3 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YguI en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr(Yqh en u _ _ _ _ _ _ Pass CK)Eval)
as(New&NewIndexes&NewOrder&NewLinks&Own&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
exact(YNV en u v msg Warm KeepMessage).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y3O u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgUR u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
exact(YNV en u v msg Warm(Yht2 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
exact(YZV en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(YguD en en msg eq_refl))))))).
Qed.
End QcHo.

Module QcHp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbYa QbYb QbXP QY QT QbLe QU QaC QQ Qa8 Qab QGU QJ QeI Qac Qag Qeu QbLk QbLj QaI QJI QN Qas Qaz Qby QaQ Qad Qee QlF QaW QB9 QKq QCe QbYY QYh QbYZ.
Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Import Qbk6 Qbk9 QcHn.
Theorem Yht4 {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->
reached jset before(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybe z hp row ->
Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YMI z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
YH4 en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec) /\
YH4 en st msg).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(YNV en u v msg Cov(YguA u v msg(f_equal fst Data)(f_equal snd Data)Dom Byte)))))).
- apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yxc commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym3 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yfub en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YNV en u v msg Cov _))))).

exact(YguH en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y3O u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YNV en u v msg Cov _))))).
exact(Yht2 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(YZV en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(YguA en en msg eq_refl eq_refl eq_refl eq_refl))))))
as(_&_&_&_&Cov);exact Cov.
Qed.
End QcHp.

Module QcHq.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QbYc QbXP QbYR QT QEP QCB QU QaC QQ Qa8 Qab QJ QeI QaI QdF Qaz Qby Qee QlF QaW QB9 QbLm QKq QCe QbYY QYh QbYZ.
Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).

Import Parameters.

Import Qbk6 QcHp.
Theorem Yht5 {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya en(strlit "addr")address ->Yow tx address ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
YH4 en t msg.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(Yht4 en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx1 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QcHq.

Module QcHr.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbYa QbYd Qhh QbhL QbeX QbeW QbYR QKq QT QCB QU QaC QQ Qa8 Qab QGU QJ QeI Qac Qag Qeu QbLk QbLj QaI QN QdF Qaz Qby QaQ Qee QlF QaW QB9 QbLm.
Open Scope N_scope.


Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).


Import Qbk6 QmE QcHo QcHq Qb6.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).


Import Parameters.

Theorem Yht6 {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(Yow tx sender \/YiF z bs tx msg fence first sender) ->
(Yow tx recipient \/YiF z bs tx msg fence first recipient) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\Yb6 z t bs tx msg fence first/\YH4 z t msg.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym3 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\
(Yow tx key \/YiF z bs tx msg fence first key)).
{ destruct(YMQ en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgU6 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgUU z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.

exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))
(conj(fun X V=>proj1(proj2 Step X V))(Yht5 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run))).
- destruct(Yht3 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New&NewIndexes&NewFloor&NewLinks&Keep&Warm).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep Warm)).
Qed.
End QcHr.

Module QcHs.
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
Import Qeb QaB Qcw Qar QY QT QU Qan QZ Qaj QO4 QUm QM8 Qg6 QOd QQ QbT QsN QnT QMe Q47 Qab Qai QiL QJ Qgr Qac Qn6 Qaa QqP QaI QmS QMy QN QG Qbk6 Qbk8 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Yht7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YH4 s t msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&Warm&Gr&_)H P Le D B Keep.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(conj D(conj B(conj _ _))).
- intros off[->| ->];unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg[Low End].
assert(Same:ws=warm)by(exact(Yhp s hp hp msg _ _ _ Binding Warm Live(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as(Ready&Apart).
pose proof(Yka bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yet3 s hp r bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
pose proof(YPB s hp r base len Ready Seg).
apply Keep;lia.
Qed.

Lemma Yht8 {F}(origin s t:state 64 F)(bs tx msg:word 64):
Yl t=Yl s ->YH4 origin s msg ->YH4 origin t msg.
Proof. intros E I;exact(YNV _ _ _ _ I(YguD _ _ _ E)). Qed.

Lemma Yht9 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:
let RM:=fun x=>Yam x bs pl rows n bo arr tx log builder msg fence first in
RM s ->account_key_phase phase s tx addr ->mapped s ->Ya s(strlit "addr")addr ->
evaluate(YdX 8 "addr",s)=(None,t) ->
YH4 origin s msg ->
(RM t/\YH4 origin t msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run Init.
assert(Post:RM t/\YZo t tx/\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A&Hi&Fit)|Heap].
- destruct(Ydbn s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt&At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(YdcP phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt&At).
split;[exact Rt|destruct phase].
+split;[|intro E;right;exact At]. destruct At as(h&r&H&S&Tr&W&_);exists h,r;auto.
+split;[exact At|discriminate]. }
destruct Post as(R&PostIndex&Repeat).
refine(conj(conj R _)Repeat).

exact(YNV _ _ _ _ Init(YguE s t bs pl rows n bo arr tx log builder msg fence first addr R0 M K Run)).
Qed.

Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>YH4 origin x msg).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t/\Pin t.

Lemma YhtA(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Yht8 origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycl s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(Yif s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcL mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(Yht8 origin s mark bs tx msg Entry Init)as Pm.

pose proof(YNV _ _ _ _ Pm(YguF mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Mm Write))as Pz.
destruct(Witness before done_ ret AtWitness(Ycl marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)
Read(Yht8 origin marked before bs tx msg Next Pz))as(_&End).
exact(Yht8 origin done_ t bs tx msg Exit End).
Qed.

Lemma YhtB(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmO(Yh guestFn_get_account_optional)).
destruct(YaD(YdX 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yht9 origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A&PhaseU).
pose proof(proj1 A)as Ru.
pose proof(YZs s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Yht8 origin u t bs tx msg Same(proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycl u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(Yht9 origin mark marked bs pl rows n bo arr tx log builder msg fence first key false
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM(Yht8 origin u mark bs tx msg Entry(proj2 A)))as(C&_).
pose proof(YZs mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yif u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YhtA marked last key value AtBlock(proj1 C)BlockZ
(YDr mark marked key AddrM MarkM)Read(proj2 C))as D.
exact(Yht8 origin last t bs tx msg Exit D).
Qed.
End Account.

Theorem YhtC origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YH4 origin s msg ->YH4 origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YhtB bs pl rows n bo arr tx log builder msg fence first origin
(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].

exact(YNV _ _ _ _ I(Yht7 x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn(proj1 Span)Dom Be Keep)).
Qed.
End QcHs.

Module QcHt.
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
Import Qjl QbYV QbqK QbYZ QT QU Qan Qm5 QgL QbT QnT Q47 Qai QJ Qaa Qbj QaI QN QdF QG Qbk6 Qbk8 QcHs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation account:=(Yh guestFn_get_account).
Theorem YhtD input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start account s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->Ya s(strlit "addr")key ->YcL bs key ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
YH4 s t msg.
Proof.
intros D start At U P Run Time Floor Addr Range(R&Ix&_&Links).
assert(Mode:Yd5 s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(YfZ s bs tx key Ix Mode)as(Tx&Bl).

set(Tables:=fun u:S=>Yam u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u/\YH4 s u msg).
refine(proj2(YLL input ctxt initial k account s s t ret Q D At
(reached_root _ _)(conj R(YguD s s msg eq_refl))_ _ _ _ Run)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh63 bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(Yht8 s u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YH0 u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(YNV _ _ _ _ Read(Yht7 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After(proj1 Span)Dom Byte(fun a _=>Keep a))).
- intros en last rv Here Fr Ad(L&Read)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ At Here)as Visit.
pose proof(account_key_phase_frame true s en tx key Fr Tx)as Te.
pose proof(Yif s en bs key Fr Bl)as Be.
split.
+exact(proj1(YgUO input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L _ L)).
+exact(YhtC s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L Read).
Qed.
End QcHt.

Module QcHu.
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
Import Qeb QbXm QbbV QT QU Qan Qaj QOd QQ QbT Qab Qai QJ Qnx Qaa QaI QMy QN Qas QG QaQ Qbt QaW QY Qad QbqJ QbqK Qbqc QbqM Qbqf Qgr Qac Qbj QFX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Qbk6 Qbk8 QcHs.
Theorem YhtE origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,Ye2 s tx 8 20 key ->Ye2 s bs 72 20 key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YH4 origin s msg ->YH4 origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(Y77 bs pl rows n bo arr tx log builder msg fence first
(Yh guestFn_get_account_optional)s Ms(fun x=>YH4 origin x msg)_ _ _ _ s t key ret
(reached_root _ _)RM Kp Kb Ka Run Init)).

- intros x y R E I;exact(Yht8 origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
exact(YNV _ _ _ _ I(YguE x y bs pl rows n bo arr tx log builder msg fence first addr R Mx A Mark)).
- intros x y addr v R T Mx Kx A Mark I.
exact(YNV _ _ _ _ I(YguF x y bs pl rows n bo arr tx log builder msg fence first v R Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].

exact(YNV _ _ _ _ I(Yht7 x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn(proj1 Span)Dom Be Keep)).
Qed.
End QcHu.

Module QcHv.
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
Import Qjl QbYV QbqK QbYZ QT QU Qan Qm5 QgL QbT QnT Q47 Qai QJ Qaa Qbj QaI QN QdF QG Qbk6 Qbk8 QcHs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation account:=(Yh guestFn_get_account).
Import QcHu QbhJ Qnx.
Theorem YhtF input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start account s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye2 s tx 8 20 key ->Ye2 s bs 72 20 key ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
YH4 s t msg.
Proof.
intros D start At U P Run Time Floor Addr Tx Bl(R&Ix&_&Links).
set(Tables:=fun u:S=>Yam u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u/\YH4 s u msg).
refine(proj2(YLL input ctxt initial k account s s t ret Q D At
(reached_root _ _)(conj R(YguD s s msg eq_refl))_ _ _ _ Run)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh63 bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(Yht8 s u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YH0 u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(YNV _ _ _ _ Read(Yht7 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After(proj1 Span)Dom Byte(fun a _=>Keep a))).
- intros en last rv Here Fr Ad(L&Read)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ At Here)as Visit.
pose proof(YnC s en tx 8 20 key Fr Tx)as Te.
pose proof(YnC s en bs 72 20 key Fr Bl)as Be.
split.
+exact(proj1(YgpH input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L _ L)).
+exact(YhtE s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L Read).
Qed.
End QcHv.

Module QcHw.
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
Import Qjl QbXS QbXP Qhh QbeZ QbXO QCe QbhJ QKq QT QU Qax Qan Qcs QbN Qu4 QbT Qft Qai QfO Qaf QJ Qag Qcq Qaa QN QdF QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QmE.
Theorem YhtG input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
Tables s ->Ya s(strlit "addr")ca ->YiF s bs tx msg fence first ca ->
w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t/\YrJ s t bs tx msg fence first/\YgR8 s t tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\YrJ s u bs tx msg fence first/\YgR8 s u tx msg).
refine(YLL input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(conj(YvF s s bs tx msg fence first eq_refl)(YgRA s s tx msg eq_refl)))_ _ _ _ Call).
- intros u w Frame(L&Own&Msg).
split;[exact(Yel u w bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
exact(conj(Yp2 s u w bs tx msg fence first Own(YvF u w bs tx msg fence first Frame))
(YgR9 s u w tx msg Msg(YgRA u w tx msg Frame))).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Own&Msg)F.
pose proof(Yr0 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)as Post.
split;[exact Post|split;[exact(Yp2 s u w bs tx msg fence first Own(Yxt u w bs tx msg fence first hp next F))|]].
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
exact(YgR9 s u w tx msg Msg(YgRC u w bs pl rows n bo arr tx log builder msg fence first hp Live
(proj1 Post)Before Dom Byte(fun a _=>Keep a))).
- intros en last rv At Fr Ad(L&Own&Msg)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(Ygu4 en bs tx msg fence first ca(Yqh s en _ _ _ _ _ _(fun X V=>proj1(Own X V))Key)
(proj1(proj2 L)))as(Tx&Bl).
destruct(Ygi0 input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New&Words).
split;[exact New|split].
+exact(Yp2 s en last bs tx msg fence first Own(YgpH input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L))).
+exact(YgR9 s en last tx msg Msg(proj2(YgpG input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)))).
Qed.
End QcHw.

Module QcHx.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QbXS QbYV QbXP QbhK Qhh QbhM Qbex QbXO QbYZ QCe Qb6 QKq QT QCB QU QcR Qan Qaj Qu4 Qm5 QaC QQ QbT Qa8 Qe8 QbLw Qab Qai QdW Qaf QJ Qaa QN QdF QG Qaz Qby Qam Q1R.
Open Scope N_scope.


Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.

Import Qbp Qad Qbk6 Qbk8 QmE QcHr QcHt QcHv QcHw.
Theorem YhtH input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiF en bs tx msg fence first sender) ->
(YcL bs recipient \/YiF en bs tx msg fence first recipient) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
R fin/\Yb6 en fin bs tx msg fence first/\YH4 en fin msg.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ Yb6 en x bs tx msg fence first/\YH4 en x msg).
assert(Range:forall addr,YcL bs addr ->Yow tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }

apply(YfvX en fin P value M(conj Live(conj(fun X V=>V) (YguD en en msg eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Pass&Word).
refine(conj(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)(conj _ _)).
+intros X V;exact(proj1(YgRK x y bs tx msg fence first Same Domain Byte X(Pass X V))).
+exact(YNV en x y msg Word(YguA x y msg(f_equal fst Same) (f_equal snd Same)Domain Byte)).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Pass&Word)Frame Upper _ _.
refine(conj(Yr0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)(conj _ _)).
+intros X V;exact(proj1(Yxt x y bs tx msg fence first hp top Frame X(Pass X V))).
+refine(YNV en x y msg Word(YguB x y msg hp top Frame _)).
destruct Tables as(h&_&_&_&Ptr&_&_&_&_&_&End&Limit&_).
unfold Yo in Ptr;rewrite(table_heap_before _ _ _ _ Frame)in Ptr;injection Ptr as<-;lia.
- intros site args Here x body ls rt r y At(Tables&Pass&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb6 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(Pass X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/YiF z bs tx msg fence first key)).
{ destruct(YQ9 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yqh en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yqh en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).

assert(Out:R y/\Yb6 z y bs tx msg fence first/\YH4 z y msg).
{ destruct Safe as[K|K].
- destruct(YZ6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
exact(conj Post(conj Own(YhtD input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz))).
- destruct(YhtG input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
destruct(Ygu4 z bs tx msg fence first key K(proj1(proj2 Tz)))as(Tx&Bl).
exact(conj Post(conj(fun X V=>proj1(Own X V))(YhtF input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr Tx Bl Tz))). }
destruct Out as(Post&Own&Warm).
exact(conj Post(conj(fun X V=>Own X(Oz X V))(YNV en x y msg Word
(YNV x z y msg(YguD x z msg eq_refl)Warm)))).
- intros u last rv Seen(Ready&Pass&Word)Run.
assert(Lift:forall key,YcL bs key \/YiF en bs tx msg fence first key ->
Yow tx key \/YiF u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yqh en u _ _ _ _ _ _ Pass K)]. }
destruct(Yht6 en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New&Own&Upper).

exact(conj New(conj(fun X V=>Own X(Pass X V))(YNV en u last msg Word Upper))).
Qed.
End QcHx.

Module QcHy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R.

Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Import QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qac QQx Q4y Qbh.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
reached prologue en site caller ->YN site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(Ydcb en caller site args msg(proj1 M)At Here
(YWs en ev msg E(Ycf en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(YdcW en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(Ydqm caller _ _ from(Ybd _ _ _ _ Msg)A)
|exact(Ydqm caller _ _ to(Ybd _ _ _ _ Msg)B)].
Qed.
Import QbYf QeC QaA.

Import Qbk6 QcHh QmU.

Import QmE QcHx QcHj QcHc Qb6 QD6 QaI Qbj QaR Qad.
Lemma YhtI {F}(x y:state 64 F)bs tx msg fence first owns fence' first' other:
YH4 x y msg ->Yb6 x y bs tx msg fence first ->
Y7 x bs tx msg fence first owns ->
Y7 x bs tx msg fence' first' other ->
Y7 y bs tx msg fence' first' other.
Proof.
intros(_&_&_&Cov)Rel(hp&_&_&_&Ptr&_&_&_&T&Fm&M&B&_)X.
pose proof X as(h&_&_&_&H&_&_&_&T' &Fm' &M' &B' &_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(Cov hp Ptr)as(stop&Stop&Span&_).
pose proof(Yhss x bs tx msg fence' first' other fence first hp X Ptr T Fm M B)as Y.
exact(Yhss y bs tx msg fence first other fence' first' stop(Rel other Y)Stop T' Fm' M' ltac:(lia)).
Qed.
Theorem YhtJ input ctxt s0 k lower en ev msg site args x ls rt rv y
bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->YF en ev ->YH ev ->
Yj en ev 112=panSem.Word msg ->Yhsx en msg ->
YN site(strlit "move_ether")args ->reached prologue en site x ->
QJ.entry_call x(strlit "move_ether")args move ls rt ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->
lower<=clock y ->Yam x bs pl rows n bo arr tx log builder msg fence first ->
Yam y bs pl rows n bo arr tx log builder msg fence first/\
YH4 x y msg.
Proof.
intros D start U P Pro Ev Fr Msg Index Here Visit Enter Run T Original.
destruct(Yhsy input ctxt s0 k en msg D Pro Index)
as(block&pl' &rows' &n' &bo' &arr' &transaction&journal&builder' &fence' &first' &sender&recipient&
Live&Sponge&From&To&SR&RR&Order&Buffer&Before&After&Journal&Cap).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en x site args move ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y7U en x site args move ls rt ev msg sender recipient Me Visit Here Ev
(Ycf en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(_&Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock x))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs x=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(J:FLOOKUP(globals m)(strlit "journal")=Some(ValWord journal))by(now rewrite G).
assert(Buf:FLOOKUP(globals m)sk_key=Some(ValWord(YE block)))by(now rewrite G).
assert(Cap':FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(now rewrite G).

assert(Lift:forall key,YcL block key \/YiF en block transaction msg fence' first' key ->
YcL block key \/YiF m block transaction msg fence' first' key).
{ intros key[K|K];[now left|right;refine(Yqh en m _ _ _ _ _ _ _ K)].
intros X H;exact(YR3 en m _ _ _ _ _ X H Same Dom(reached_byte_order _ _ _ _ Visit)). }
destruct(YhtH input ctxt s0 k m y rv lower block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' sender recipient D At Initial U P Run T Sponge Sender Recipient(Lift _ SR)(Lift _ RR)Order Buf Before After J Cap')as(_&Pass&Warm).
pose proof(proj1 Initial)as(_&_&_&_&_&_&_&_&_&_&_&_&B&Tx&_).
pose proof Original as(hp&_&_&_&H&A&L&_&_&_&_&_&B0&Tx0&_).
change(globals m)with(globals x)in B,Tx;rewrite B0 in B;rewrite Tx0 in Tx;injection B as<-;injection Tx as<-.

split.
- refine(YhtI m y bs tx msg fence' first'
(YS bs pl' rows' n' bo' arr' tx journal builder' fence' first')fence first
(YS bs pl rows n bo arr tx log builder fence first)Warm Pass(proj1 Initial)_).
exact(YVb x m _ _ _ _ _ _ _ _ _ _ _ _ hp hp Original H H A(conj(N.le_refl _)L)
eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).

- exact(YNV x m y msg(YguA x m msg eq_refl eq_refl eq_refl eq_refl)Warm).
Qed.
End QcHy.

Module QcHz.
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
Import List.
Import ListNotations.
Import Qar QY Qxk QU Qap QcHU QaY QdH Qfk QaL Qdn Qai QdG Qcg QJ Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHS QcHY QcHZ QcHa Qaf QT QcHb QcHd QeC Qj3 QOE Qao QdX Qaq Qas Qaa QQ QaF QcHe QdK Qer QcHf QcHg QcHi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcHj QcHy Qbk6.
End QcHz.

Module QcI0.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbI Qfa QwM Q1W QvI Qai QbH Qav QjW QA4 QdQ Qfc QVi QiT QbF QY QbE QcI QCW QU QZ QaL QbD QlR QdG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qgp.
Definition opened_child_layout {F}(t:state 64 F)child:=
YH child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Import QacJ QY QaF.
Theorem YhtK input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]
Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall m,Ya x(strlit "msg")m ->
Yj t child 112=panSem.Word m/\w2n m+176<=scratchStart/\
YF t child/\exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yfs en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWn en t _ Run)as Strict.
pose proof(Y3l start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ Site),Y9X in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Ye9 v(eq_sym Shape))as[msg ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&msg&Arg&Msg).
destruct(YbdW start x msg C Site Arg)as(proc&Clock&At&Ptr&_).
assert(Ord:clock en<=clock x)by(unfold en;cbn[clock set_locals dec_clock set_clock];lia).
pose proof(YcSO start proc msg(lower+1)M(YLH start(lower+1)M B U P)
ltac:(lia)At Ptr)as Extent.
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
intros m Mx;unfold Ya in Mx,Arg;rewrite Mx in Arg;injection Arg as<-.
destruct(Yd9D en t parent(n2w 0)m _ Me Arena Extent Ev Cur Kind Msg Run)
as(ev&rec&E&Active&Current&Gap&Cells&Value&_).
injection E as<-;exact(conj Value(conj Extent(conj Active(ex_intro _ rec(conj Current Gap))))).
Qed.
End QcI0.

Module QcI1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Import QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai Qav QbT.

Import QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag.


 
Import Qer QoF QnX.

Import QazL Qfa QCW QcI0 Qfc QgH Qcg QaE Qat QcZ.

Import Qae QmE QcHj Qu4 Qbp Qad QCe Qbh QdF Qm5 Qac.
Lemma YhtL {F}(s en:state 64 F)msg:
globals en=globals s ->memaddrs en=memaddrs s ->be en=be s ->
(forall a,w2n a+8<=scratchStart ->memory en a=memory s a) ->
Yhsx s msg ->Yhsx en msg.
Proof.
intros G D B Keep(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&recipient&
(R&Ix&Fl&Links) &J&From&To&SR&RR).
pose proof R as(hp&old&fresh&warm&Ptr&A&Limit&_&_&_&Mf&Fh&_).
assert(Frame:table_heap_frame s en hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite G|exact A|split;[apply N.le_refl|exact Limit]|now rewrite G|now rewrite G|exact D|exact B|].
intros q Low;apply Keep;change(w2n Yz)with scratchStart in Limit;lia. }
assert(Lift:forall key,YcL bs key \/YiF s bs tx msg fence first key ->
YcL bs key \/YiF en bs tx msg fence first key).
{ intros key[K|K];[now left|right;refine(Yqh s en _ _ _ _ _ _ _ K)].
intros X H;exact(proj1(Yxt s en bs tx msg fence first hp hp Frame X H)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,recipient.
refine(conj(Yr0 s en bs pl rows n bo arr tx log builder msg fence first hp hp R Ix Fl Links Frame)
(conj _(conj _(conj _(conj(Lift _ SR)(Lift _ RR)))))).
- now rewrite G.
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact From|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact To|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcI1.

Module QcI2.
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
Import List.
Import ListNotations.
Import Qar QY Qxk QU Qap QcHU QaY QdH Qfk QaL Qdn Qai QdG Qcg QJ Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHS QcHY QcHZ QcHa Qaf QT QcHb QcHd QeC Qj3 QOE Qao QdX Qaq Qas Qaa QQ QaF QcHe QdK Qer QcHf QcHg QcHi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcHj QcHy Qbk6 QcHz QcI1 Qbi Qbh.
End QcI2.

Module QcI3.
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
Import List.
Import ListNotations.
Import Qar QY Qxk QU Qap QcHU QaY QdH Qfk QaL Qdn Qai QdG Qcg QJ Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHS QcHY QcHZ QcHa Qaf QT QcHb QcHd QeC Qj3 QOE Qao QdX Qaq Qas Qaa QQ QaF QcHe QdK Qer QcHf QcHg QcHi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcHj QcHy Qbk6 QcHz QcI1 Qbi Qbh QPY QaU Q8M QgI Qbg QcD Qdk QdP Qbw QQv Qap Qd9 QaG QaK Qak QY QU Qce Qah Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Import QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai Qav QbT.

Import QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag.


 
Import Qer QoF QnX.

Import QazL Qfa QCW QcI0 Qfc QgH Qcg QaE Qat QcZ.

Import QcI2.
End QcI3.

Module QcI4.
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
Import List.
Import ListNotations.
Import Qar QY Qxk QU Qap QcHU QaY QdH Qfk QaL Qdn Qai QdG Qcg QJ Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHS QcHY QcHZ QcHa Qaf QT QcHb QcHd QeC Qj3 QOE Qao QdX Qaq Qas Qaa QQ QaF QcHe QdK Qer QcHf QcHg QcHi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcHj QcHy Qbk6 QcHz QcI1 Qbi Qbh QPY QaU Q8M QgI Qbg QcD Qdk QdP Qbw QQv Qap Qd9 QaG QaK Qak QY QU Qce Qah Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Import QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai Qav QbT.

Import QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag.


 
Import Qer QoF QnX.

Import QazL Qfa QCW QcI0 Qfc QgH Qcg QaE Qat QcZ.

Import QcI2 QcI3 QZr Qud.
End QcI4.

Module QcI5.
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
Import List.
Import ListNotations.
Import Qar QY Qxk QU Qap QcHU QaY QdH Qfk QaL Qdn Qai QdG Qcg QJ Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHS QcHY QcHZ QcHa Qaf QT QcHb QcHd QeC Qj3 QOE Qao QdX Qaq Qas Qaa QQ QaF QcHe QdK Qer QcHf QcHg QcHi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcHj QcHy Qbk6 QcHz QcI1 Qbi Qbh QPY QaU Q8M QgI Qbg QcD Qdk QdP Qbw QQv Qap Qd9 QaG QaK Qak QY QU Qce Qah Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Import QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai Qav QbT.

Import QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag.


 
Import Qer QoF QnX.

Import QazL Qfa QCW QcI0 Qfc QgH Qcg QaE Qat QcZ.

Import QcI2 QcI3 QZr Qud QcI4.
End QcI5.

Module QcI6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QkP QbZW Qb6 QY QrX Qm5 Q1O QeI Qb9 QVm Qnx QaI QaR Qas QaQ Qad Qbt QaW.
Open Scope N_scope.





Import Qbj Qa5 QmE Qb2 QdA Qaq QMD.
Lemma YhtM {F}(s:state 64 F)bs tx msg fence first addr owns:
aligned 3 addr ->Yb5 20 owns addr ->Y7 s bs tx msg fence first owns ->
YiF s bs tx msg fence first addr.
Proof.
intros Al(Size&Cover)(hp&old&fresh&warm&Ptr&A&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tx&W&Gr&ND&Bounds).
split;[exact Al|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
assert(Lane:forall j,j<20 ->j mod 8=0 ->
exists b len,owns b len/\w2n b<=w2n addr+j/\w2n addr+j+8<=w2n b+len).
{ intros j J Mod.
destruct(Cover _(ex_intro _ j(conj J eq_refl)))as(b&len&O&L&H).
exists b,len;split;[exact O|].
rewrite(Yns addr 20 j Size J)in L,H.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate)).
pose proof(N.div_mod j 8 ltac:(discriminate)).
pose proof(N.div_mod(w2n addr+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n addr+j)8 ltac:(discriminate));lia. }
destruct(Lane 0 ltac:(lia)eq_refl)as(b0&l0&O0&L0&H0).
destruct(Lane 8 ltac:(lia)eq_refl)as(b1&l1&O1&L1&H1).
destruct(Lane 16 ltac:(lia)eq_refl)as(b2&l2&O2&L2&H2).
exists(fun p len=>p=addr/\len=24);split;[|auto].
exists hp,old,fresh,warm.
refine(conj Ptr(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tx(conj W(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&Apart);split;[exact R|].
intros b len c k[-> ->]Seg.
pose proof(Apart _ _ c k O0 Seg);pose proof(Apart _ _ c k O1 Seg);pose proof(Apart _ _ c k O2 Seg).
destruct R as(Base&_&Wide&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Wide c k Seg)as(_&SizeK&_).
unfold YU in*;lia.
- intros b len[-> ->];pose proof(Bounds _ _ O0);pose proof(Bounds _ _ O2);lia.
Qed.
End QcI6.

Module QcI7.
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
Import List.
Import ListNotations.
Import Qar QY Qxk QU Qap QcHU QaY QdH Qfk QaL Qdn Qai QdG Qcg QJ Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHS QcHY QcHZ QcHa Qaf QT QcHb QcHd QeC Qj3 QOE Qao QdX Qaq Qas Qaa QQ QaF QcHe QdK Qer QcHf QcHg QcHi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcHj QcHy Qbk6 QcHz QcI1 Qbi Qbh QPY QaU Q8M QgI Qbg QcD Qdk QdP Qbw QQv Qap Qd9 QaG QaK Qak QY QU Qce Qah Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Import QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai Qav QbT.

Import QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag.


 
Import Qer QoF QnX.

Import QazL Qfa QCW QcI0 Qfc QgH Qcg QaE Qat QcZ.

Import QcI2 QcI3 QZr Qud QcI4.

Import alignment.
Import QcI5 QcI6 QcHc QHa QaW Qee QlF Qg6 Qad.
End QcI7.

Module QcI8.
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
Import List.
Import ListNotations.
Import Qar QY QT Qxk QU QnP Qap QaM Qg6 QcHK QcI7 QaY QdH QdX Qud Qfk QaL Qdn Qdk QdG Qcg Qj3 Qao QJ Qbw Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHj Qee QlF QaW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qct.
End QcI8.

Module QAi.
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
Import List.
Import ListNotations.
Import Qar QY QT Qxk QU QnP Qap QaM Qg6 QcHK QcI7 QaY QdH QdX Qud Qfk QaL Qdn Qdk QdG Qcg Qj3 Qao QJ Qbw Qac Qag QCW Qb7 Qa7 Qfa Qfc QgH QqR QN QG QcHj Qee QlF QaW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qct.

Import QcI8 QEH QcHA.

Import QQ Qaj QcH9 Qau Qai.
Definition YhtN(start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
Y4u start pre m env first lower bs pl rows n bo arr ws cells ->
YcG pre bs/\(Yaw m ->Yaw env).
End QAi.

Module QcI9.
Import Lia.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG Qai Qcm QJ QN Qaj QbI Qap QaL QaF Qaa Qbe Qa4 QbB QcO QaM Qew QdK Qer QgC QeC QcK Qbi QbH QkB Qid QbRQ Qjj QAi QwO QlU QlB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Theorem YhtO(start:state 64 HostMemory.HostMemory)cut:
YmD start(cut+1) ->
forall head pre child,reached QG.entry_call start driver head ->QbB.driver_prefix head pre ->Yao Yar pre=true ->
cut+1<=clock pre ->YF(dec_clock pre)child ->YCG(dec_clock pre)child.
Proof.
intros Warm head pre child At Past On Time Ev.
pose proof(YaE _ _ _ _(Yck head pre Past))as Ck.
destruct(Warm head At ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
exact(Yf84 bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)child Ev
(YI5 bs pl rows n bo arr tx log builder msg fence first head(cut+1)Mh Seed Fin Oth pre Past On Time)).
Qed.
 
End QcI9.

Module QPW.
Import Lia.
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
Import SourceSemantics Parameters.

Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.





Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import panSem.
Import QY Qbe Qa4 Qac QG QN QQ Qap QZ QaF QaL QJ Qaf Qaa Qcm QbH Qcx QbC Qix QkB Qnm Qbi QlQ Qde Qcn Qaj Qau Qai Qae QbI QBK QNo Qji Qky QaM Qbz QEX Qro Qa0 QcK QB0 QgC Qw6 Qpj Qiu Qeg Qpk QmO Qjj QcI9 QlB.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Lemma YhtP {F}p(s:state 64 F)q u:child_run p s q u ->forall kind f args,p=panLang.Call kind f args ->clock u+1<=clock s.
Proof.
intros R kind0 f0 args0 E.
destruct R as[| | | |kind f args s body ls rt Ent| | | |dst tag key h f args s body ls rt exn u sh Ent Run Shape Eq Valid| ];try discriminate E.
- pose proof Ent as(vs&Get&Look&Tick);change(clock s-1+1<=clock s);lia.
- pose proof Ent as(vs&Get&Look&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock u<=clock s-1)in Le;change(clock u+1<=clock s);lia.
Qed.
 
Theorem YhtQ input ctxt s0 k lower fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(lower+1) ->Ye0c start ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Qcx.finish_body fin ->lower<=clock fin ->
exists ev rec,YF fin ev/\FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\
YYh(Yaa(memory fin)rec 48)(Yaa(memory fin)rec 56)=true.
Proof.
intros D start Layout Records U P Site T.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdEQ start fin C Site)as(head&pre&call&AtHead&Prefix&On&Route&Edge&Fin).
assert(Loop:reached driver head Yca pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply YaxJ|].
destruct(YeQ a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(YeQ pre On)as(w&G&Nz&Tick).
pose proof(Yn _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(YdO _ _ _ _ _ Route)Edge)as Inside.
pose proof(YaE _ _ _ _ Inside)as Clock;pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Route))as Site0;change(clock call<=clock pre-1)in Site0.
pose proof(YhtP _ _ _ _ Edge _ _ _ eq_refl)as Two.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev&rec&Ev&Cur&Fr&Lo&Gap&Valid).
pose proof(YP _ _ C _ _ Iter)as Ci.
assert(EvFin:YF fin ev)by exact(eq_trans(Ye04 _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(Ye05 _ _ Ci Inside)Cur).
assert(Keep:forall off,off<104 ->Yj fin rec off=Yj pre rec off).
{ intros off Small;destruct(classic(YYu(dec_clock pre)))as[Clean|Dirty].
- pose proof(YdEj(dec_clock pre)call fin Ci Route Fin Clean)as E.
change(Yj(Yl fin)rec off=Yj(Yl(dec_clock pre))rec off);now rewrite E.
- apply(YgOj input ctxt s0 k(lower+1)head pre call fin rec off D Layout AtHead Prefix On ltac:(lia)Iter Route Edge Cur Dirty).
intros _;change(w2n Yz)with scratchStart;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;split;[exact EvFin|split;[exact CurFin|split;[exact Fr|]]].
destruct Valid as[Root|Safe].
- destruct(YXZ _ _ _ C Site CurFin)as(kind&Kind&NZ);rewrite(Keep 16 ltac:(lia)),Root in Kind;congruence.
- unfold Yaa in*;change(YYh(theWord(Yj fin rec 48))(theWord(Yj fin rec 56))=true).
now rewrite(Keep 48 ltac:(lia)),(Keep 56 ltac:(lia)).
Qed.
 
Theorem YhtR input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YcME start ->(forall lower,YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Ygi start(lower+1)) ->Ye0c start ->YgD start.
Proof.
intros D start Out Layout Records tag s Live Site U P;destruct tag.
- exact(Out _ _(or_introl eq_refl)Site U P).
- exact(Out _ _(or_intror eq_refl)Site U P).
- apply YcLH;intros sp fp S Fm.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yb5s start s sp fp C Site(Yb5X _ _ _ _ S Fm))as(fin&r&At&T&Rc&M48&M56).
destruct(YhtQ input ctxt s0 k(clock s)fin D(Layout(clock s)U P)Records U P At T)as(ev&rec&_&Cur&_&Valid).
rewrite Cur in Rc;injection Rc as<-.
change(YYh(theWord(Yj fin rec 48))(theWord(Yj fin rec 56))=true)in Valid.
rewrite M48,M56 in Valid;exact(Ye0d sp fp Valid).
- contradiction Live;reflexivity.
Qed.
 
Definition YVa(start:T)(cut:N):Prop:=
YmD start(cut+1) /\Ygi start(cut+1) /\Yf47 start cut.
 
Theorem YhtS(start:T):
code start=Yi ->YVa start 0 ->Ygi start 0.
Proof.
intros C(Warm& (_&Replay&_) &Made);split;[exact(YhtO start 0 Warm)|split;[|exact Made]].
intros head pre site fin child H P On Time Route Fs Fin Ev Need.
destruct(N.le_gt_cases(0+1+1)(clock pre))as[Late|Low];[exact(Replay head pre site fin child H P On Late Route Fs Fin Ev Need)|exfalso].
assert(Loop:reached driver head Yca pre).
{ clear - P;induction P as[|a b P IH E S];[apply YaxJ|].
destruct(YeQ a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
pose proof(YP _ _ C _ _(Yn _ _ _ _ _ _ H Loop))as Cp.
destruct(YdEi(dec_clock pre)site Cp Route)as(mid&ep&Step&_&Run&_).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock mid<=clock pre-1)in Le.
apply(Yet9 _ _ _ _ _ Run);lia.
Qed.
 
Theorem YhtT input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YcME start ->
(forall lower,YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YVa start lower) ->
Ye0c start ->YgD start/\Ygi start 0.
Proof.
intros D start Out Timed Records.
pose proof(YhtR input ctxt s0 k D Out(fun lower U P=>proj1(proj2(Timed lower U P)))Records)as Pairs;split;[exact Pairs|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YgW start M(Yae _ _ _ D)(YgY _(proj1 M)Pairs))as[U P].
destruct(YcCp QG.entry_call start 0 1 ltac:(lia)U P)as(U1&P1).
exact(YhtS start(proj1 M) (Timed 0 U1 P1)).
Qed.
End QPW.

Module QcIA.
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
Import Parameters.
Import SourceSemantics.
Import SourceSemantics Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qap QaF QaL QJ Qaf Qaa Qbe Qcm Qa4 QbH Qcx QbC Qix QkB Qai QbI QaM QEX Qro QgC Qw6 QlB Qpj.
Open Scope N_scope.

Open Scope N_scope.

Import Qbe Qa4 QaF Qcx Qix Qap QbB Qce QaY QJ Qaa Qpj QlB.
Lemma YhtU input ctxt s0 k lower fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ye0c start ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Qcx.finish_body fin ->lower<=clock fin ->
exists rec,FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start Records U P Site T.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdEQ start fin C Site)as(head&pre&call&AtHead&Prefix&On&Route&Edge&Fin).
assert(Loop:reached driver head Yca pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply YaxJ|].
destruct(YeQ a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(YeQ pre On)as(w&G&Nz&Tick).
pose proof(Yn _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(YdO _ _ _ _ _ Route)Edge)as Inside.
pose proof(YaE _ _ _ _ Inside)as Clock;change(clock fin<=clock pre-1)in Clock.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev&rec&Ev&Cur&Fr&Lo&Gap&Valid).
pose proof(YP _ _ C _ _ Iter)as Ci.
assert(EvFin:YF fin ev)by exact(eq_trans(Ye04 _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(Ye05 _ _ Ci Inside)Cur).
exists rec;exact(conj CurFin Lo).
Qed.
End QcIA.

Module QeM.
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
Import Qbe Qa4 QaF Qcx Qix Qap QbB Qce QaY QJ Qaa Qpj QlB QcIA QwL Qcy.

 
Definition covered_starts(P:_ ->_ ->_ ->_ ->Prop):Prop:=
forall input,declaredGasLimit input<=200000000 ->forall out events,
sourceBehaviour input=Terminate out events ->coveredOutcome out ->Y3J input=18 ->YR7 input=62 ->le64 input 474<=200000000 ->Yzu input<=134217712 ->
forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YTP res out ->P input ctxt s0 k.

 
Definition YhtV credit(_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory)k:Prop:=
let start:=set_clock k s0 in let root:=QG.entry_call in
Ye0N start credit/\YcME start/\
(forall lower,YD root start(lower+1) ->YC root start(lower+1) ->Ye0h start(lower+1)) /\
(YgD start ->Ye4V root start credit) /\
(forall b,reached root start YaV b ->YlC YaV b(YiN start)YduY) /\
Ye4Y start/\(YgD start ->YdY2 start) /\
(forall lower,YD root start(lower+1) ->YC root start(lower+1) ->YVa start lower).

 
Definition Indexed(_:N):Prop:=covered_starts(YhtV YT2).

Theorem YhtW credit score:
YdhO credit=Some score ->
(forall input,declaredGasLimit input<=200000000 ->forall out events,
sourceBehaviour input=Terminate out events ->coveredOutcome out ->Y3J input=18 ->YR7 input=62 ->le64 input 474<=200000000 ->Yzu input<=134217712 ->
forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YTP res out ->
let start:=set_clock k s0 in let root:=QG.entry_call in
Ye0N start credit/\YcME start/\
(forall lower,YD root start(lower+1) ->YC root start(lower+1) ->Ye0h start(lower+1)) /\
(YgD start ->Ye4V root start credit) /\
(forall b,reached root start YaV b ->YlC YaV b(YiN start)YduY) /\
Ye4Y start/\(YgD start ->YdY2 start) /\
(forall lower,YD root start(lower+1) ->YC root start(lower+1) ->YVa start lower)) ->
covered_starts(YhtV credit).
Proof. intros _ Producer;exact Producer. Qed.
End QeM.

Module QeO.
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
Import Qbe Qa4 QaF Qcx Qix Qap QbB Qce QaY QJ Qaa Qpj QlB QcIA QwL Qcy QeM QsB.
 
Lemma YbZ(P Q:_ ->_ ->_ ->_ ->Prop):(forall input ctxt s0 k,P input ctxt s0 k ->Q input ctxt s0 k) ->covered_starts P ->covered_starts Q.
Proof. intros Step H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact(Step _ _ _ _(H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)). Qed.
Lemma YaA(P Q:_ ->_ ->_ ->_ ->Prop):covered_starts P ->covered_starts Q ->covered_starts(fun input ctxt s0 k=>P input ctxt s0 k/\Q input ctxt s0 k).
Proof. intros A B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;split;[exact(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)|exact(B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)]. Qed.
Definition start_setup(input:InputBlob)ctxt(s0:state 64 HostMemory.HostMemory) (k:N):Prop:=
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Lemma Yhr:covered_starts start_setup.
Proof. intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact D. Qed.

 
Definition Yf2(_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory)k:Prop:=
let start:=set_clock k s0 in let root:=QG.entry_call in
mapped start/\YgD start/\YcHo start/\YdRi start/\
Y0b root start/\
(forall h,reached root start(Yh guestFn_run_frames)h ->mapped h ->exists n,Yft h n/\n<=YT2) /\
Yb2 root start(Yh guestFn_mpt_set)YcCZ/\
Yb2 root start(Yh guestFn_mpt_root)Y8A/\
Yb2 root start(Yh guestFn_htab_truncate) (8+Yaa7(2^64)) /\
(forall u,reached root start(Yh guestFn_decode_witness_to_mpt)u ->mapped u ->Y8 u).
End QeO.

Module QcIB.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

 
Section Cost.
Context {a:N} {c F:Type}.
Implicit Types(p q:wordLang.prog a) (s:wordSem.state a(N*c)F).
Definition escape(r:option(wordSem.result a)) :N:=
match r with Some(wordSem.Exception _ _) =>1|_=>0 end.
Definition charged R b p s:=
budget R b p s+escape(fst(wordSem.evaluate(p,s))).
Lemma YhtX ac s:Yt0 0 ac(wordLang.Tick,s).
Proof.
goal_intro. wev Hev. cbn[comp]in Hcomp. injection Hcomp as<- <- <-.
pose proof H as HS0. sr_destr HS0.
exists 0. rewrite set_clock_add0,ev_tick, <- Hclock.
destruct(wordSem.clock s=? 0)eqn:Ec;injection Hev as<- <-.
- eexists;eexists;split; [lia|]. split; [reflexivity|]. cbn[option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state,empty_env. ws_fields. stk_fields. split; [symmetry;exact Hffi2|exact Hclock].
- eexists;eexists;split; [lia|]. split; [reflexivity|]. cbn[option_map]. rewrite bd_neq_false.
apply state_rel_dec_clock,H.
Qed.
Lemma raised ac n s R:Yt0(charged R 0(wordLang.Raise n)s)ac(wordLang.Raise n,s).
Proof.
destruct(wordSem.evaluate(wordLang.Raise n,s))as[z u]eqn:E.
destruct(decide(z=Some wordSem.Error))as[err|ok].
{ intros k f fs r' u' t bs i bs' i' sp ls[run[good _]]. congruence. }
eapply widen with(b:=1); [|apply YalA;reflexivity].
unfold charged. rewrite E. wev E.
destruct(wordSem.get_var n s); [|injection E as<- _;contradiction].
destruct(wordSem.jump_exc s)as[[v[x y]]|];injection E as<- _; [cbn[fst escape];lia|contradiction].
Qed.
Lemma YhtY R b d ac p q s:
Yt0(charged R b p s)ac(p,s) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->Yt0(charged R d q u)ac(q,u)) ->
Yt0(charged R(b+d) (wordLang.Seq p q)s)ac(wordLang.Seq p q,s).
Proof.
intros first next. eapply widen; [|exact(sequence_simulation ac p q s _(charged R d q)first next)].
unfold YalB,charged,budget. rewrite wev_seq. destruct(wordSem.evaluate(p,s))as[r u]eqn:E.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as le1.
destruct r as[r|];cbn[fst snd escape].
- rewrite bool_decide_eq_false_2 by discriminate;cbn[fst snd escape];lia.
- rewrite bool_decide_eq_true_2 by reflexivity.
destruct(wordSem.evaluate(q,u))as[z v]eqn:D. cbn[fst snd escape].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D))as le2.
replace(wordSem.clock s-wordSem.clock v)with
((wordSem.clock s-wordSem.clock u)+(wordSem.clock u-wordSem.clock v))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma YhtZ R b d ac cmp r ri p q s:
Yt0(charged R b p s)ac(p,s) ->Yt0(charged R d q s)ac(q,s) ->
Yt0(charged R(N.max b d) (wordLang.If cmp r ri p q)s)ac(wordLang.If cmp r ri p q,s).
Proof.
intros P Q. eapply widen; [|exact(branch_simulation ac cmp r ri p q s _ _ P Q)].
unfold YalC,charged,budget. rewrite(wordSem.evaluate_eqn(wordLang.If cmp r ri p q)s).
cbn[wordSem.evaluate_body]. destruct(wordSem.get_var r s)as[x|]; [|apply N.le_0_l].
destruct(wordSem.get_var_imm ri s)as[y|]; [|apply N.le_0_l].
destruct(wordSem.word_cmp cmp x y)as[[|]|]; [lia|lia|apply N.le_0_l].
Qed.
Lemma Yhta R b ac names p en s:b<=R ->
(forall x,wordSem.cut_state(names,LN)s=Some x ->Yt0(charged R b p x)ac(p,x)) ->
(forall x r u,wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->Yt0(charged R b(wordLang.Loop names p en) (wordSem.dec_clock u))
ac(wordLang.Loop names p en,wordSem.dec_clock u)) ->
Yt0(charged R b(wordLang.Loop names p en)s)ac(wordLang.Loop names p en,s).
Proof.
intros cap body again.
eapply widen; [|exact(loop_step ac names p en s(charged R b p) (charged R b(wordLang.Loop names p en))body again)].
unfold YalD,charged,budget. rewrite(wev_loop names p en s).
destruct(wordSem.cut_state(names,LN)s)as[x|]eqn:X; [|apply N.le_0_l].
pose proof(proj1(wcut_state_fields _ _ _ X))as Xc. rewrite Xc.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U. cbn[fst snd escape].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ U))as Uc. rewrite Xc in Uc.
destruct(wordSem.cont_loop r)eqn:Loop.
- assert(A:escape r=0)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity). rewrite A. destruct(wordSem.clock u=?0)eqn:H.
+unfold wordSem.flush_state;cbn[fst snd escape];ws_fields;lia.
+apply N.eqb_neq in H.
destruct(wordSem.evaluate(wordLang.Loop names p en,wordSem.dec_clock u))as[z v]eqn:V. cbn[fst snd escape].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ V))as Vc.
unfold wordSem.dec_clock in Vc|- *;ws_fields.
replace(wordSem.clock s-wordSem.clock v)with
((wordSem.clock s-wordSem.clock u)+1+((wordSem.clock u-1)-wordSem.clock v))by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r;lia.
- rewrite N.add_0_r. destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:Br; [apply bool_decide_spec in Br;subst r|destruct r as[[| | | | | | |]|];reflexivity].
destruct(wordSem.cut_state(en,LN)u)as[v|]eqn:V; [|reflexivity].
cbn[fst snd escape]. rewrite(proj1(wcut_state_fields _ _ _ V));reflexivity.
Qed.
End Cost.
End QcIB.

Module QcIC.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
 
Section Segments.
Context {a:N}.
 
Definition premium(dest:option N) :=match dest with
|Some n=>if n=?66 then 2 else 0
|None=>2 end.
Definition Yhtb(p:wordLang.prog a) :=match p with wordLang.Tick=>true|_=>false end.
Fixpoint Yme(p:wordLang.prog a) :=
match p with
|wordLang.Seq l r=>combine(fun b d=>if Yhtb l then b+d-2 else b+d) (Yme l) (Yme r)
|wordLang.If _ _ _ l r=>combine N.max(Yme l) (Yme r)
|wordLang.Loop _ body _=>match Yme body with Some b=>if b<=?1 then Some b else None|None=>None end
|wordLang.Call None d _ None=>Some(premium d)
|wordLang.Call None _ _(Some _)=>None
|wordLang.Call(Some(_,(_, (ret,_))))d _ h=>combine(fun x y=>premium d+N.max x y) (Yme ret)
(match h with Some(_, (q,_))=>Yme q|None=>Some 0 end)
|wordLang.Tick|wordLang.Raise _=>Some 0
|_=>Yal8 p end.
Definition program_rate(ds:list(N*(N*wordLang.prog a))) :=
List.fold_right(fun f acc=>combine(fun b=>N.max(b-premium(Some(fst f)))) (Yme(snd(snd f)))acc) (Some 1)ds.
Definition priced_code(code0:num_map(N*wordLang.prog a))rate:=forall idx ns p,lookup idx code0=Some(ns,p) ->
exists b,Yme p=Some b/\ b<=rate+premium(Some idx).
Lemma program_rate_sound ds rate:program_rate ds=Some rate ->priced_code(fromAList ds)rate.
Proof.
intros computed idx ns p L. rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
induction ds as[|[i[m q]]ds IH]in rate,computed,L|-*; [contradiction|].
change(combine(fun b=>N.max(b-premium(Some i))) (Yme q) (program_rate ds)=Some rate)in computed.
destruct(Yme q)as[x|]eqn:X,(program_rate ds)as[y|]eqn:Y;try discriminate computed.
injection computed as<-. destruct L as[E|L].
- injection E as<- _<-;eexists;split; [exact X|]. unfold premium;lia.
- destruct(IH _ eq_refl L)as[b[B le]];exists b;split; [exact B|lia].
Qed.
Lemma priced_no_install p:forall b,Yme p=Some b ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p b B;destruct p;cbn[Yme Yal8]in B;
unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate B;try exact Logic.I;try discriminate.
- destruct o as[[vs[live[ret labels]]]|],o1 as[[v[handler[l1 l2]]]|];cbn[combine]in B;try discriminate.
all:try unfold combine in B;repeat match type of B with context[match Yme ?q with _=>_ end]=>destruct(Yme q)eqn:? end;try discriminate.
all:repeat split;try discriminate;first[eapply IH;eassumption|exact Logic.I].
- unfold combine in B;destruct(Yme p1)eqn:X,(Yme p2)eqn:Y;try discriminate.
split; [eapply IH;exact X|eapply IH;exact Y].
- unfold combine in B;destruct(Yme p1)eqn:X,(Yme p2)eqn:Y;try discriminate.
split; [eapply IH;exact X|eapply IH;exact Y].
- destruct(Yme p)eqn:X;try discriminate. eapply IH;exact X.
Qed.
End Segments.
Section Soundness.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F).
Lemma continuation_price ret dest args h b r u q y:
Yme(wordLang.Call ret dest args h)=Some b ->YHB ret h r u=Some(q,y) ->
exists d,Yme q=Some d/\ premium dest+d<=b.
Proof.
destruct ret as[[vs[live[p labels]]]|]; [|destruct h;simpl;discriminate].
destruct h as[[v[handler labels']]|];cbn[Yme YHB];unfold combine;
destruct(Yme p)eqn:P;try discriminate.
all:repeat match goal with|- context[match Yme ?t with _=>_ end] =>destruct(Yme t)eqn:? end;try discriminate.
all:intros E;injection E as<-;destruct r as[[| | | | | | |]|];try discriminate;
repeat match goal with|- context[match wordSem.pop_env ?st with _=>_ end]=>destruct(wordSem.pop_env st)end;try discriminate;
intros E;injection E as<- <-;eexists;split;first[eassumption|lia].
Qed.
Lemma cut_code names s x:wordSem.cut_state names s=Some x ->wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as<-;reflexivity. Qed.
Lemma priced_code_preserved R b(p:wordLang.prog a)s r u:priced_code(wordSem.code s)R ->
Yme p=Some b ->wordSem.evaluate(p,s)=(r,u) ->wordSem.code u=wordSem.code s.
Proof.
intros table price run. symmetry. eapply no_install_evaluate_const_code;split; [exact run|].
split; [eapply priced_no_install;exact price|]. intros i n q found.
destruct(table i n q found)as[d[D _]];eapply priced_no_install;exact D.
Qed.

Lemma child_credit ret dest args h s p x:
call_child ret dest args h s=Some(p,x) ->
exists idx n,lookup idx(wordSem.code s)=Some(n,p) /\ premium(Some idx)<=premium dest.
Proof.
intros C. destruct(YalG _ _ _ _ _ _ _ C)as(_&_&i&n&L).
destruct dest as[d|].
- unfold call_child in C. destruct(wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct(lookup d(wordSem.code s))as[[m q]|]eqn:E; [|discriminate].
destruct(LENGTH _=? m); [|discriminate].
destruct ret as[[vs[live rest]]|];cbn in C.
+destruct(wordSem.cut_envs _ _); [|discriminate]. injection C as<- _. exists d,m;split; [exact E|lia].
+injection C as<- _. exists d,m;split; [exact E|lia].
- exists i,n. split; [exact L|]. unfold premium. destruct(_=?_);lia.
Qed.

Lemma Yhtc ret dest args h b:
Yme(wordLang.Call ret dest args h:wordLang.prog a)=Some b ->
premium dest<=b.
Proof.
destruct ret as[[vs[live[p labels]]]|],h as[[v[handler labs]]|];cbn[Yme combine];try unfold combine;
repeat match goal with|- context[match Yme ?p with _=>_ end]=>destruct(Yme p)end;
try discriminate;intros E;injection E as<-;lia.
Qed.

Lemma Yhtd ac R b ret dest args h s:
(forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->Yt0(budget R(R+premium dest)p x)ac(p,x)) ->
(forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->YHB ret h r u=Some(q,y) ->Yt0(budget R b q y)ac(q,y)) ->
Yt0(budget R(premium dest+b) (wordLang.Call ret dest args h)s)ac(wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct(wordSem.clock s=?0)eqn:zero.
{ apply N.eqb_eq in zero. eapply widen; [apply(N.le_0_l)|].
change(Yt0(0+0)ac(wordLang.Call ret dest args h,s)).
apply YalJ;intros;contradiction. }
apply N.eqb_neq in zero. destruct(call_child ret dest args h s)as[[p x]|]eqn:C.
2:{ eapply widen; [apply N.le_0_l|]. change(Yt0(0+0)ac(wordLang.Call ret dest args h,s)).
apply YalJ;intros;congruence. }
destruct(wordSem.evaluate(p,x))as[r u]eqn:E.
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[err|ok].
{ intros k f fs r' u' t bs n bs' n' sp ls[run[good _]]. congruence. }
pose proof(YalI _ _ _ _ _ _ _ _ _ _ _ C zero E D ok)as path.
pose proof(proj1(proj2(YalG _ _ _ _ _ _ _ C)))as Xc.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Uc.
assert(B:forall q y,call_child ret dest args h s=Some(q,y) ->wordSem.clock s<>0 ->Yt0(budget R(R+premium dest)p x)ac(q,y)).
{ intros q y found nz. rewrite C in found;injection found as<- <-. exact(body p x eq_refl nz). }
destruct(YHB ret h r u)as[[q y]|]eqn:K.
- pose proof(proj2(YalH _ _ _ _ _ _ K))as Yc.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ path))as Vc.
eapply widen with(b:=budget R(R+premium dest)p x+budget R b q y).
+unfold budget. rewrite E,D,path;cbn[snd]. rewrite Xc,Yc.
replace(wordSem.clock s-wordSem.clock v)with(1+((wordSem.clock s-1)-wordSem.clock u)+(wordSem.clock u-wordSem.clock v))by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r;lia.
+apply YalJ; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found;injection found as<- <-. rewrite E in run;injection run as<- <-.
rewrite K in next;injection next as<- <-. exact(cont _ _ _ _ _ _ eq_refl nz E K).
- subst v. eapply widen with(b:=budget R(R+premium dest)p x+0).
+unfold budget. rewrite E,D;cbn[snd]. rewrite Xc.
replace(wordSem.clock s-wordSem.clock u)with(1+((wordSem.clock s-1)-wordSem.clock u))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia.
+apply YalJ; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found;injection found as<- <-. rewrite E in run;injection run as<- <-. congruence.
Qed.
Lemma charged_call ac R b ret dest args h s:
(forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->Yt0(budget R(R+premium dest)p x)ac(p,x)) ->
(forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->YHB ret h r u=Some(q,y) ->Yt0(charged R b q y)ac(q,y)) ->
Yt0(charged R(premium dest+b) (wordLang.Call ret dest args h)s)ac(wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[err|ok].
{ intros k f fs r' u' t bs i bs' i' sp ls[run[good _]]. congruence. }
eapply widen with(b:=budget R(premium dest+ (b+escape z)) (wordLang.Call ret dest args h)s).
- unfold charged,budget. rewrite D;cbn[fst];lia.
- apply Yhtd; [exact body|]. intros p x r u q y C nz E K.
pose proof(YalI _ _ _ _ _ _ _ _ _ _ _ C nz E D ok)as path. rewrite K in path.
eapply widen; [|exact(cont p x r u q y C nz E K)].
unfold charged,budget. rewrite path;cbn[fst];lia.
Qed.
Lemma reserve R b cap ac p s:b<cap ->
Yt0(charged R b p s)ac(p,s) ->Yt0(budget R cap p s)ac(p,s).
Proof.
intros lt. apply widen. unfold charged,budget.
destruct(fst(wordSem.evaluate(p,s)))as[[| | | | | | |]|];cbn[escape];lia.
Qed.
 
Lemma Yhte R d ac q s:2<=R ->
(forall u,wordSem.evaluate(wordLang.Tick,s)=(None,u) ->Yt0(charged R d q u)ac(q,u)) ->
Yt0(charged R(d-2) (wordLang.Seq wordLang.Tick q)s)ac(wordLang.Seq wordLang.Tick q,s).
Proof.
intros pos next. eapply widen; [|exact(sequence_simulation ac wordLang.Tick q s _(charged R d q) (YhtX ac s)next)].
unfold YalB,charged,budget. rewrite wev_seq.
rewrite(wordSem.evaluate_eqn wordLang.Tick);cbn[wordSem.evaluate_body].
destruct(wordSem.clock s=?0)eqn:T.
- apply N.le_0_l.
- apply N.eqb_neq in T. rewrite bool_decide_eq_true_2 by reflexivity.
destruct(wordSem.evaluate(q,wordSem.dec_clock s))as[z v]eqn:E.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as C.
change(wordSem.clock v<=wordSem.clock s-1)in C.
cbn[fst snd]. change(wordSem.clock(wordSem.dec_clock s))with(wordSem.clock s-1).
replace(wordSem.clock s-wordSem.clock v)with(1+(wordSem.clock s-1-wordSem.clock v))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r. lia.
Qed.
Lemma Yhtf ds n: @program_rate a ds=Some n ->1<=n.
Proof.
induction ds as[|[i[m p]]ds IH]in n|-*.
- cbn;intros[= <-];lia.
- cbn[program_rate List.fold_right snd fst];fold(program_rate ds). unfold combine.
destruct(Yme p), (program_rate ds);try discriminate. intros[= <-]. specialize(IH _ eq_refl);lia.
Qed.
Theorem segment_simulation ac rate cap(positive:2<=rate) :forall p s b,
wordSem.clock s<=cap ->priced_code(wordSem.code s) (rate-1) ->
Yme p=Some b ->Yt0(charged rate b p s)ac(p,s).
Proof.
induction cap as[cap lower]using(well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind;intros st0 base S table price;
try solve[eapply widen with(b:=base); [unfold charged,budget;etransitivity; [apply N.le_add_r|apply N.le_add_r]|apply YalA;exact price]
|injection price as<-;apply raised
|eapply widen; [apply N.le_0_l|apply YhtX]].
- pose proof(Yhtc _ _ _ _ _ price)as cover.
match type of cover with premium ?dest<=_=>
replace base with(premium dest+ (base-premium dest))by lia end.
apply charged_call.
+intros q x C nz. destruct(YalG _ _ _ _ _ _ _ C)as(code&clk&idx&n&found).
destruct(child_credit _ _ _ _ _ _ _ C)as(j&m&L&P).
destruct(table _ _ _ L)as(d&D&le).

eapply reserve with(b:=d).
*lia.
*eapply(lower(wordSem.clock x)); [lia|apply N.le_refl|now rewrite code|exact D].
+intros p x r u q y C nz E K. destruct(YalG _ _ _ _ _ _ _ C)as(code&clk&idx&n&found).
destruct(table _ _ _ found)as(d&D&le). destruct(continuation_price _ _ _ _ _ _ _ _ _ price K)as(e&Q&bound).
destruct(YalH _ _ _ _ _ _ K)as[Yc Yk]. pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Uc.
assert(T:priced_code(wordSem.code x) (rate-1))by now rewrite code.
pose proof(priced_code_preserved _ _ _ _ _ _ T D E)as Ucode.
eapply widen with(b:=charged rate e q y); [unfold charged,budget;lia|].
eapply(lower(wordSem.clock y)); [lia|apply N.le_refl|now rewrite Yc,Ucode|exact Q].
- cbn[Yme]in price. unfold combine in price.
destruct(Yme p1)as[b|]eqn:B,(Yme p2)as[d|]eqn:D;try discriminate.
injection price as<-. destruct(Yhtb p1)eqn:T.
{ assert(Eq:p1=wordLang.Tick)by(destruct p1;try discriminate;reflexivity).
subst p1. injection B as<-. apply Yhte;[exact positive|].
intros u E. pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;[lia|now rewrite(priced_code_preserved _ 0 wordLang.Tick _ _ _ table eq_refl E)|reflexivity]. }
apply YhtY.
+apply IHp1;try assumption;auto;lia.
+intros u E. pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)). apply IHp2;try exact eq_refl;try lia.
now rewrite(priced_code_preserved _ _ _ _ _ _ table B E).
- cbn[Yme]in price. unfold combine in price.
destruct(Yme p1)as[b|]eqn:B,(Yme p2)as[d|]eqn:D;try discriminate.
injection price as<-. apply YhtZ; [apply IHp1|apply IHp2];try assumption;try reflexivity;lia.
- assert(L:Yme p=Some base/\ base<=1).
{ cbn[Yme]in price. destruct(Yme p);try discriminate.
destruct(_<=?_)eqn:Z;try discriminate. injection price as<-;split;[reflexivity|now apply N.leb_le]. }
destruct L as[P L]. apply Yhta; [lia| |].
+intros x C. apply IHp; [rewrite(proj1(wcut_state_fields _ _ _ C));exact S|now rewrite(cut_code _ _ _ C)|exact P].
+intros x r u C E again nz. pose proof(proj1(wcut_state_fields _ _ _ C))as clk.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Uc.
assert(T:priced_code(wordSem.code x) (rate-1))by now rewrite(cut_code _ _ _ C).
pose proof(priced_code_preserved _ base p _ _ _ T P E)as Ucode.
apply(lower(wordSem.clock(wordSem.dec_clock u))); [unfold wordSem.dec_clock;ws_fields;lia|apply N.le_refl|change(priced_code(wordSem.code u) (rate-1));now rewrite Ucode|exact price].
Qed.

Corollary entry_simulation ac ds rate dest args s:
program_rate ds=Some rate ->premium dest=0 ->wordSem.code s=fromAList ds ->
Yt0((rate+1)*wordSem.clock s)ac(wordLang.Call None dest args None,s).
Proof.
intros score zero table. pose proof(Yhtf _ _ score). eapply widen with(b:=budget(rate+1)0(wordLang.Call None dest args None)s).
- unfold budget;rewrite N.add_0_l;apply N.mul_le_mono_l;lia.
- apply YalK.
+intros q x C nz. destruct(YalG _ _ _ _ _ _ _ C)as(code0&clk&idx&n&found).
destruct(child_credit _ _ _ _ _ _ _ C)as(j&m&L&P). rewrite table in L. destruct(program_rate_sound ds rate score _ _ _ L)as(d&D&le).
apply(reserve _ d); [lia|].
apply(segment_simulation ac(rate+1) (wordSem.clock x)ltac:(lia)); [lia| |exact D].
rewrite code0,table,N.add_sub. exact(program_rate_sound ds rate score).
+intros p x r u q y C nz E K. discriminate K.
Qed.
End Soundness.

Example optimized_rate:program_rate WordPipeline.optimized=Some 1.
Proof. vm_compute. reflexivity. Qed.
End QcIC.

Module QcID.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import llist.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_semantics.
Import QcIC.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry:forall ds rate ac start(s:wordSem.state a(N*c)ffi_t)k res s1(t:stackSem.state a c ffi_t)lens,
program_rate ds=Some rate ->premium(Some start)=0 ->wordSem.code s=fromAList ds ->
wordSem.evaluate(wordLang.Call NONE(SOME start) [0]NONE,s) = (res,s1) /\
res<>SOME wordSem.Error/\ state_rel ac k 0 0 s t lens 0 ->
exists ck(t1:stackSem.state a c ffi_t)res1,
ck<=(rate+1)*wordSem.clock s/\
evaluate(Call NONE(inl start)NONE,set_clock(clock t+ck)t) = (res1,t1) /\
(n2w 1:word a) <>n2w 0/\ (n2w 2:word a) <>n2w 0/\
if ⌜OPTION_MAP compile_result res=res1⌝ then
wordSem.ffi s1=ffi t1/\ wordSem.clock s1=clock t1
else
res1=SOME(Halt(Word(n2w 2))) /\
isPREFIX(io_events(ffi t1)) (io_events(wordSem.ffi s1)) /\
the(wordSem.stack_limit s1+1) (wordSem.stack_max s1) >wordSem.stack_limit s1.
Proof.
intros ds rate ac start s k res s1 t lens price zero code(Hev&Hres&H).
pose proof H as HS. sr_destr HS.
destruct(entry_simulation ac ds rate(SOME start) [0]s price zero code k 0 0 res s1 t Nil(LENGTH(bitmaps t))Nil
(LENGTH(bitmaps t)) (Seq Skip(Call NONE(inl start)NONE))lens)as(ck&t1&res1&bound&Ev&HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn;reflexivity|]. split; [cbn;lia|]. split; [cbn;lia|]. split; [cbn;reflexivity|].
split; [intros z Hz;cbn in Hz;cbv[pred_set.IN pred_set.UNION pred_set.EMPTY]in Hz;tauto|]. cbn[wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck,t1,res1. split; [exact bound|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct(decide(OPTION_MAP compile_result res=res1))as[E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by(intros C;exact(C E)).
destruct res as[[x ys|x y|bn|cn| | |fe|]|];
first[exact HR
|exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
|exact(state_rel_ffi_clock _ _ _ _ _ _ _ _(proj1 HR))
|destruct HR as(l0&l&HR0&_);exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

End Run.
End QcID.

Module QcIE.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qa47.

Import Qa48 Qa4F Qa4J QfG QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4M Qa4K.



Import FrontendWords.
Import Qa4N Qa4O.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa4P Qa4Z.



Import Qa4a Qa4b.

Import stackSem.
Import Qa4c Qa4e Qa4d ExactAllocation.

Import Qa4f Qa3y Qa4g AllocationInit Qa4h.



Import Qa4i Qa4s.



Import Qa4t.
 














 
Definition Yhtg {c} (allocated:wordSem.state 64 c HostMemory)out events n:=
exists k r u,k<=n/\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,
wordSem.set_clock k allocated)=(r,u) /\
YT1 r out/\ events=io_events(wordSem.ffi u).

Theorem stack_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=3*n/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost
as(k&r&u&bound&run&answer&obs).
change(wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u))in run.
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(safe _ _ _ run)as(mx&depth&fits).
destruct(QcID.priced_entry WordPipeline.optimized 1 ac first_name(wordSem.set_clock k allocated)regs r u(stackSem.set_clock k t)lens
QcIC.optimized_rate eq_refl eq_refl(conj run(conj ok(comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))
as(extra&v&z&cost&exec&nz1&nz2&post).
change(extra<=2*k)in cost. change(stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock(k+extra)t)=(z,v))in exec.
destruct(decide(OPTION_MAP gc.compile_result r=z))as[<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists(k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite<- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as(_&_&over). rewrite depth in over;cbn in over;lia.
Qed.

Theorem raw_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=6*n/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT rel safe cost.
destruct(stack_run_word ac regs lens w t out events n rel safe cost)
as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(YalL t k _ u codeT run ok)as(fuel&v&Z&exec&trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->
let raw:=stackSem.set_code(fromAList RawCalls.rawCalls)t in
stack_allocProof.CI rest conf raw -> (forall i,fst(snd(stackSem.compile_oracle raw i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=6*n/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stack_allocProof.tr rest gcfn conf(stackSem.regs raw)raw))=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct(raw_run_word ac regs lens w t out events n codeT rel safe cost)
as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(YalQ rest gcfn conf raw first_name k _ u invariant(allocation_guest_table raw eq_refl oracle)run ok)as(v&exec&trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem renamed_run_word {c} co rename_oracle bm space nregs lens
(w:wordSem.state 64(N*c)HostMemory) (s:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
let oracle:= (I ## (MAP(@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed:=stack_namesProof.make_init YOm(fromAList StackRemoval.removed)rename_oracle s in
let before:=stack_removeProof.make_init_any YHc YCy bm space oracle false(asm.addr_offset ac)YyH(fromAList StackAllocation.allocated)removed in
let t:=guest_raw_input co before in
stack_removeProof.discharge_these false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->
stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->
code s=fromAList StackNames.renamed ->compile_oracle s=(I ## (stack_names.compile YOm ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
state_rel.state_rel ac nregs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=6*n+1/\
stackSem.evaluate(stackLang.Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set(raw:=stack_allocProof.make_init YS5(fromAList RawCalls.rawCalls)co before).
assert(CI:stack_allocProof.CI(stackSem.compile before)YS5 raw).
{ apply YalU;[apply YalS,guest_allocation_entries|exact empty|
apply stack_removeProof.make_init_any_stack_limit|eapply YalV;[exact D|exact P]]. }
assert(restore:stack_allocProof.tr(stackSem.compile before) (gc_fun before)YS5(regs raw)raw=before).
{ apply YalT; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|
unfold YS5;rewrite StackAllocation.allocated_eq;apply stack_removeProof.make_init_any_code|
apply stack_removeProof.make_init_any_compile_oracle]. }
assert(raw_eq:set_code(fromAList RawCalls.rawCalls)t=raw).
{ unfold t,raw,guest_raw_input,stack_allocProof.make_init. reflexivity. }
destruct(allocated_stack_run_word YS5(stackSem.compile before) (gc_fun before)ac nregs lens w t out events n
eq_refl ltac:(rewrite raw_eq;exact CI)empty related safe cost)
as(k&wr&u&bound&exec&ans&obs).
rewrite raw_eq,restore in exec.
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ ans). }
assert(empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change(FST(SND((I ## (MAP(@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct(co i)as[cf[ds bits]]eqn:E;specialize(empty i);rewrite E in empty;cbn in empty;subst ds;reflexivity. }
destruct(renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)
as(v&run&trace).
exists(k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End QcIE.

Module QcIF.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.

Import Qa4N.

Import Qa4q Qa4r.


 



 
End QcIF.

Module QcIG.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j.
Import ZArith.

 
Record price:=mk_price {
p_next:option Z;p_return:option Z;p_raise:option Z;p_halt:option Z;
p_break:list(option Z);p_continue:list(option Z) }.

Definition level(l:list(option Z)) (k:N) :option Z:=List.nth(N.to_nat k)l None.
Definition charge {a} (P:price) (r:option(result a)) :option Z:=
match r with
|None=>p_next P
|Some(Result _)=>p_return P
|Some(Exception _)=>p_raise P
|Some(stackSem.Halt _) |Some(FinalFFI _)=>p_halt P
|Some(stackSem.Break k)=>level(p_break P)k
|Some(stackSem.Continue k)=>level(p_continue P)k
|Some TimeOut|Some Error=>None end.

Definition nothing:=mk_price None None None None[] [].
Definition Yhth z:=mk_price(Some z)None None None[] [].

Definition zmax(x y:option Z) :=match x,y with
|Some a,Some b=>Some(Z.max a b) |Some a,None|None,Some a=>Some a|None,None=>None end.
Fixpoint lmax(x y:list(option Z)) :=match x,y with
|a::x,b::y=>zmax a b::lmax x y| [],l|l,[]=>l end.
Definition pmax P Q:=mk_price(zmax(p_next P) (p_next Q)) (zmax(p_return P) (p_return Q))
(zmax(p_raise P) (p_raise Q)) (zmax(p_halt P) (p_halt Q))
(lmax(p_break P) (p_break Q)) (lmax(p_continue P) (p_continue Q)).
Definition zshift(d:Z) :=option_map(Z.add d).
Definition pshift d P:=mk_price(zshift d(p_next P)) (zshift d(p_return P)) (zshift d(p_raise P))
(zshift d(p_halt P)) (List.map(zshift d) (p_break P)) (List.map(zshift d) (p_continue P)).
Definition Yhti P:=mk_price None(p_return P) (p_raise P) (p_halt P) (p_break P) (p_continue P).
 
Definition pthen P Q:=match p_next P with
|Some d=>pmax(Yhti P) (pshift d Q) |None=>P end.

Section Credit.
Context {a:N} {c ffi_t:Type}.

Definition spent(s u:stackSem.state a c ffi_t) :Z:=Z.of_N(clock s)-Z.of_N(clock u).

 
Definition credited(R:Z) (P:price) (x:prog a*stackSem.state a c ffi_t) :Prop:=
forall(t:bool)r s2 n l cs bs t1,
evaluate x=(r,s2) ->r<>SOME Error ->r<>SOME TimeOut ->state_rel(snd x)t1 ->
call_args(fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->
code_installed(pc t1) (append(FST(flatten t(fst x)n l cs bs))) (labSem.code t1) ->
EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++[0]) ->
exists b ck t2,charge P r=Some b/\ (Z.of_N ck<=b+R*spent(snd x)s2)%Z/\
(halt_view r<>None ->clock s2<=labSem.clock t2) /\
fc_post r s2 t1 t2 ck(append(FST(flatten t(fst x)n l cs bs)))n cs bs.

 
Definition signature:=N ->option price.
Definition body_ok R(sig:signature) (s:stackSem.state a c ffi_t)p:=
forall i,lookup i(code s)=Some p ->exists P,sig i=Some P/\ credited R P(p,s).
End Credit.

 
Definition zle(x y:option Z) :=match x,y with
|None,_=>True|Some a,Some b=>(a<=b)%Z|Some _,None=>False end.
Definition ple(P Q:price) :=zle(p_next P) (p_next Q) /\ zle(p_return P) (p_return Q) /\
zle(p_raise P) (p_raise Q) /\ zle(p_halt P) (p_halt Q) /\
(forall k,zle(level(p_break P)k) (level(p_break Q)k)) /\
(forall k,zle(level(p_continue P)k) (level(p_continue Q)k)).

Lemma Yhtj {a} P Q(r:option(result a))b:ple P Q ->charge P r=Some b ->
exists d,charge Q r=Some d/\ (b<=d)%Z.
Proof.
intros(N1&T&S1&H&B&K)E.
assert(go:forall x y,zle x y ->x=Some b ->exists d,y=Some d/\ (b<=d)%Z)
by(intros x y L ->;destruct y as[d|]; [exists d;auto|contradiction]).
destruct r as[[]|];cbn[charge]in E|-*;try discriminate E;eauto.
Qed.
Lemma Yhtk {a c F} R P Q(x:prog a*stackSem.state a c F) :
ple P Q ->credited R P x ->credited R Q x.
Proof.
intros L H t r s2 n l cs bs t1 A B C D E G I.
destruct(H t r s2 n l cs bs t1 A B C D E G I)as(b&ck&t2&X&Y&Z0).
destruct(Yhtj _ _ _ _ L X)as(d&X' &le). exists d,ck,t2.
split;[exact X'|split;[lia|exact Z0]].
Qed.
 
Lemma Yhtl {a c F} R(P:price)d(x:prog a*stackSem.state a c F) : (0<=R)%Z ->
YajI d x -> (forall r s2,evaluate x=(r,s2) ->r<>Some Error ->r<>Some TimeOut ->
exists b,charge P r=Some b/\ (Z.of_N d<=b)%Z) ->credited R P x.
Proof.
intros pos H cover t r s2 n l cs bs t1 A B C D E G I.
destruct(H t r s2 n l cs bs t1 A B D E G I)as(ck&t2&le&rest).
destruct(cover r s2 A B C)as(b&Eb&big). exists b,ck,t2.
split;[exact Eb|split;[|exact rest]].
pose proof(evaluate_clock _ _ _ _(eq_trans(f_equal evaluate(eq_sym(surjective_pairing x)))A))as M.
unfold spent. nia.
Qed.
End QcIG.

Module QcIH.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j.
Import ZArith.
Import QcIG.

 
Definition Yhtm z:=mk_price None(Some z)None None[] [].
Definition Yhtn z:=mk_price None None(Some z)None[] [].
Definition Yhto z:=mk_price None None None(Some z) [] [].
Definition Yhtp(k:N)z:=List.repeat(@None Z) (N.to_nat k) ++ [Some z].
Definition Yhtq k z:=mk_price None None None None(Yhtp k z) [].
Definition Yhtr k z:=mk_price None None None None[] (Yhtp k z).
Definition Yhts d P:=mk_price(zshift d(p_next P)) (p_return P) (p_raise P) (p_halt P)
(p_break P) (p_continue P).

 
Fixpoint noret {a} (p:prog a) :bool:=match p with
|stackLang.Halt _|Raise _|Return _|stackLang.Break _|stackLang.Continue _
|RawCall _|Call None _ _=>true
|Seq x y=>noret x||noret y
|If _ _ _ x y=>noret x&&noret y
|Call(Some(q,_))_ None=>noret q
|Call(Some(q,_))_(Some(h,_))=>noret q&&noret h
|_=>false end%bool.

 
Definition Yhtt {a} (x y:prog a)P Q:=
if(is_Skip x&&is_Skip y)%bool then pmax P Q else
pmax(pshift 1 P) (pshift 1(if(is_Skip x||is_Skip y||noret x||noret y)%bool then Q else Yhts 1 Q)).

 
Definition Yhtu(R:Z)B:option price:=
let ok:=match zmax(p_next B) (level(p_continue B)0)with Some d=>(d<=?R)%Z|None=>true end in
if ok then Some(mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B)
(List.tl(p_break B)) (List.tl(p_continue B)))else None.

 
Definition Yhtv(R:Z)F:=mk_price None(zshift(-R) (p_return F)) (zshift(-R) (p_raise F))
(zshift(-R) (p_halt F)) [] [].
Definition Yhtw R F:=pmax(Yhth 1) (Yhtv R F).
Definition after(d:option Z)Q:=match d with Some z=>pshift z Q|None=>nothing end.
Definition Yhtx(R:Z)F Q(H:option price) :=
let E:=zshift(1-R)in
let ends:=mk_price None None(match H with None=>E(p_raise F) |Some _=>None end) (E(p_halt F)) [] []in
pmax ends(match H with
|None=>after(E(p_return F))Q
|Some K=>pmax(after(E(p_return F)) (Yhts 1 Q)) (after(E(p_raise F))K)end).

 
Record table:=mk_table { whole:N ->option price;raw:N ->option price;any:option price }.
Definition target(T:table) (d:(N+N)%type) :=match d with inl i=>whole T i|inr _=>any T end.
Definition bind {A B} (x:option A) (f:A->option B) :=match x with Some a=>f a|None=>None end.

Fixpoint cost {a} (R:Z) (T:table) (p:prog a) :option price:=match p with
|Skip=>Some(Yhth 0)
|stackLang.Inst _|stackLang.LocValue _ _ _|CodeBufferWrite _ _=>Some(Yhth 1)
|Tick=>Some(Yhth(-R))
|ShMemOp _ _ _=>Some(mk_price(Some(-R)%Z)None None(Some 0%Z) [] [])
|FFI _ _ _ _ _ _=>Some(mk_price(Some 2%Z)None None(Some 2%Z) [] [])
|stackLang.Halt _=>Some(Yhto 1)
|Return _=>Some(Yhtm 1)
|Raise _=>Some(Yhtn 1)
|stackLang.Break k=>Some(Yhtq k 1)
|stackLang.Continue k=>Some(Yhtr k 0)
|Seq x y=>bind(cost R T x) (fun P=>bind(cost R T y) (fun Q=>Some(pthen P Q)))
|If _ _ _ x y=>bind(cost R T x) (fun P=>bind(cost R T y) (fun Q=>Some(Yhtt x y P Q)))
|Loop x=>bind(cost R T x) (Yhtu R)
|Call None d None=>bind(target T d) (fun F=>Some(Yhtv R F))
|Call None _(Some _)=>None
|RawCall i=>bind(raw T i) (fun F=>Some(Yhtv R F))
|JumpLower _ _ i=>bind(whole T i) (fun F=>Some(Yhtw R F))
|Call(Some(q,_))d h=>bind(target T d) (fun F=>bind(cost R T q) (fun Q=>
match h with None=>Some(Yhtx R F Q None)
|Some(k,_)=>bind(cost R T k) (fun K=>Some(Yhtx R F Q(Some K)))end))
|_=>None end.

 
Definition covers {a} R T i(p:prog a) :=
(exists C P,cost R T p=Some C/\ whole T i=Some P/\ ple C P/\ (forall A,any T=Some A ->ple P A)) /\
(forall x y F,p=Seq x y ->raw T i=Some F ->exists C,cost R T y=Some C/\ ple C F).

Definition credited_state {a c F} R T(s:stackSem.state a c F) :=
(forall i p,lookup i(code s)=Some p ->covers R T i p) /\
(forall n,FST(SND(compile_oracle s n))=[]).
End QcIH.

Module QcII.
Import ZArith NArith List Bool Lia.
Import Base.
Import stackLang stack_to_lab.
Import QcIG QcIH.
Import ListNotations.
Open Scope Z_scope.

 
Lemma zle_refl x:zle x x.
Proof. destruct x;cbn; [lia|exact I]. Qed.
Lemma zle_trans x y z:zle x y ->zle y z ->zle x z.
Proof. destruct x,y,z;cbn;try tauto;lia. Qed.















 






Lemma level_tl x k:level(List.tl x)k=level x(N.succ k).
Proof.
unfold level;rewrite N2Nat.inj_succ;destruct x; [destruct(N.to_nat k)|];reflexivity.
Qed.



 
Lemma ple_refl P:ple P P.
Proof. repeat split;intros;apply zle_refl. Qed.
Lemma ple_trans P Q S:ple P Q ->ple Q S ->ple P S.
Proof.
intros(A&B&C&D&E&F) (A' &B' &C' &D' &E' &F').
repeat split;intros;eapply zle_trans;eauto.
Qed.

























 




 








Definition ole(x y:option price) :=match x,y with
|None,None=>True|Some P,Some Q=>ple P Q|_,_=>False end.



 








Lemma bind_some {A B} (x:option A) (f:A->option B)b:bind x f=Some b ->exists a,x=Some a/\ f a=Some b.
Proof. destruct x as[a|];cbn; [exists a;auto|discriminate]. Qed.


Ltac exact_cost:=intros D E;exists D;split; [exact E|apply ple_refl].
End QcII.

Module QcIJ.
Import ZArith NArith List Bool Lia FMapPositive.
Import Base.
Import alist sptree.
Import stackLang.
Import QcIG QcIH QcII.
Import ListNotations.
Open Scope Z_scope.

 
Definition zleb(x y:option Z) :=match x,y with
|None,_=>true|Some a,Some b=>a<=?b|Some _,None=>false end.
Fixpoint lleb(x y:list(option Z)) :=match x,y with
| [],_=>true|a::x,[]=>zleb a None&&lleb x[] |a::x,b::y=>zleb a b&&lleb x y end%bool.
Definition pleb P Q:= (zleb(p_next P) (p_next Q) &&zleb(p_return P) (p_return Q) &&
zleb(p_raise P) (p_raise Q) &&zleb(p_halt P) (p_halt Q) &&
lleb(p_break P) (p_break Q) &&lleb(p_continue P) (p_continue Q))%bool.

Lemma Yhty x y:zleb x y=true<->zle x y.
Proof.
destruct x,y;cbn;try(split; [intros _;exact I|reflexivity]); [apply Z.leb_le|].
split; [discriminate|contradiction].
Qed.
Lemma Yhtz x y:lleb x y=true<->forall k,zle(level x k) (level y k).
Proof.
assert(nat_form:lleb x y=true<->forall n,zle(List.nth n x None) (List.nth n y None)).
{ induction x as[|a x IH]in y|-*.
- split; [|reflexivity];intros _ n;destruct n;exact I.
- destruct y as[|b y];cbn[lleb];rewrite andb_true_iff,Yhty,IH;split.
+intros(A&B)n;destruct n as[|n]; [exact A|].
specialize(B n);destruct n;exact B.
+intros H;split; [exact(H 0%nat)|];intros n;specialize(H(S n));destruct n;exact H.
+intros(A&B)n;destruct n as[|n]; [exact A|exact(B n)].
+intros H;split; [exact(H 0%nat)|];intros n;exact(H(S n)). }
rewrite nat_form;unfold level;split;intros H n; [apply H|].
specialize(H(N.of_nat n));rewrite Nat2N.id in H;exact H.
Qed.
Lemma Yhu0 P Q:pleb P Q=true<->ple P Q.
Proof. unfold pleb,ple;rewrite !andb_true_iff, !Yhty, !Yhtz;tauto. Qed.
Lemma Yhu1 P Q:pleb P Q=true ->ple P Q.
Proof. apply Yhu0. Qed.

 
Definition row:= (N*price*option price)%type.
Record table_data:=mk_data { rows:list row;any_price:option price }.
 
Definition body r x h:=mk_price None r x h[] [].

Definition index:=PositiveMap.t(price*option price).
Definition Yhu2(l:list row) :index:=
List.fold_right(fun '(i,P,F)m=>PositiveMap.add(N.succ_pos i) (P,F)m) (PositiveMap.empty _)l.
Definition Yhu3(d:table_data) :table:=
let m:=Yhu2(rows d)in
mk_table(fun i=>match PositiveMap.find(N.succ_pos i)m with Some(P,_)=>Some P|None=>None end)
(fun i=>match PositiveMap.find(N.succ_pos i)m with Some(_,F)=>F|None=>None end) (any_price d).

 
Definition below(x y:option price) :=match x,y with Some C,Some P=>pleb C P|_,_=>false end.
Definition Yhu4(x y:option price) :=match x,y with
|Some P,Some A=>pleb P A|Some _,None=>true|None,_=>false end.
Definition Yhu5 {a} R T(F:option price) (p:prog a) :=match F,p with
|Some F,Seq _ y=>below(cost R T y) (Some F) |_,_=>true end.
Definition check_one {a} R T(f:N*prog a) :bool:=let '(i,p) :=f in
(below(cost R T p) (whole T i) &&Yhu4(whole T i) (any T) &&Yhu5 R T(raw T i)p)%bool.
Definition check_table {a} R(d:table_data) (ds:list(N*prog a)) :bool:=
let T:=Yhu3 d in List.forallb(check_one R T)ds.

Lemma Yhu6 x y:below x y=true ->exists C P,x=Some C/\ y=Some P/\ ple C P.
Proof.
destruct x as[C|],y as[P|];cbn;try discriminate.
intros H;exists C,P;auto using Yhu1.
Qed.




 



 



 
Section Tests.
Let t:prog 64:=Tick.
Let sk:prog 64:=Skip.
Let loop:prog 64:=Loop(Seq t(stackLang.Continue 0)).
Let far:prog 64:=Loop(Loop(stackLang.Break 1)).
Let f0:prog 64:=Seq(stackLang.LocValue 1 2 3) (Return 0).
Let f1:prog 64:=Seq t(Call(Some(sk,(0,(1,1)))) (inl 0)None)%N.
Let f2:prog 64:=Seq f1(RawCall 0)%N.
Let f3:prog 64:=Call None(inr 5)%N None.
Let ds:= [(0,f0);(1,Seq f1(Return 0));(2,f2);(3,f3)]%N.
Let ret z:=body(Some z)None None.
Let good:=mk_data[(0%N,ret 2,Some(ret 1));(1%N,ret(-6),None);(2%N,ret(-11),None);(3%N,ret 3,None)] (Some(ret 8)).




 
Let bad l A:=check_table 5(mk_data l A)ds.


Example loops:cost 5(Yhu3 good)loop=Some nothing/\ cost(-6) (Yhu3 good)loop=None/\
cost 5(Yhu3 good)far=Some(Yhth 1).
Proof. vm_compute;repeat split;reflexivity. Qed.


End Tests.
End QcIJ.

Module QcIK.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j QcIG QcIH.
Import ZArith.
Open Scope N_scope.

 
Lemma level_lmax x y k:level(lmax x y)k=zmax(level x k) (level y k).
Proof.
unfold level. generalize(N.to_nat k);clear k;intros k. revert y k.
induction x as[|u x IH];intros[|v y] [|k];cbn;try reflexivity;
try(destruct u;reflexivity);try(destruct v;reflexivity);try apply IH.
all:match goal with|- context[List.nth ?i ?m None]=>destruct(List.nth i m None);reflexivity end.
Qed.
Lemma Yhu7 d x k:level(List.map(zshift d)x)k=zshift d(level x k).
Proof.
unfold level. generalize(N.to_nat k);clear k;intros k. revert k.
induction x as[|u x IH];intros[|k];cbn;try reflexivity. apply IH.
Qed.
Lemma Yhu8 k z:level(Yhtp k z)k=Some z.
Proof. unfold level,Yhtp. induction(N.to_nat k); [reflexivity|exact IHn]. Qed.

Lemma charge_pmax {a} P Q(r:option(result a)) :charge(pmax P Q)r=zmax(charge P r) (charge Q r).
Proof. destruct r as[[]|];try reflexivity;apply level_lmax. Qed.
Lemma charge_pshift {a} d P(r:option(result a)) :charge(pshift d P)r=zshift d(charge P r).
Proof. destruct r as[[]|];try reflexivity;apply Yhu7. Qed.
Lemma zmax_left x y b:x=Some b ->exists d,zmax x y=Some d/\ (b<=d)%Z.
Proof. intros ->. destruct y as[e|];eexists; (split; [reflexivity|lia]). Qed.
Lemma zmax_right x y b:y=Some b ->exists d,zmax x y=Some d/\ (b<=d)%Z.
Proof. intros ->. destruct x as[e|];eexists; (split; [reflexivity|lia]). Qed.

Lemma Yhu9 {a} P Q(r:option(result a))b:charge P r=Some b ->
exists d,charge(pmax P Q)r=Some d/\ (b<=d)%Z.
Proof. rewrite charge_pmax. apply zmax_left. Qed.
Lemma YhuA {a} P Q(r:option(result a))b:charge Q r=Some b ->
exists d,charge(pmax P Q)r=Some d/\ (b<=d)%Z.
Proof. rewrite charge_pmax. apply zmax_right. Qed.
Lemma YhuB {a} P(x:result a) :charge(Yhti P) (Some x)=charge P(Some x).
Proof. destruct x;reflexivity. Qed.
Lemma YhuC {a} z P(r:option(result a))b:charge P r=Some b ->
charge(Yhts z P)r=Some(match r with None=>z+b|Some _=>b end)%Z.
Proof. destruct r as[[]|];cbn;intros E;rewrite ?E;try reflexivity;exact E. Qed.

Lemma YhuD {a} P Q(x:result a)b:charge P(Some x)=Some b ->
exists d,charge(pthen P Q) (Some x)=Some d/\ (b<=d)%Z.
Proof.
intros E. unfold pthen. destruct(p_next P); [|exists b;split; [exact E|lia]].
apply Yhu9. rewrite YhuB. exact E.
Qed.
Lemma YhuE {a} P Q(r:option(result a))b e:p_next P=Some b ->charge Q r=Some e ->
exists d,charge(pthen P Q)r=Some d/\ (b+e<=d)%Z.
Proof.
intros E F. unfold pthen. rewrite E. apply YhuA. rewrite charge_pshift,F. reflexivity.
Qed.

Lemma YhuF {a} (x y:prog a)P Q(r:option(result a))b: (is_Skip x&&is_Skip y)%bool=false ->
charge P r=Some b ->exists d,charge(Yhtt x y P Q)r=Some d/\ (1+b<=d)%Z.
Proof. intros S E. unfold Yhtt. rewrite S. apply Yhu9. rewrite charge_pshift,E. reflexivity. Qed.
Lemma YhuG {a} (x y:prog a)P Q(r:option(result a))b: (is_Skip x&&is_Skip y)%bool=false ->
charge Q r=Some b ->exists d,charge(Yhtt x y P Q)r=Some d/\ (1+b<=d)%Z/\
((is_Skip x||is_Skip y||noret x||noret y)%bool=false ->r=None -> (2+b<=d)%Z).
Proof.
intros S E. unfold Yhtt. rewrite S.
destruct(is_Skip x||is_Skip y||noret x||noret y)%bool.
- destruct(YhuA(pshift 1 P) (pshift 1 Q)r(1+b))as(d&D&le);
[rewrite charge_pshift,E;reflexivity|]. exists d. split; [exact D|split; [exact le|discriminate]].
- destruct(YhuA(pshift 1 P) (pshift 1(Yhts 1 Q))r(1+match r with None=>1+b|Some _=>b end))as(d&D&le);
[rewrite charge_pshift,(YhuC _ _ _ _ E);reflexivity|].
exists d. split; [exact D|]. split; [destruct r;lia|intros _ ->;lia].
Qed.

 
Theorem YhuH {a} (p:prog a) :forall t n l cs bs,
FST(SND(flatten t p n l cs bs))=noret p.
Proof.
induction p as[ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|p IH|p Hp]
using prog_nested_ind;intros t n l cs bs;cbn[flatten noret].
- destruct ret as[[p1[lr[l1 l2]]]|]; [|reflexivity]. specialize(Hr p1 _ eq_refl).
specialize(Hr false n l cs bs). destruct(flatten false p1 n l cs bs)as[xs[nr1 m1]].
cbn in Hr. destruct h as[[p2[k1 k2]]|]; [|exact Hr].
specialize(Hh p2 _ eq_refl false n m1 cs bs). destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]].
cbn in Hh|- *. rewrite Hr,Hh. reflexivity.
- specialize(IH1 false n l cs bs). destruct(flatten false p1 n l cs bs)as[xs[nr1 m1]].
specialize(IH2 false n m1 cs bs). destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]].
cbn in IH1,IH2. subst. destruct t;reflexivity.
- specialize(IH1 false n l cs bs). destruct(flatten false p1 n l cs bs)as[xs[nr1 m1]].
specialize(IH2 false n m1 cs bs). destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]].
cbn in IH1,IH2. destruct(is_Skip p1)eqn:S1.
{ apply is_Skip_true in S1. subst p1. cbn[noret]. destruct(is_Skip p2);reflexivity. }
destruct(is_Skip p2)eqn:S2.
{ apply is_Skip_true in S2. subst p2. cbn[noret]. rewrite Bool.andb_false_r. reflexivity. }
subst. destruct(noret p1),(noret p2);reflexivity.
- destruct(flatten false p n(l+2) (l::cs) (l+1::bs))as[xs[nr1 m1]]. reflexivity.
- destruct p;try reflexivity;contradiction Hp.
Qed.
End QcIK.

Module QcIL.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j QcIG QcIH QcIK.
Import ZArith.
Open Scope N_scope.

Section Blocks.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split:=
repeat match goal with
|H:code_installed _(append _)_|- _=>progress ci_norm_in H
|H:code_installed _(_++_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _/\ _=>destruct H as[H1 H2]end
|H:code_installed _[]_|- _=>clear H
|H: ?A/\ ?B|- _=>
lazymatch A with
|context[code_installed] =>destruct H
|context[asm_fetch_aux] =>destruct H
|context[loc_to_pc] =>destruct H
end
end.

Ltac lab_cbn:=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.

Ltac sr_destruct H:=
let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&
Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&
Hco&Hcos&Hus&Hust&Hua&Hgd).

Ltac sr_split:=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with|- _/\ _=>split end).

Ltac post_split:=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro:=
let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.

Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac:=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at:=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C=>
match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.


 
Ltac outcomes:=
let r:=fresh "r" in let u:=fresh "u" in let E:=fresh "E" in
intros r u E ? ?;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;
injection E as<- <-;try congruence.

Lemma credited_Skip R s: (0<=R)%Z ->credited R(Yhth 0) (Skip,s).
Proof.
intros pos. apply(Yhtl R _ 0); [exact pos|apply flat_Skip|]. outcomes.
all:exists 0%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Inst R i s: (0<=R)%Z ->credited R(Yhth 1) (stackLang.Inst i,s).
Proof.
intros pos. apply(Yhtl R _ 1); [exact pos|apply flat_Inst|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_LocValue R r l1 l2 s: (0<=R)%Z ->credited R(Yhth 1) (stackLang.LocValue r l1 l2,s).
Proof.
intros pos. apply(Yhtl R _ 1); [exact pos|apply flat_LocValue|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_CodeBufferWrite R r1 r2 s: (0<=R)%Z ->credited R(Yhth 1) (CodeBufferWrite r1 r2,s).
Proof.
intros pos. apply(Yhtl R _ 1); [exact pos|apply flat_CodeBufferWrite|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_FFI R i p1 l1 p2 l2 ret s: (0<=R)%Z ->credited R(mk_price(Some 2%Z)None None(Some 2%Z) [] []) (FFI i p1 l1 p2 l2 ret,s).
Proof.
intros pos. apply(Yhtl R _ 2); [exact pos|apply flat_FFI|]. outcomes.
all:exists 2%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Halt R v s: (0<=R)%Z ->credited R(Yhto 1) (stackLang.Halt v,s).
Proof.
intros pos. apply(Yhtl R _ 1); [exact pos|apply flat_Halt|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Return R v s: (0<=R)%Z ->credited R(Yhtm 1) (Return v,s).
Proof.
intros pos. apply(Yhtl R _ 1); [exact pos|apply flat_Return|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Raise R v s: (0<=R)%Z ->credited R(Yhtn 1) (Raise v,s).
Proof.
intros pos. apply(Yhtl R _ 1); [exact pos|apply flat_Raise|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Break R k s: (0<=R)%Z ->credited R(Yhtq k 1) (stackLang.Break k,s).
Proof.
intros pos. apply(Yhtl R _ 1); [exact pos|apply flat_Break|]. outcomes.
all:exists 1%Z; (split; [apply Yhu8|lia]).
Qed.
Lemma credited_Continue R k s: (0<=R)%Z ->credited R(Yhtr k 0) (stackLang.Continue k,s).
Proof.
intros pos. apply(Yhtl R _ 0); [exact pos|apply flat_Continue|]. outcomes.
all:exists 0%Z; (split; [apply Yhu8|lia]).
Qed.

 
Lemma credited_Tick R s:credited R(Yhth(-R)) (Tick,s).
Proof.
intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
fl_norm Hci. ci_split. pose proof(sr_clock _ _ Hs)as Hc. pose proof(sr_failed _ _ Hs)as Hf.
destruct(clock s=? 0)eqn:Ec;injection He as<- <-; [congruence|].
apply N.eqb_neq in Ec. exists(-R)%Z,0, (inc_pc(labSem.dec_clock t1)). split; [reflexivity|].
split; [unfold spent;cbn[clock dec_clock set_clock];replace(Z.of_N(clock s)-Z.of_N(clock s-1))%Z with 1%Z by lia;lia|].
split; [intros nz;exfalso;apply nz;reflexivity|]. unfold fc_post.
cbn[halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
- intros ck1. rewrite(lev_inst _ asm.Skip[]0); [|cbn;lia|eassumption].
cbn[asm_inst failed labSem.set_clock]. rewrite Hf. rewrite linc_pc_clock.
change(labSem.set_clock(labSem.clock(inc_pc(labSem.dec_clock t1)) +ck1) (inc_pc(labSem.dec_clock t1)))
with(labSem.set_clock(labSem.clock t1 - 1+ck1) (inc_pc t1)).
f_equal. f_equal. lia.
- split; [cbn;lia|]. apply(state_rel_with_pc(pc t1+1)),state_rel_dec_clock,Hs.
Qed.

 
Lemma credited_ShMemOp R op r0 ad0 s: (0<=R)%Z ->
credited R(mk_price(Some(-R)%Z)None None(Some 0%Z) [] []) (ShMemOp op r0 ad0,s).
Proof.
intros pos t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
pose proof(evaluate_clock _ _ _ _ He)as less. destruct ad0 as[ad w]. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite word_exp_addr in He.
destruct(FLOOKUP(regs s)ad)as[[v|]|]eqn:Ead;try(injection He as<- <-;congruence).
fl_norm Hci. ci_split. pose proof(sr_clock _ _ Hs)as Hc.
destruct(clock s=? 0)eqn:Ec0; [injection He as<- <-;congruence|].
apply N.eqb_neq in Ec0. pose proof(shm_sim op r0 ad w v s t1 r s2 Hs Ead He Hr)as Hok.
unfold shm_ok in Hok. destruct r as[x|].
- destruct x;try contradiction. destruct Hok as[Hsh Hf].
exists 0%Z,0,t1. split; [reflexivity|]. split; [unfold spent;nia|]. split; [intros _;lia|]. cbn[fc_post halt_view]. split.
+rewrite N.add_0_r,lset_clock_same. rewrite(lev_shm _ op r0(Addr ad w) []0); [|lia|eassumption].
rewrite Hsh. reflexivity.
+rewrite Hf. sr_destruct Hs. exact Hffi.
- destruct Hok as(f&l' &t' &Hsh&Hsr&Hpc&Hcd&Hck&R1&R2&R3&R4&R5).
assert(Hc2:labSem.clock t'=clock s2)by exact(sr_clock _ _ Hsr).
exists(-R)%Z,0, (set_io_fp_regs(shift_seq 1(io_fp_regs t')) (set_io_regs(shift_seq 1(io_regs t'))t')).
split; [reflexivity|]. split; [unfold spent;replace(Z.of_N(clock s)-Z.of_N(clock s2))%Z with 1%Z by lia;lia|].
split; [intros bad;contradiction bad;reflexivity|].
cbn[fc_post halt_view OPTION_MAP]. post_split;try assumption.
+intros ck1. rewrite(lev_shm _ op r0(Addr ad w) []0); [|cbn;lia|eassumption].
rewrite share_mem_op_set_clock,Hsh. cbn beta iota. rewrite lset_io_clock.
cbn[io_fp_regs io_regs labSem.set_clock].
change(labSem.clock(set_io_fp_regs(shift_seq 1(io_fp_regs t')) (set_io_regs(shift_seq 1(io_regs t'))t')))
with(labSem.clock t').
f_equal. f_equal. lia.
+cbn. rewrite Hcd. apply isPREFIX_REFL.
+split; [|exact Hsr]. cbn[pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.

Definition leaf(p:prog a) :bool:=match p with
|Skip|stackLang.Inst _|stackLang.LocValue _ _ _|CodeBufferWrite _ _|Tick|ShMemOp _ _ _
|FFI _ _ _ _ _ _|stackLang.Halt _|Return _|Raise _|stackLang.Break _|stackLang.Continue _=>true
|_=>false end.
Theorem YhuI R T p P s: (0<=R)%Z ->leaf p=true ->cost R T p=Some P ->credited R P(p,s).
Proof.
intros pos L E. destruct p;cbn[leaf]in L;try discriminate L;cbn[cost]in E;injection E as<-;
first[apply credited_Skip|apply credited_Inst|apply credited_LocValue|apply credited_CodeBufferWrite
|apply credited_Tick|apply credited_ShMemOp|apply credited_FFI|apply credited_Halt|apply credited_Return
|apply credited_Raise|apply credited_Break|apply credited_Continue];exact pos.
Qed.
End Blocks.
End QcIL.

Module QcIM.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j QcIG QcIH QcIK.
Import ZArith.
Open Scope N_scope.

Section Sequence.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split:=
repeat match goal with
|H:code_installed _(append _)_|- _=>progress ci_norm_in H
|H:code_installed _(_++_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _/\ _=>destruct H as[H1 H2]end
|H:code_installed _[]_|- _=>clear H
|H: ?A/\ ?B|- _=>
lazymatch A with
|context[code_installed] =>destruct H
|context[asm_fetch_aux] =>destruct H
|context[loc_to_pc] =>destruct H
end
end.

Ltac lab_cbn:=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.

Ltac sr_destruct H:=
let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&
Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&
Hco&Hcos&Hus&Hust&Hua&Hgd).

Ltac sr_split:=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with|- _/\ _=>split end).

Ltac post_split:=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro:=
let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.

Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac:=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at:=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C=>
match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.

Theorem YhuJ R P Q c1 c2 s:credited R P(c1,s) ->
(forall u,evaluate(c1,s)=(None,u) ->credited R Q(c2,u)) ->credited R(pthen P Q) (Seq c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite fix_clock_evaluate in He.
destruct(evaluate(c1,s))as[res1 s1]eqn:E1.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca1 Hca2].
cbn[flatten]in Hci.
destruct(flatten false c1 n l cs bs)as[xs[nr1 m1]]eqn:F1.
destruct(flatten false c2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
assert(Hci1:code_installed(pc t1) (append xs) (labSem.code t1) /\
code_installed(pc t1+LENGTH(FILTER(negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\
LENGTH(FILTER(negb ∘ is_Label) (append(FST(if t then
(Append(Append xs(List[Label n 1 0]))ys, (nr1||nr2,m2))
else(Append xs ys, (nr1||nr2,m2)))))) =
LENGTH(FILTER(negb ∘ is_Label) (append xs)) +LENGTH(FILTER(negb ∘ is_Label) (append ys))).
{ destruct t;cbn[FST fst]in Hci|- *;rewrite ?append_Append, ?append_List in Hci|- *;
rewrite<- ?app_assoc in Hci|- *;cbn[app]in Hci|- *;
apply code_installed_append_imp in Hci as[Hx Hy]; (split; [exact Hx|]);
[cbn[code_installed is_Label]in Hy;destruct Hy as[_ Hy]|];
(split; [exact Hy|]);rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|];reflexivity. }
destruct Hci1 as(Hx&Hy&Hlen).
destruct res1 as[x|].
- injection He as<- <-.
destruct(first false(SOME x)s1 n l cs bs t1 E1 Hr Hto Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)
as(b1&ck&t2&price1&B&remain&Hp).
destruct(YhuD P Q x b1 price1)as(d&price&le).
exists d,ck,t2. split; [exact price|]. split; [cbn[snd]in B;lia|]. split; [exact remain|]. cbn[fst snd]in Hp. rewrite F1 in Hp. eapply post_lines; [discriminate|exact Hp].
- destruct(first false NONE s1 n l cs bs t1 E1 ltac:(discriminate)ltac:(discriminate)Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)
as(b1&ck&t2&price1&B&remain&Hp1).
cbn[fst snd]in Hp1. rewrite F1 in Hp1. cbn[FST fst]in Hp1. pose proof Hp1 as Hp1'.
cbn[fc_post halt_view OPTION_MAP]in Hp1'.
destruct Hp1' as(_&F1' &F2' &F3' &F4' &F5' &Hpre&Hpc&Hs1).
assert(Hci2:code_installed(pc t2) (append ys) (labSem.code t2)).
{ rewrite Hpc. exact(code_installed_isPREFIX _ _ _ _(conj Hy Hpre)). }
assert(Hev2:EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t2))) (cs++bs++ [0])).
{ exact(every_is_some_loc_to_pc_prefix n _ _ _(conj Hev Hpre)). }
rewrite<- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
destruct(second s1 eq_refl false r s2 n m1 cs bs t2 He Hr Hto Hs1 Hca2 ltac:(cbn[fst snd];rewrite F2;exact Hci2)Hev2)
as(b2&ck' &t3&price2&B2&remain2&Hp2).
cbn[fst snd]in Hp2. rewrite F2 in Hp2. cbn[FST fst]in Hp2.
destruct(YhuE P Q r b1 b2 price1 price2)as(d&price&le).
exists d, (ck+ck'),t3. split; [exact price|]. split; [cbn[snd]in B,B2;unfold spent in*;lia|]. split; [exact remain2|]. eapply post_trans; [exact Hp1|exact Hp2|]. cbn[fst flatten]. rewrite F1,F2. exact Hlen.
Qed.
End Sequence.
End QcIM.

Module QcIN.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j QcIG QcIH QcIK.
Import ZArith.
Open Scope N_scope.

Section Conditional.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split:=
repeat match goal with
|H:code_installed _(append _)_|- _=>progress ci_norm_in H
|H:code_installed _(_++_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _/\ _=>destruct H as[H1 H2]end
|H:code_installed _[]_|- _=>clear H
|H: ?A/\ ?B|- _=>
lazymatch A with
|context[code_installed] =>destruct H
|context[asm_fetch_aux] =>destruct H
|context[loc_to_pc] =>destruct H
end
end.

Ltac lab_cbn:=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.

Ltac sr_destruct H:=
let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&
Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&
Hco&Hcos&Hus&Hust&Hua&Hgd).

Ltac sr_split:=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with|- _/\ _=>split end).

Ltac post_split:=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro:=
let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.

Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac:=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at:=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C=>
match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.

Lemma skip_price R P p s t1 n cs bs:credited R P(p,s) ->state_rel s t1 ->
EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++ [0]) ->
is_Skip p=true ->exists e,p_next P=Some e/\ (0<=e)%Z.
Proof.
intros H Hs Hev S. apply is_Skip_true in S. subst p.
destruct(H false None s n 0 cs bs t1(evaluate_Skip s)ltac:(discriminate)ltac:(discriminate)Hs eq_refl Logic.I Hev)
as(e&ck&t2&E&le&_). exists e. split; [exact E|]. unfold spent in le. cbn[snd]in le. lia.
Qed.

Theorem YhuK R P Q cmp r1 ri c1 c2 s:credited R P(c1,s) ->credited R Q(c2,s) ->
credited R(Yhtt c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var r1 s)as[x|]eqn:Ex; [|injection He as<- <-;congruence].
destruct(get_var_imm ri s)as[y|]eqn:Ey; [|injection He as<- <-;congruence].
destruct(wordSem.word_cmp cmp x y)as[b|]eqn:Eb; [|injection He as<- <-;congruence].
assert(Rx:read_reg r1 t1=x)by(unfold get_var in Ex;exact(sr_regs _ _ _ _ Hs Ex)).
assert(Ry:reg_imm ri t1=y)by exact(state_rel_get_var_imm _ _ _ _(conj Hs Ey)).
assert(Ecmp:wordSem.word_cmp cmp(read_reg r1 t1) (reg_imm ri t1) =SOME b)by(rewrite Rx,Ry;exact Eb).
assert(Encmp:wordSem.word_cmp(negate cmp) (read_reg r1 t1) (reg_imm ri t1) =SOME(negb b))
by(rewrite word_cmp_negate,Ecmp;reflexivity).
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca1 Hca2].
cbn[fst flatten]in Hci|- *.
destruct(flatten false c1 n l cs bs)as[xs[nr1 m1]]eqn:F1.
destruct(flatten false c2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
pose proof(YhuH c1 false n l cs bs)as flag1. rewrite F1 in flag1. cbn[FST SND fst snd]in flag1.
pose proof(YhuH c2 false n m1 cs bs)as flag2. rewrite F2 in flag2. cbn[FST SND fst snd]in flag2.
pose proof(skip_price R P c1 s t1 n cs bs first Hs Hev)as skip1.
pose proof(skip_price R Q c2 s t1 n cs bs second Hs Hev)as skip2.
assert(IH1:forall t1',state_rel s t1' ->link_reg t1' =link_reg t1 ->len_reg t1' =len_reg t1 ->
ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->
code_installed(pc t1') (append xs) (labSem.code t1') ->
EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs++bs++ [0]) ->
evaluate(c1,s) = (r,s2) ->
exists d ck t2, ((is_Skip c1&&is_Skip c2)%bool=false ->charge(Yhtt c1 c2 P Q)r=Some d) /\ (1+Z.of_N ck<=d+R*spent s s2)%Z/\ (halt_view r<>None ->clock s2<=labSem.clock t2) /\ fc_post r s2 t1' t2 ck(append xs)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(first false r s2 n l cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca1)
ltac:(cbn[fst];rewrite F1;exact Hc')Hv')as(e&ck&t2&price&bound&remaining&Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F1 in Hp.
destruct(is_Skip c1&&is_Skip c2)%bool eqn:both.
{ exists(1+e)%Z,ck,t2. split; [discriminate|]. split; [lia|]. auto. }
destruct(YhuF c1 c2 P Q r e both price)as(d&D&le).
exists d,ck,t2. split; [auto|]. split; [lia|]. auto. }
assert(IH2:forall t1',state_rel s t1' ->link_reg t1' =link_reg t1 ->len_reg t1' =len_reg t1 ->
ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->
code_installed(pc t1') (append ys) (labSem.code t1') ->
EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs++bs++ [0]) ->
evaluate(c2,s) = (r,s2) ->
exists d ck t2, ((is_Skip c1&&is_Skip c2)%bool=false ->charge(Yhtt c1 c2 P Q)r=Some d) /\ (1+Z.of_N ck<=d+R*spent s s2)%Z/\
((is_Skip c1||is_Skip c2||noret c1||noret c2)%bool=false ->r=None -> (2+Z.of_N ck<=d+R*spent s s2)%Z) /\ (halt_view r<>None ->clock s2<=labSem.clock t2) /\ fc_post r s2 t1' t2 ck(append ys)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(second false r s2 n m1 cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca2)
ltac:(cbn[fst];rewrite F2;exact Hc')Hv')as(e&ck&t2&price&bound&remaining&Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F2 in Hp.
destruct(is_Skip c1&&is_Skip c2)%bool eqn:both.
{ exists(1+e)%Z,ck,t2. split; [discriminate|]. split; [lia|].
split; [apply Bool.andb_true_iff in both as[->_];discriminate|]. auto. }
destruct(YhuG c1 c2 P Q r e both price)as(d&D&le&more).
exists d,ck,t2. split; [auto|]. split; [lia|]. split; [intros X Y;specialize(more X Y);lia|]. auto. }
clear first second.
destruct(is_Skip c1)eqn:S1, (is_Skip c2)eqn:S2;cbn[andb FST fst]in Hci|- *.
-  
apply is_Skip_true in S1,S2;subst c1 c2.
destruct b;rewrite evaluate_Skip in He;injection He as<- <-.
all:destruct(skip1 eq_refl)as(e1&X1&Y1), (skip2 eq_refl)as(e2&X2&Y2).
all:exists(Z.max e1 e2),0,t1;split; [cbn;rewrite X1,X2;reflexivity|];split; [unfold spent;lia|];split; [intros bad;contradiction bad;reflexivity|];rewrite append_List;exact(post_refl _ _ _ _ _ Hs).
-  
apply is_Skip_true in S1;subst c1.
rewrite ?append_Append, ?append_List in Hci|- *. rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
ci_split. destruct b.
+rewrite evaluate_Skip in He;injection He as<- <-.
destruct(skip1 eq_refl)as(e&X&Y).
destruct(YhuF(a:=a)Skip c2 P Q None e S2 X)as(d&D&le).
exists d, (1+0), (upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1). split; [exact D|]. split; [unfold spent;lia|]. split; [intros bad;contradiction bad;reflexivity|].
eapply post_jump_sub.
*eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
*apply post_refl,state_rel_with_pc,Hs.
*len_tac.
+destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
*eapply jc_not_taken; [eassumption|exact Ecmp].
*exact Hp.
*cbn[pc upd_pc set_pc]. len_tac.
-  
apply is_Skip_true in S2;subst c2.
rewrite ?append_Append, ?append_List in Hci|- *. rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
ci_split. destruct b.
+destruct(IH1(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
*eapply jc_not_taken; [eassumption|exact Encmp].
*exact Hp.
*cbn[pc upd_pc set_pc]. len_tac.
+rewrite evaluate_Skip in He;injection He as<- <-.
destruct(skip2 eq_refl)as(e&X&Y).
destruct(YhuG(a:=a)c1 Skip P Q None e ltac:(rewrite S1;reflexivity)X)as(d&D&le&_).
exists d, (1+0), (upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1). split; [exact D|]. split; [unfold spent;lia|]. split; [intros bad;contradiction bad;reflexivity|].
eapply post_jump_sub.
*eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
*apply post_refl,state_rel_with_pc,Hs.
*len_tac.
-  
pose proof(@no_ret_correct a c ffi_t false c1 n l cs bs)as NR1. rewrite F1 in NR1. cbn[FST SND fst snd]in NR1.
pose proof(@no_ret_correct a c ffi_t false c2 n m1 cs bs)as NR2. rewrite F2 in NR2. cbn[FST SND fst snd]in NR2.
destruct nr1; [|destruct nr2];cbn[FST fst]in Hci|- *;
rewrite ?append_Append, ?append_List in Hci|- *;rewrite<- ?app_assoc in Hci|- *;cbn[app]in Hci|- *;
ci_split.
+destruct b.
*assert(Hrn:r<>NONE)by(intros ->;specialize(NR1 eq_refl s);rewrite He in NR1;discriminate).
destruct(IH1(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Encmp].
-- apply(post_lines _ _ _ _ _(append xs) (append xs++Label n m2 0::append ys)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
*destruct(IH2(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+destruct b.
*destruct(IH1(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
*assert(Hrn:r<>NONE)by(intros ->;specialize(NR2 eq_refl s);rewrite He in NR2;discriminate).
destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Ecmp].
-- apply(post_lines _ _ _ _ _(append ys) (append ys++Label n m2 0::append xs)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
+destruct b.
*destruct(IH1(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)) +1)t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
*destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
destruct r as[r'|].
-- exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
++eapply jc_not_taken; [eassumption|exact Ecmp].
++apply(post_lines _ _ _ _ _(append ys) (append ys++LabAsm(Jump(Lab n(m2+1))) (n2w 0) []0::
Label n m2 0::append xs++ [Label n(m2+1)0])); [discriminate|exact Hp].
++cbn[pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn[fc_post halt_view OPTION_MAP]in Hp'.
destruct Hp' as(_&_&_&_&_&_&Hpre&Hpc&Hs2).
cbn[pc upd_pc set_pc]in Hpc. cbn[labSem.code upd_pc set_pc]in Hpre.
match goal with
|Hj:asm_fetch_aux _ _=SOME(LabAsm(Jump(Lab n(m2+1)))_ _ _),
Hl:loc_to_pc n(m2+1)_=SOME ?E|- _=>
pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre))as Hj';
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hl Hpre))as Hl';
exists d, (1+ (ck+ (1+0))), (upd_pc E t2)
end.
split; [apply price;reflexivity|]. split; [specialize(more ltac:(rewrite<- flag1, <- flag2;reflexivity)eq_refl);lia|]. split; [intros bad;contradiction bad;reflexivity|].
set(JT:=LabAsm(Jump(Lab n(m2+1))) (n2w 0) []0::Label n m2 0::
append xs++ [Label n(m2+1)0]).
eapply(post_jump_sub _ _ _ _ _ _(append ys++JT)).
++eapply jc_not_taken; [eassumption|exact Ecmp].
++eapply(post_trans _ _ _ _ _ _ _ _(append ys)JT(append ys++JT)); [exact Hp| |].
**eapply(post_jump_sub _ _ _ _ _ _[]JT).
--- eapply jump_taken; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
--- apply post_refl,state_rel_with_pc,Hs2.
--- rewrite Hpc. subst JT. len_tac.
**rewrite LENGTH_FILTER_app. reflexivity.
++subst JT. cbn[pc upd_pc set_pc]. len_tac.
Qed.


End Conditional.
End QcIN.

Module QcIO.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j.
Import ZArith.
Import QcIH QcIG.
Section CreditedLoop.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split:=
repeat match goal with
|H:code_installed _(append _)_|- _=>progress ci_norm_in H
|H:code_installed _(_++_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _/\ _=>destruct H as[H1 H2]end
|H:code_installed _[]_|- _=>clear H
|H: ?A/\ ?B|- _=>
lazymatch A with
|context[code_installed] =>destruct H
|context[asm_fetch_aux] =>destruct H
|context[loc_to_pc] =>destruct H
end
end.

Ltac lab_cbn:=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.

Ltac sr_destruct H:=
let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&
Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&
Hco&Hcos&Hus&Hust&Hua&Hgd).

Ltac sr_split:=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with|- _/\ _=>split end).

Ltac post_split:=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro:=
let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.

Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac:=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at:=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C=>
match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.

 
Lemma loop_round R B P(res:option(result a))d:Yhtu R B=Some P ->
cont_loop res=true ->charge B res=Some d -> (d<=R)%Z.
Proof.
unfold Yhtu. intros rule more E. apply cont_loop_IMP in more.
destruct(p_next B)as[x|]eqn:X, (level(p_continue B)0)as[y|]eqn:Y;cbn[zmax]in rule;
match type of rule with
| (if(?q<=?R)%Z then _ else _)=_=>destruct(Z.leb_spec q R); [clear rule|discriminate rule]
|_=>idtac end;
destruct more as[->| ->];cbn[charge]in E;rewrite ?X, ?Y in E;try discriminate E;
injection E as<-;lia.
Qed.

Lemma level_tl l k:k<>0 ->level(List.tl l) (k-1)=level l k.
Proof.
intros nz. unfold level. replace(N.to_nat k)with(Datatypes.S(N.to_nat(k-1)))by lia.
destruct l; [destruct(N.to_nat(k-1));reflexivity|reflexivity].
Qed.

 
Lemma loop_exit R B P(res:option(result a)) :Yhtu R B=Some P ->
cont_loop res=false ->charge P(exit_loop res)=charge B res.
Proof.
intros rule stop.
assert(E:P=mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B)
(List.tl(p_break B)) (List.tl(p_continue B)))
by(unfold Yhtu in rule;cbv zeta in rule;
match type of rule with(if ?q then _ else _)=_=>destruct q end;congruence).
subst P. clear rule. destruct res as[x|]; [|discriminate stop].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in stop|-*;try reflexivity.
- destruct(N.eqb_spec k 0)as[->|nz]; [reflexivity|]. exact(level_tl _ _ nz).
- apply N.eqb_neq in stop. exact(level_tl _ _ stop).
Qed.

 
Lemma YhuL R B P c1 s:
Yhtu R B=Some P ->credited R B(c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) ->cont_loop res=true ->clock u<>0 ->
credited R P(Loop c1,dec_clock u)) ->credited R P(Loop c1,s).
Proof.
intros rule body_price IH. rename B into inner. fc_intro.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite fix_clock_evaluate in He. unfold STOP in He.
destruct(evaluate(c1,s))as[res s1]eqn:E1.
cbn[call_args]in Hca.
cbn[flatten]in Hci|- *.
destruct(flatten false c1 n(l+2) (l::cs) ((l+1) ::bs))as[xs[nr1 m1]]eqn:F1.
cbn[FST fst]in Hci|- *. rewrite ?append_Append, ?append_List in Hci|- *.
rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
assert(Hci_all:True ->code_installed(pc t1) (Label n l 0::append xs++
[LabAsm(Jump(Lab n l)) (n2w 0) []0;Label n(l+1)0]) (labSem.code t1))by(intros _;exact Hci).
ci_split.
match goal with
|H1:loc_to_pc n l _=SOME ?P1,H2:loc_to_pc n(l+1)_=SOME ?P2|- _=>
rename H1 into Ll;rename H2 into Ll1
end.
assert(Hev1:EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) ((l::cs) ++ ((l+1) ::bs) ++ [0])).
{ unfold is_true in*. rewrite EVERY_Forall in Hev|- *. cbn[app]. constructor; [rewrite Ll;reflexivity|].
apply Forall_app in Hev as[Hc Hbs]. apply Forall_app;split; [exact Hc|].
constructor; [rewrite Ll1;reflexivity|exact Hbs]. }
destruct(body_price false res s1 n(l+2) (l::cs) ((l+1) ::bs)t1 E1
ltac:(intros ->;destruct(cont_loop(SOME Error))eqn:X; [discriminate X|];
injection He as<- <-;exact(Hr eq_refl))
ltac:(intros ->;cbn[cont_loop exit_loop]in He;injection He as<- <-;exact(Ht eq_refl))
Hs Hca ltac:(cbn[fst];rewrite F1;ci_at)Hev1)as(d&ck&t2&paid&bound&remain&Hp). cbn[snd]in bound.

cbn[fst]in Hp. rewrite F1 in Hp. cbn[FST fst]in Hp.
match goal with
|H:asm_fetch_aux _ _=SOME(LabAsm(Jump(Lab n l))_ _ _) |- _=>rename H into Hjmp
end.
destruct(cont_loop res)eqn:Ecl.
-  
assert(J: (forall ck1,labSem.evaluate(labSem.set_clock(labSem.clock t1+ck+ck1)t1) =
labSem.evaluate(labSem.set_clock(labSem.clock t2+ck1)t2)) /\
len_reg t2=len_reg t1/\ ptr_reg t2=ptr_reg t1/\ len2_reg t2=len2_reg t1/\
ptr2_reg t2=ptr2_reg t1/\ link_reg t2=link_reg t1/\
isPREFIX(labSem.code t1) (labSem.code t2) /\ state_rel s1 t2/\
asm_fetch_aux(pc t2) (labSem.code t2) =SOME(LabAsm(Jump(Lab n l)) (n2w 0) []0)).
{ apply cont_loop_IMP in Ecl. destruct Ecl as[->| ->].
- cbn[fc_post halt_view OPTION_MAP]in Hp. destruct Hp as(A&B&C&D&E&F&G&Hpc&Hs1).
repeat(split; [assumption|]).
rewrite Hpc. exact(afa_isPREFIX _ _ _ _(conj Hjmp G)).
- cbn[fc_post halt_view OPTION_MAP result_view]in Hp. rewrite find_lab_cons_0 in Hp.
destruct Hp as(A&B&C&D&E&F&G&Hs1&Hj). cbn[code_installed is_Label]in Hj.
repeat(split; [assumption|]). exact(proj1 Hj). }
destruct J as(Hev2&R1&R2&R3&R4&R5&Hpre&Hs1&Hj).
pose proof(sr_clock _ _ Hs1)as Hc2.
destruct(clock s1=? 0)eqn:Ec0.
+injection He as<- <-. exfalso;exact(Ht eq_refl).
+apply N.eqb_neq in Ec0.
specialize(IH res s1 eq_refl Ecl Ec0).
pose proof(loop_round _ _ _ _ _ rule Ecl paid)as cheap.
set(t1' :=upd_pc(pc t1) (labSem.dec_clock t2)).
assert(Hs1' :state_rel(dec_clock s1)t1')by(apply state_rel_with_pc,state_rel_dec_clock,Hs1).
assert(Ll' :loc_to_pc n l(labSem.code t2) =SOME(pc t1))by exact(loc_to_pc_isPREFIX _ _ _ _ _(conj Ll Hpre)).
destruct(IH false r s2 n l cs bs t1' He Hr Ht Hs1'
ltac:(cbn[fst call_args];subst t1';cbn[upd_pc set_pc labSem.dec_clock labSem.set_clock
ptr_reg len_reg ptr2_reg len2_reg link_reg];rewrite R1,R2,R3,R4,R5;exact Hca)
ltac:(cbn[fst flatten];rewrite F1;cbn[FST fst];rewrite ?append_Append, ?append_List;
rewrite<- ?app_assoc;cbn[app];subst t1';cbn[pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];
exact(code_installed_isPREFIX _ _ _ _(conj(Hci_all Logic.I)Hpre)))
ltac:(subst t1';exact(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev Hpre))))
as(e&ck3&t3&paid3&bound3&remain3&Hp3).
cbn[fst flatten]in Hp3. rewrite F1 in Hp3. cbn[FST fst]in Hp3.
rewrite ?append_Append, ?append_List in Hp3. rewrite<- ?app_assoc in Hp3. cbn[app]in Hp3.
exists e, (ck+ck3),t3. split; [exact paid3|]. split;
[clear - cheap bound bound3 Ec0;cbn[fst snd]in bound3;unfold spent in*;
change(clock(dec_clock s1))with(clock s1-1)in bound3;
rewrite N2Z.inj_sub in bound3 by lia;rewrite N2Z.inj_add;change(Z.of_N 1)with 1%Z in bound3;lia|]. split; [exact remain3|].
apply(post_step _ _ _ t1' _ _ _ _(Label n l 0::append xs++
[LabAsm(Jump(Lab n l)) (n2w 0) []0;Label n(l+1)0])_ _ _); [|exact Hp3| | | | | | |].
*intros K. rewrite Hev2. subst t1'. apply(jump_taken0 t2 n l(n2w 0) []0); [lia|exact Hj|exact Ll'].
*exact R1.
*exact R2.
*exact R3.
*exact R4.
*exact R5.
*exact Hpre.
*reflexivity.
-  
injection He as<- <-.
pose proof(eq_trans(loop_exit _ _ _ _ rule Ecl)paid)as due.
destruct res as[x|]; [|discriminate Ecl].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in Ecl,due|- *.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+destruct(k=? 0)eqn:Ek.
*apply N.eqb_eq in Ek;subst k. exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|].
cbn[fc_post halt_view OPTION_MAP result_view]in Hp|- *.
rewrite find_lab_cons_0 in Hp. destruct Hp as(A&B&C&D&E&F&G&_&Hw).
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Ll1 G))as Ll1'.
destruct(Hw _ Ll1')as[Hw1 Hw2].
post_split;try assumption. split; [|exact Hw2]. rewrite<- Hw1. len_tac.
*exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn[OPTION_MAP result_view]. f_equal. f_equal.
apply N.eqb_neq in Ek. replace k with((k - 1) +1)at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+apply N.eqb_neq in Ecl.
exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn[OPTION_MAP result_view]. f_equal. f_equal.
replace k with((k - 1) +1)at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exfalso;exact(Hr eq_refl).
Qed.

 


End CreditedLoop.
End QcIO.

Module QcIP.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j QcIG QcIH.
Import ZArith.

 
Lemma YhuM {a} R F(r:option(result a)) :bad_fun_return r=false ->
charge(Yhtw R F)r=charge(Yhtv R F)r.
Proof.
assert(none:forall x,zmax None x=x)by(intros[x|];reflexivity).
destruct r as[[]|];intros E;try discriminate E;try reflexivity;apply none.
Qed.
Lemma YhuN {a} R F(r:option(result a))b:bad_fun_return r=false ->
charge F r=Some b ->charge(Yhtv R F)r=Some(-R+b)%Z.
Proof. destruct r as[[]|];cbn;try discriminate;intros _ ->;reflexivity. Qed.

Section TailCalls.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split:=
repeat match goal with
|H:code_installed _(append _)_|- _=>progress ci_norm_in H
|H:code_installed _(_++_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _/\ _=>destruct H as[H1 H2]end
|H:code_installed _[]_|- _=>clear H
|H: ?A/\ ?B|- _=>
lazymatch A with
|context[code_installed] =>destruct H
|context[asm_fetch_aux] =>destruct H
|context[loc_to_pc] =>destruct H
end
end.

Ltac lab_cbn:=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.

Ltac sr_destruct H:=
let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&
Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&
Hco&Hcos&Hus&Hust&Hua&Hgd).

Ltac sr_split:=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with|- _/\ _=>split end).

Ltac post_split:=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro:=
let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.

Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac:=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at:=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C=>
match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.


Lemma YhuO s u:clock s<>0 ->spent s u=(1+spent(dec_clock s)u)%Z.
Proof. intros nz. unfold spent. change(clock(dec_clock s))with(clock s-1). lia. Qed.

Lemma YhuP R F s res s' t1 t1' (L L':list(line a))n cs bs n' cs' bs' :
bad_fun_return res=false ->clock s<>0 ->
(forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+0+K)t1) =
labSem.evaluate(labSem.set_clock(labSem.clock t1' +K)t1')) ->
len_reg t1'=len_reg t1 ->ptr_reg t1'=ptr_reg t1 ->len2_reg t1'=len2_reg t1 ->
ptr2_reg t1'=ptr2_reg t1 ->link_reg t1'=link_reg t1 ->
isPREFIX(labSem.code t1) (labSem.code t1') ->
(exists b ck t2,charge F res=Some b/\ (Z.of_N ck<=b+R*spent(dec_clock s)s')%Z/\
(halt_view res<>None ->clock s'<=labSem.clock t2) /\ fc_post res s' t1' t2 ck L' n' cs' bs') ->
exists b ck t2,charge(Yhtv R F)res=Some b/\ (Z.of_N ck<=b+R*spent s s')%Z/\
(halt_view res<>None ->clock s'<=labSem.clock t2) /\ fc_post res s' t1 t2 ck L n cs bs.
Proof.
intros Hb nz Hstep E1 E2 E3 E4 E5 Hpre(b&ck&t2&Ch&bound&remain&Hp).
destruct(YajL ck res s' t1 t1' 0 L L' n cs bs n' cs' bs' Hb Hstep E1 E2 E3 E4 E5 Hpre)
as(ck' &t3&le&rest).
{ exists ck,t2. split;[lia|split;[exact remain|exact Hp]]. }
exists(-R+b)%Z,ck',t3. split;[exact(YhuN _ _ _ _ Hb Ch)|]. split;[|exact rest].
rewrite(YhuO _ _ nz),Z.mul_add_distr_l. lia.
Qed.

Theorem credited_Call_none R dest F s:
(forall p,find_code dest(regs s) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->
credited R(Yhtv R F) (Call None dest None,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
replace(negb(bool_decide(@NONE(prog a* (N*N)) =NONE)))with false in He
by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
pose proof(sr_clock _ _ Hs)as Hc.
fl_norm Hci. ci_split.
destruct(clock s=? 0)eqn:Ec0.
- injection He as<- <-. congruence.
- apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
destruct(call_jump s t1 dest(regs s)prog0 Hs ltac:(lia) (fun _ _=>eq_refl)Ef ltac:(eassumption))
as(loc&pc0&El&Hl&Hstep).
destruct(sr_code _ _ _ _ Hs El)as(Hca0&pc0' &Hcp0&Hl0). rewrite Hl in Hl0. injection Hl0 as<-.

set(t1' :=upd_pc pc0(labSem.dec_clock t1)).
apply(YhuP R F s _ _ t1 t1' _(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))_ _ _ loc[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+intros K. rewrite N.add_0_r. apply Hstep.
+specialize(IH _ eq_refl Ec0). exact(IH true res s' loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0
ltac:(subst t1';cbn;rewrite Hl;reflexivity)).
Qed.

Theorem credited_RawCall R i F s:
(forall x y,lookup i(code s)=Some(Seq x y) ->clock s<>0 ->credited R F(y,dec_clock s)) ->
credited R(Yhtv R F) (RawCall i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(lookup i(code s))as[prog0|]eqn:El; [|injection He as<- <-;congruence].
destruct prog0 as[| | | | | |p1 body| | | | | | | | | | | | | | | | | | | | | | | | | | | ];
cbn[dest_Seq]in He;try(injection He as<- <-;congruence).
pose proof(sr_clock _ _ Hs)as Hc.
fl_norm Hci. ci_split.
destruct(clock s=? 0)eqn:Ec0.
- injection He as<- <-. congruence.
- apply N.eqb_neq in Ec0.
destruct(evaluate(body,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
destruct(sr_code _ _ _ _ Hs El)as(Hca0&pc0&Hcp0&Hl0).
cbn[call_args]in Hca0. apply Bool.andb_true_iff in Hca0 as[_ Hcab].
cbn[flatten]in Hcp0.
destruct(flatten false p1 i(stack_alloc.next_lab(Seq p1 body)2) [] [])as[xs[nr1 m1]]eqn:F1.
destruct(flatten false body i m1[] [])as[ys[nr2 m2]]eqn:F2.
cbn[FST fst]in Hcp0. rewrite ?append_Append, ?append_List in Hcp0.
rewrite<- ?app_assoc in Hcp0. cbn[app]in Hcp0.
apply code_installed_append_imp in Hcp0 as[_ Hcp0]. cbn[code_installed is_Label]in Hcp0.
destruct Hcp0 as[Hl1 Hcy].

set(P1:=pc0+LENGTH(FILTER(negb ∘ is_Label) (append xs))).
set(t1' :=upd_pc P1(labSem.dec_clock t1)).
apply(YhuP R F s _ _ t1 t1' _(append ys)_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+intros K. rewrite N.add_0_r. subst t1'.
apply(jump_taken0 _ i 1(n2w 0) []0); [lia|eassumption|exact Hl1].
+specialize(IH _ _ eq_refl Ec0). destruct(IH false res s' i m1[] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hcab
ltac:(cbn[fst];rewrite F2;exact Hcy)
ltac:(subst t1';cbn;rewrite Hl0;reflexivity))as(b&ck&t2&Ch&bound&remain&Hp).
cbn[fst]in Hp. rewrite F2 in Hp. exists b,ck,t2;auto.
Qed.

Theorem credited_JumpLower R r1 r2 i F s:
(forall p,lookup i(code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->
credited R(Yhtw R F) (JumpLower r1 r2 i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. unfold get_var in He.
destruct(FLOOKUP(regs s)r1)as[[x|]|]eqn:E1;try(injection He as<- <-;congruence).
destruct(FLOOKUP(regs s)r2)as[[y|]|]eqn:E2;try(injection He as<- <-;congruence).
pose proof(sr_regs _ _ _ _ Hs E1)as R1. pose proof(sr_regs _ _ _ _ Hs E2)as R2.
fl_norm Hci. ci_split.
destruct(asm.word_cmp Lower x y)eqn:Elw.
- cbn[find_code]in He. destruct(lookup i(code s))as[prog0|]eqn:El; [|injection He as<- <-;congruence].
pose proof(sr_clock _ _ Hs)as Hc.
destruct(clock s=? 0)eqn:Ec0.
+injection He as<- <-. congruence.
+apply N.eqb_neq in Ec0.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
destruct(sr_code _ _ _ _ Hs El)as(Hca0&pc0&Hcp0&Hl0).

set(t1' :=upd_pc pc0(labSem.dec_clock t1)).
rewrite(YhuM R F res Eb).
apply(YhuP R F s _ _ t1 t1' _(append(FST(flatten true prog0 i(stack_alloc.next_lab prog0 2) [] [])))_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
*intros K. rewrite N.add_0_r. subst t1'.
apply(jc_taken0 _ Lower r1(Reg r2)i 0(n2w 0) []0); [lia|eassumption| |exact Hl0].
cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
*specialize(IH _ eq_refl Ec0). exact(IH true res s' i(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0
ltac:(subst t1';cbn;rewrite Hl0;reflexivity)).
- injection He as<- <-.
exists 1%Z, (1+0), (upd_pc(pc t1+1)t1). split; [reflexivity|]. split; [unfold spent;lia|]. split; [intros bad;contradiction bad;reflexivity|]. eapply post_jump_sub.
+eapply jc_not_taken; [eassumption|]. cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
+apply post_refl,state_rel_with_pc,Hs.
+cbn. lia.
Qed.
End TailCalls.
End QcIP.

Module QcIQ.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qa3i Qa3j QcIG QcIH.

 
Lemma level_lmax x:forall y k,level(lmax x y)k=zmax(level x k) (level y k).
Proof.
unfold level. induction x as[|u x IH];intros[|v y]k;cbn[lmax].
- destruct(N.to_nat k);reflexivity.
- replace(List.nth(N.to_nat k) (@nil(option Z))None)with(@None Z)by(destruct(N.to_nat k);reflexivity).
destruct(List.nth _(v::y)None);reflexivity.
- replace(List.nth(N.to_nat k) (@nil(option Z))None)with(@None Z)by(destruct(N.to_nat k);reflexivity).
destruct(List.nth _(u::x)None);reflexivity.
- destruct(N.to_nat k)as[|m]eqn:E; [reflexivity|]. cbn[List.nth].
specialize(IH y(N.of_nat m)). rewrite Nat2N.id in IH. exact IH.
Qed.
Lemma YhuQ d l k:level(List.map(zshift d)l)k=zshift d(level l k).
Proof. unfold level. exact(List.map_nth(zshift d)l None(N.to_nat k)). Qed.
Lemma charge_pmax {a} P Q(r:option(result a)) :charge(pmax P Q)r=zmax(charge P r) (charge Q r).
Proof. destruct r as[[]|];cbn[charge pmax p_next p_return p_raise p_halt p_break p_continue];try reflexivity;apply level_lmax. Qed.
Lemma charge_pshift {a} d P(r:option(result a)) :charge(pshift d P)r=zshift d(charge P r).
Proof. destruct r as[[]|];cbn[charge pshift p_next p_return p_raise p_halt p_break p_continue];try reflexivity;apply YhuQ. Qed.
Lemma zmax_left x y b:x=Some b ->exists e,zmax x y=Some e/\ (b<=e)%Z.
Proof. intros ->. destruct y as[d|]; [exists(Z.max b d)|exists b];split;try reflexivity;lia. Qed.
Lemma zmax_right x y b:y=Some b ->exists e,zmax x y=Some e/\ (b<=e)%Z.
Proof. intros ->. destruct x as[d|]; [exists(Z.max d b)|exists b];split;try reflexivity;lia. Qed.

Lemma YhuR {a} R F Q(r:option(result a))b d:p_return F=Some b ->charge Q r=Some d ->
exists e,charge(Yhtx R F Q None)r=Some e/\ (1-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold Yhtx. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite charge_pmax,charge_pshift,EQ. apply zmax_right. reflexivity.
Qed.
 
Definition YhuS {a} (r:option(result a)) :Z:=match r with None=>1|Some _=>0 end.
Lemma YhuT {a} R F Q K(r:option(result a))b d:p_return F=Some b ->charge Q r=Some d ->
exists e,charge(Yhtx R F Q(Some K))r=Some e/\ (1-R+b+d+YhuS r<=e)%Z.
Proof.
intros EF EQ. unfold Yhtx. cbv zeta. rewrite EF. cbn[zshift option_map after].
assert(EN:charge(Yhts 1 Q)r=Some(YhuS r+d)%Z).
{ destruct r as[x|]; [destruct x;cbn[charge Yhts YhuS p_return p_raise p_halt p_break p_continue]in*;rewrite ?Z.add_0_l;exact EQ|].
cbn[charge Yhts YhuS p_next]in*. rewrite EQ. reflexivity. }
rewrite !charge_pmax, !charge_pshift,EN.
match goal with|- context[zmax ?u(zmax(zshift ?x(Some ?y)) ?v)] =>
destruct(zmax_left(zshift x(Some y))v _ eq_refl)as(e& -> &big);
destruct(zmax_right u(Some e)_ eq_refl)as(e' &E' &big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma YhuU {a} R F Q K(r:option(result a))b d:p_raise F=Some b ->charge K r=Some d ->
exists e,charge(Yhtx R F Q(Some K))r=Some e/\ (1-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold Yhtx. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite !charge_pmax, !charge_pshift,EQ.
match goal with|- context[zmax ?u(zmax ?v(zshift ?x(Some d)))] =>
destruct(zmax_right v(zshift x(Some d))_ eq_refl)as(e& -> &big);
destruct(zmax_right u(Some e)_ eq_refl)as(e' &E' &big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma YhuV {a} R F Q(w:word_loc a)b:p_raise F=Some b ->
exists e,charge(Yhtx R F Q None) (Some(Exception w))=Some e/\ (1-R+b<=e)%Z.
Proof. intros EF. unfold Yhtx. cbv zeta. rewrite charge_pmax. apply zmax_left. cbn[charge p_raise]. rewrite EF. reflexivity. Qed.
Lemma YhuW {a} R F Q H(r:option(result a))b:halt_view r<>None ->charge F r=Some b ->r<>Some TimeOut ->
exists e,charge(Yhtx R F Q H)r=Some e/\ (1-R+b<=e)%Z.
Proof.
intros view EF T. unfold Yhtx. cbv zeta. rewrite charge_pmax. apply zmax_left.
destruct r as[[]|];try congruence;try(contradiction view;reflexivity);
cbn[charge p_halt]in EF|-*;rewrite EF;reflexivity.
Qed.
Section AmortizedFlatten.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split:=
repeat match goal with
|H:code_installed _(append _)_|- _=>progress ci_norm_in H
|H:code_installed _(_++_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>
let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _/\ _=>destruct H as[H1 H2]end
|H:code_installed _[]_|- _=>clear H
|H: ?A/\ ?B|- _=>
lazymatch A with
|context[code_installed] =>destruct H
|context[asm_fetch_aux] =>destruct H
|context[loc_to_pc] =>destruct H
end
end.

Ltac lab_cbn:=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.

Ltac sr_destruct H:=
let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&
Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&
Hco&Hcos&Hus&Hust&Hua&Hgd).

Ltac sr_split:=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with|- _/\ _=>split end).

Ltac post_split:=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro:=
let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.

Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac:=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at:=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C=>
match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.

Lemma YhuX(s s1 u z:stackSem.state a c ffi_t) :clock s<>0 ->clock s1=clock s-1 ->
spent s z=(1+spent s1 u+spent u z)%Z.
Proof. unfold spent. lia. Qed.

 
Theorem YhuY ret_handler lr l1 l2 dest handler R F Q HK s:
(handler=None<->HK=None) ->
(forall p,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->
credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p u,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Result(Loc l1 l2)),u) ->credited R Q(ret_handler,u)) ->
(forall h k1 k2 K,handler=Some(h,(k1,k2)) ->HK=Some K ->
forall p u,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Exception(Loc k1 k2)),u) ->credited R K(h,u)) ->
credited R(Yhtx R F Q HK) (Call(Some(ret_handler,(lr,(l1,l2))))dest handler,s).
Proof.
intros same callee normal exceptional. intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
pose proof(sr_clock _ _ Hs)as Hc.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca Hcah].
apply Bool.andb_true_iff in Hca as[Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
cbn[fst flatten]in Hci|- *.
destruct(flatten false ret_handler n l cs bs)as[xs[nr1 m1]]eqn:F1.
assert(Hci_pre:True ->code_installed(pc t1)
([LabAsm(labLang.LocValue(link_reg t1) (Lab l1 l2)) (n2w 0) []0;compile_jump dest;Label l1 l2 0]
++append xs) (labSem.code t1)).
{ intros _. destruct handler as[[p2[k1 k2]]|].
- destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]. cbn[FST fst]in Hci.
rewrite !append_Append, !append_List in Hci. apply code_installed_append_imp in Hci as[Hci _].
exact Hci.
- cbn[FST fst]in Hci. rewrite !append_Append, !append_List in Hci. exact Hci. }
pose proof(Hci_pre Logic.I)as Hcp. cbn[app]in Hcp. rename Hci into HciAll. revert HciAll. ci_split. intros HciAll.
destruct(clock s=? 0)eqn:Ec0.
{ injection He as<- <-. congruence. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
set(s' :=set_var(link_reg t1) (Loc l1 l2)s).
set(ta:=inc_pc(upd_reg(link_reg t1) (Loc l1 l2)t1)).
assert(Hsa:state_rel s' ta)by(apply(state_rel_with_pc(pc t1+1)),set_var_upd_reg,Hs).
assert(Ef' :find_code dest(regs s') (code s') =SOME prog0).
{ destruct dest as[d|rr]; [exact Ef|]. cbn[find_code]in Ef|- *. rewrite DOMSUB_FLOOKUP_THM in Ef.
destruct(decide(link_reg t1=rr))as[E|Hne]; [discriminate Ef|].
subst s'. unfold set_var. cbn[regs set_regs code]. rewrite FLOOKUP_UPDATE.
destruct(decide(link_reg t1=rr)); [contradiction|exact Ef]. }
match goal with Hl:loc_to_pc l1 l2(labSem.code t1) =SOME ?P|- _=>rename Hl into Hll end.
destruct(call_jump s' ta dest(regs s')prog0 Hsa ltac:(subst ta;cbn;lia) (fun _ _=>eq_refl)Ef'
ltac:(subst ta;cbn[pc inc_pc set_pc upd_reg labSem.set_regs labSem.code];eassumption))
as(loc&pc0&El&Hl0&Hstep).
assert(Hl0t:loc_to_pc loc 0(labSem.code t1) =SOME pc0)by exact Hl0.
set(t1' :=upd_pc pc0(labSem.dec_clock ta)).
assert(Hpre_sim:forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+1+K)t1) =
labSem.evaluate(labSem.set_clock(labSem.clock t1' +K)t1')).
{ intros K. rewrite(lev_locvalue _(link_reg t1)l1 l2(n2w 0) []0); [|cbn;lia|eassumption].
cbn[labSem.code labSem.set_clock]. rewrite Hll,lupd_reg_clock,linc_pc_clock.
replace(labSem.clock t1+1+K - 1)with(labSem.clock ta+K)by(subst ta;cbn;lia).
exact(Hstep K). }
assert(Hs1' :state_rel(dec_clock s')t1')by(apply state_rel_with_pc,state_rel_dec_clock,Hsa).
destruct(sr_code _ _ _ _ Hsa El)as(Hca0&pc0' &Hcp0&Hl0'). rewrite Hl0 in Hl0'. injection Hl0' as<-.
destruct(evaluate(prog0,dec_clock s'))as[res sP]eqn:Ep.
assert(total:forall z,spent s z=(1+spent(dec_clock s')sP+spent sP z)%Z)by(intros z;apply YhuX; [exact Ec0|reflexivity]).
assert(HPa:res<>SOME Error ->res<>SOME TimeOut ->exists b ck t2,charge F res=Some b/\ (Z.of_N ck<=b+R*spent(dec_clock s')sP)%Z/\ (halt_view res<>None ->clock sP<=labSem.clock t2) /\ fc_post res sP t1' t2 ck
(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))loc[] []).
{ intros Hre Hrt. specialize(callee _ eq_refl Ec0). fold s' in callee.
exact(callee true res sP loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hre Hrt Hs1'
ltac:(subst t1' ta;exact Hca0)ltac:(subst t1' ta;exact Hcp0)
ltac:(subst t1' ta;cbn;rewrite Hl0t;reflexivity)). }
assert(T:len_reg t1' =len_reg t1/\ ptr_reg t1' =ptr_reg t1/\ len2_reg t1' =len2_reg t1/\
ptr2_reg t1' =ptr2_reg t1/\ link_reg t1' =link_reg t1/\ labSem.code t1' =labSem.code t1)
by(subst t1' ta;repeat split).
destruct T as(T1&T2&T3&T4&T5&T6).
 
assert(Hhd:forall p2 k1 k2 ys nr2 m2,handler=SOME(p2, (k1,k2)) ->
flatten false p2 n m1 cs bs= (ys, (nr2,m2)) ->
asm_fetch_aux(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs))) (labSem.code t1) =
SOME(LabAsm(Jump(Lab n m2)) (n2w 0) []0) /\
loc_to_pc k1 k2(labSem.code t1) =
SOME(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1) /\
code_installed(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1)
(append ys) (labSem.code t1) /\
loc_to_pc n m2(labSem.code t1) =
SOME(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1+
LENGTH(FILTER(negb ∘ is_Label) (append ys)))).
{ intros p2 k1 k2 ys nr2 m2 ->F2. clear -HciAll F2. rewrite F2 in HciAll. cbn[FST fst]in HciAll.
rewrite ?append_Append, ?append_List in HciAll. rewrite<- ?app_assoc in HciAll. cbn[app]in HciAll.
ci_split. repeat split;assumption. }
change(evaluate(prog0,dec_clock(set_var(link_reg t1) (Loc l1 l2)s)))with(evaluate(prog0,dec_clock s'))in He.
rewrite Ep in He. cbn beta iota zeta in He.
destruct res as[x|]; [|injection He as<- <-;congruence].
destruct x as[w|w|k|k|w| |f|].
-  
destruct(negb(bool_decide(w=Loc l1 l2)))eqn:Ew; [injection He as<- <-;congruence|].
apply Bool.negb_false_iff,bool_decide_spec in Ew. subst w.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP). cbn[charge]in chargeP.
cbn[fc_post halt_view OPTION_MAP result_view]in HpP.
destruct HpP as(HevP&P1&P2&P3&P4&P5&HpreP&_&HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hll HpreP))as HllP.
destruct(HwP _ HllP)as[HpcP HsP].
assert(HsimP:forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+ (1+ckP) +K)t1) =
labSem.evaluate(labSem.set_clock(labSem.clock tP+K)tP)).
{ intros K. replace(labSem.clock t1+ (1+ckP) +K)with(labSem.clock t1+1+ (ckP+K))by lia.
rewrite Hpre_sim,N.add_assoc. apply HevP. }
specialize(normal _ _ eq_refl Ec0 Ep).
destruct(normal false r s2 n l cs bs tP He Hr Ht HsP
ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcar)
ltac:(cbn[fst];rewrite F1;cbn[FST fst];rewrite<- HpcP;
exact(code_installed_isPREFIX _ _ _ _(conj H1 HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bR&ckR&tR&chargeR&boundR&remainR&HpR).
cbn[fst]in HpR. rewrite F1 in HpR. cbn[FST fst]in HpR.
cbn[snd]in boundR. rewrite total.
destruct handler as[[p2[k1 k2]]|].
+destruct HK as[K|]; [|discriminate(proj2 same eq_refl)].
destruct(YhuT R F Q K r bP bR chargeP chargeR)as(e&chargeE&big).
destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
destruct(Hhd p2 k1 k2 ys nr2 m2 eq_refl F2)as(Hj&Hlk&Hcy&Hlm).
cbn[FST fst]. rewrite ?append_Append, ?append_List. rewrite<- ?app_assoc. cbn[app].
set(TAIL:=LabAsm(Jump(Lab n m2)) (n2w 0) []0::Label k1 k2 0::append ys++ [Label n m2 0]).
destruct r as[r'|].
*exists e, ((1+ckP) +ckR),tR. split; [exact chargeE|]. split; [cbn[YhuS]in*;lia|]. split; [exact remainR|].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append xs++TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- apply(post_lines _ _ _ _ _(append xs)); [discriminate|exact HpR].
-- rewrite<- HpcP. subst TAIL. len_tac.
*pose proof HpR as HpR'. cbn[fc_post halt_view OPTION_MAP]in HpR'.
destruct HpR' as(_&_&_&_&_&_&HpreR&HpcR&HsR).
pose proof(isPREFIX_trans' _ _ _ HpreP HpreR)as Hpre1R.
pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre1R))as Hj'.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hlm Hpre1R))as Hlm'.
exists e, ((1+ckP) + (ckR+ (1+0))),
(upd_pc(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1+
LENGTH(FILTER(negb ∘ is_Label) (append ys)))tR). split; [exact chargeE|]. split; [cbn[YhuS]in*;lia|]. split; [intros bad;contradiction bad;reflexivity|].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append xs++TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- eapply(post_trans _ _ _ _ _ _ _ _(append xs)TAIL(append xs++TAIL)); [exact HpR| |].
++eapply(post_jump_sub _ _ _ _ _ _[]TAIL).
**eapply jump_taken; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
**apply post_refl,state_rel_with_pc,HsR.
**rewrite HpcR, <- HpcP. subst TAIL. len_tac.
++rewrite LENGTH_FILTER_app. reflexivity.
-- rewrite<- HpcP. len_tac.
+destruct HK as[K|]; [discriminate(proj1 same eq_refl)|].
destruct(YhuR R F Q r bP bR chargeP chargeR)as(e&chargeE&big).
exists e, ((1+ckP) +ckR),tR. split; [exact chargeE|]. split; [cbn[YhuS]in*;lia|]. split; [exact remainR|]. cbn[FST fst]. rewrite ?append_Append, ?append_List. cbn[app].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append xs)_ _ _ HsimP HpR);try congruence;try exact HpreP.
*rewrite<- HpcP. len_tac.
-  
destruct handler as[[p2[k1 k2]]|].
+destruct(negb(bool_decide(w=Loc k1 k2)))eqn:Ew; [injection He as<- <-;congruence|].
apply Bool.negb_false_iff,bool_decide_spec in Ew. subst w.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP). cbn[charge]in chargeP.
cbn[fc_post halt_view OPTION_MAP result_view]in HpP.
destruct HpP as(HevP&P1&P2&P3&P4&P5&HpreP&_&HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
destruct(Hhd p2 k1 k2 ys nr2 m2 eq_refl F2)as(Hj&Hlk&Hcy&Hlm).
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hlk HpreP))as HlkP.
destruct(HwP _ HlkP)as[HpcP HsP].
assert(HsimP:forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+ (1+ckP) +K)t1) =
labSem.evaluate(labSem.set_clock(labSem.clock tP+K)tP)).
{ intros K. replace(labSem.clock t1+ (1+ckP) +K)with(labSem.clock t1+1+ (ckP+K))by lia.
rewrite Hpre_sim,N.add_assoc. apply HevP. }
cbn[call_args]in Hcah.
destruct HK as[K|]; [|discriminate(proj2 same eq_refl)].
specialize(exceptional p2 k1 k2 K eq_refl eq_refl _ _ eq_refl Ec0 Ep).
destruct(exceptional false r s2 n m1 cs bs tP He Hr Ht HsP
ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcah)
ltac:(cbn[fst];rewrite F2;cbn[FST fst];rewrite<- HpcP;
exact(code_installed_isPREFIX _ _ _ _(conj Hcy HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bH&ckH&tH&chargeH&boundH&remainH&HpH).
cbn[fst]in HpH. rewrite F2 in HpH. cbn[FST fst]in HpH.
cbn[snd]in boundH. rewrite total.
destruct(YhuU R F Q K r bP bH chargeP chargeH)as(e&chargeE&big).
exists e, ((1+ckP) +ckH),tH. split; [exact chargeE|]. split; [cbn[YhuS]in*;lia|]. split; [exact remainH|]. cbn[FST fst].
rewrite ?append_Append, ?append_List. rewrite<- ?app_assoc. cbn[app].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append ys)_ _ _ HsimP HpH);try congruence;try exact HpreP.
*rewrite<- HpcP. len_tac.
+injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP).
destruct HK as[K|]; [discriminate(proj1 same eq_refl)|]. destruct(YhuV R F Q w bP chargeP)as(e&chargeE&big).
destruct(YajL ckP(Some(Exception w))sP t1 t1' 1(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest None)n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)
(ex_intro _ ckP(ex_intro _ tP(conj(N.le_refl ckP) (conj remainP HpP)))))as(ck&t2&le&remain&post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total;unfold spent in*;lia|]. split; [exact remain|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
- injection He as<- <-;congruence.
- injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP).
destruct(YhuW R F Q HK(Some(stackSem.Halt w))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e&chargeE&big).
destruct(YajL ckP(Some(stackSem.Halt w))sP t1 t1' 1(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)
(ex_intro _ ckP(ex_intro _ tP(conj(N.le_refl ckP) (conj remainP HpP)))))as(ck&t2&le&remain&post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total;unfold spent in*;lia|]. split; [exact remain|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
- injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP).
destruct(YhuW R F Q HK(Some(FinalFFI f))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e&chargeE&big).
destruct(YajL ckP(Some(FinalFFI f))sP t1 t1' 1(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)
(ex_intro _ ckP(ex_intro _ tP(conj(N.le_refl ckP) (conj remainP HpP)))))as(ck&t2&le&remain&post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total;unfold spent in*;lia|]. split; [exact remain|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
Qed.




 
Theorem YhuZ R q lr l1 l2 dest h F Q HK s:
(forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->
credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R Q(q,u)) ->
match h,HK with
|None,None=>True
|Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R K(k,u)
|_,_=>False end ->
credited R(Yhtx R F Q HK) (Call(Some(q,(lr,(l1,l2))))dest h,s).
Proof.
intros callee normal exceptional. apply YhuY.
- destruct h as[(k&k1&k2)|],HK as[K|];try contradiction exceptional;split;congruence.
- exact callee.
- intros p u E C0 V. exact(normal p _ u E C0 V).
- intros k k1 k2 K -> ->p u E C0 V. exact(exceptional p _ u E C0 V).
Qed.
End AmortizedFlatten.
End QcIQ.

Module QcIR.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n QcIL QcIM QcIN QcIO QcIP QcIQ QcIH QcIG.

Lemma zle_refl x:zle x x.
Proof. destruct x;cbn; [lia|exact Logic.I]. Qed.
Lemma zle_trans x y z:zle x y ->zle y z ->zle x z.
Proof. destruct x,y,z;cbn;try tauto;lia. Qed.
Lemma ple_refl P:ple P P.
Proof. repeat split;intros;apply zle_refl. Qed.
Lemma ple_trans P Q S1:ple P Q ->ple Q S1 ->ple P S1.
Proof.
intros(A1&A2&A3&A4&A5&A6) (B1&B2&B3&B4&B5&B6).
repeat split;intros;eapply zle_trans;eauto.
Qed.
Lemma bind_some {A B} (x:option A) (f:A->option B)y:bind x f=Some y ->exists v,x=Some v/\ f v=Some y.
Proof. destruct x as[v|];cbn;intro H; [exists v;auto|discriminate H]. Qed.

Section CoveredState.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t).
Variables(R:Z) (T:table).

 
Lemma Yhua p s r u:evaluate(p,s)=(r,u) ->credited_state R T s ->credited_state R T u.
Proof.
intros E[C O]. destruct(evaluate_code_bitmaps p s r u E)as(k&Eo&Ec&_).
split.
- intros n q L;rewrite Ec in L;apply stack_allocProof.lookup_FOLDL_union_IMP in L as[L|(tab&M&L)]; [exact(C n q L)|].
apply in_map_iff in M as(x& <- &M);apply In_GENLIST_iff in M as(i&bound& ->).
cbn in L;rewrite O in L;discriminate.
- intro i;rewrite Eo;unfold shift_seq;apply O.
Qed.
 
Lemma Yhub s i p F:credited_state R T s ->lookup i(code s)=Some p ->whole T i=Some F ->
exists C,cost R T p=Some C/\ ple C F.
Proof.
intros[K _]L W. destruct(K i p L)as[(C&P&E&W' &le&_)_].
rewrite W in W';injection W' as<-. exists C;auto.
Qed.
Lemma Yhuc s i p F:credited_state R T s ->lookup i(code s)=Some p ->any T=Some F ->
exists C,cost R T p=Some C/\ ple C F.
Proof.
intros[K _]L W. destruct(K i p L)as[(C&P&E&W' &le&up)_].
exists C;split;[exact E|exact(ple_trans _ _ _ le(up F W))].
Qed.
Lemma Yhud s i x y F:credited_state R T s ->lookup i(code s)=Some(Seq x y) ->raw T i=Some F ->
exists C,cost R T y=Some C/\ ple C F.
Proof. intros[K _]L W. exact(proj2(K i _ L)x y F eq_refl W). Qed.
Lemma Yhue s(regs:fmap N(word_loc a)) (dest:(N+N)%type)p F:credited_state R T s ->
find_code dest regs(code s)=Some p ->target T dest=Some F ->exists C,cost R T p=Some C/\ ple C F.
Proof.
intros K. destruct dest as[i|reg];cbn[find_code target]; [apply Yhub;exact K|].
destruct(FLOOKUP regs reg)as[[|loc k]|];try discriminate.
destruct(k=?0); [apply Yhuc;exact K|discriminate].
Qed.
End CoveredState.

Section Induction.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t).
Variables(R:Z) (T:table).
Hypothesis pos: (0<=R)%Z.

Definition compound(p:prog a) :bool:=match p with
|Seq _ _|If _ _ _ _ _|Loop _|Call _ _ _|RawCall _|JumpLower _ _ _=>true|_=>false end.

Hypothesis leaf:forall p s P,compound p=false ->cost R T p=Some P ->credited R P(p,s).
Hypothesis seq:forall c1 c2 P Q s,credited R P(c1,s) ->
(forall u,evaluate(c1,s)=(None,u) ->credited R Q(c2,u)) ->credited R(pthen P Q) (Seq c1 c2,s).
Hypothesis cond:forall cmp r1 ri c1 c2 P Q s,credited R P(c1,s) ->credited R Q(c2,s) ->
credited R(Yhtt c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Hypothesis loop:forall c1 B P s,Yhtu R B=Some P ->credited R B(c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) ->cont_loop res=true ->clock u<>0 ->credited R P(Loop c1,dec_clock u)) ->
credited R P(Loop c1,s).
Hypothesis tail:forall dest F s,
(forall p,find_code dest(regs s) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->
credited R(Yhtv R F) (Call None dest None,s).
Hypothesis rawc:forall dest F s,
(forall x y,lookup dest(code s)=Some(Seq x y) ->clock s<>0 ->credited R F(y,dec_clock s)) ->
credited R(Yhtv R F) (RawCall dest,s).
Hypothesis lower:forall r1 r2 dest F s,
(forall p,lookup dest(code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->
credited R(Yhtw R F) (JumpLower r1 r2 dest,s).
Hypothesis call:forall q lr l1 l2 dest h F Q H s,
(forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->
credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R Q(q,u)) ->
match h,H with
|None,None=>True
|Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R K(k,u)
|_,_=>False end ->
credited R(Yhtx R F Q H) (Call(Some(q,(lr,(l1,l2))))dest h,s).

Theorem Yhuf:forall(x:prog a*stackSem.state a c ffi_t)C,
cost R T(fst x)=Some C ->credited_state R T(snd x) ->credited R C x.
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros C E K;cbn[fst snd]in*.
assert(short:forall(q:prog a) (u:stackSem.state a c ffi_t)D,clock u<=clock s -> (psize q<psize p)%nat ->
cost R T q=Some D ->credited_state R T u ->credited R D(q,u)).
{ intros q u D le S. apply(IH(q,u)). destruct(N.eq_dec(clock u) (clock s)); [right;split;assumption|left;cbn;lia]. }
assert(early:forall(q:prog a) (u:stackSem.state a c ffi_t)D F,clock u<clock s ->
cost R T q=Some D ->ple D F ->credited_state R T u ->credited R F(q,u)).
{ intros q u D F lt D' le U. apply(Yhtk R D F); [exact le|]. apply(IH(q,u));[left;exact lt|exact D'|exact U]. }
clear IH. destruct p;try(apply leaf; [reflexivity|exact E]).
all:cbn[cost]in E.
- match type of E with context[target T ?d]=>set(dest:=d)in*end.
destruct o as[[q[lr[l1 l2]]]|].
+apply bind_some in E as(F&EF&E). apply bind_some in E as(Q&EQ&E).
assert(after_call:forall(p:prog a)res(u:stackSem.state a c ffi_t) (q':prog a)D,cost R T q'=Some D ->clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R D(q',u)).
{ intros p res u q' D ED nz Ev. eapply early; [|exact ED|apply ple_refl|eapply Yhua;[exact Ev|exact K]].
pose proof(evaluate_clock _ _ _ _ Ev)as le;cbn[set_var set_regs dec_clock set_clock clock]in le;lia. }
assert(body:forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->
credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))).
{ intros p L nz. destruct(Yhue _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early; [cbn[set_var set_regs dec_clock set_clock clock];lia|exact ED|exact le|exact K]. }
destruct o0 as[[h[k1 k2]]|].
*apply bind_some in E as(H&EH&E). injection E as<-.
apply call; [exact body|intros;eapply after_call;eassumption|intros;eapply after_call;eassumption].
*injection E as<-. apply call; [exact body|intros;eapply after_call;eassumption|exact Logic.I].
+destruct o0; [discriminate E|]. apply bind_some in E as(F&EF&E). injection E as<-. apply tail.
intros p L nz. destruct(Yhue _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(P&EP&E). apply bind_some in E as(Q&EQ&E). injection E as<-. apply seq.
+eapply short; [lia|cbn;lia|exact EP|exact K].
+intros u Ev. eapply short; [eapply evaluate_clock;exact Ev|cbn;lia|exact EQ|eapply Yhua;eassumption].
- apply bind_some in E as(P&EP&E). apply bind_some in E as(Q&EQ&E). injection E as<-. apply cond;
eapply short; [lia|cbn;lia|exact EP|exact K|lia|cbn;lia|exact EQ|exact K].
- pose proof E as whole_loop. apply bind_some in E as(B&EB&E). apply(loop _ B); [exact E|eapply short; [lia|cbn;lia|exact EB|exact K]|].
intros res u Ev cont nz. eapply early; [pose proof(evaluate_clock _ _ _ _ Ev);cbn[dec_clock set_clock clock];lia|exact whole_loop|apply ple_refl|].
change(credited_state R T u);eapply Yhua;eassumption.
- apply bind_some in E as(F&EF&E). injection E as<-. apply lower.
intros p L nz. destruct(Yhub _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(F&EF&E). injection E as<-. apply rawc.
intros x y L nz. destruct(Yhud _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
Qed.
End Induction.

 
Theorem cost_sound {a c ffi_t} R T: (0<=R)%Z ->forall(x:prog a*stackSem.state a c ffi_t)C,
cost R T(fst x)=Some C ->credited_state R T(snd x) ->credited R C x.
Proof.
intro pos. apply Yhuf.
- intros p s P N E. apply(YhuI R T); [exact pos| |exact E].
destruct p;try reflexivity;try discriminate N;discriminate E.
- intros;apply YhuJ;assumption.
- intros;apply YhuK;assumption.
- intros c1 B P s;apply YhuL.
- intros;apply credited_Call_none;assumption.
- intros;apply credited_RawCall;assumption.
- intros;apply credited_JumpLower;assumption.
- intros;apply YhuZ;assumption.
Qed.
End QcIR.
