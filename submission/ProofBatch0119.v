From Candidate Require Import ProofBatch0006 ProofBatch0054 ProofBatch0002 ProofBatch0007 ProofBatch0003 ProofBatch0055 ProofBatch0011 ProofBatch0000 ProofBatch0021 ProofBatch0040 ProofBatch0036 ProofBatch0077 ProofBatch0091 ProofBatch0080 ProofBatch0035 ProofBatch0024 ProofBatch0013 ProofBatch0022 ProofBatch0018 ProofBatch0028 ProofBatch0065 ProofBatch0025 ProofBatch0118 ProofBatch0056 ProofBatch0092 ProofBatch0012 ProofBatch0076 ProofBatch0057 ProofBatch0023 ProofBatch0034 ProofBatch0039 ProofBatch0046 ProofBatch0047 ProofBatch0075 ProofBatch0053 ProofBatch0001 ProofBatch0066 ProofBatch0078 ProofBatch0026 ProofBatch0004 ProofBatch0083 ProofBatch0085 ProofBatch0087 ProofBatch0070 ProofBatch0074 ProofBatch0063 ProofBatch0104 ProofBatch0081 ProofBatch0082 ProofBatch0088 ProofBatch0010 ProofBatch0029 ProofBatch0014 ProofBatch0059 ProofBatch0045 ProofBatch0044 ProofBatch0049 ProofBatch0038 ProofBatch0032 ProofBatch0005 ProofBatch0111 ProofBatch0068 ProofBatch0060 ProofBatch0020 ProofBatch0052 ProofBatch0061 ProofBatch0106 ProofBatch0069 ProofBatch0067 ProofBatch0051 ProofBatch0050 ProofBatch0073 ProofBatch0041 ProofBatch0037 ProofBatch0042 ProofBatch0043 ProofBatch0117 ProofBatch0072 ProofBatch0095 ProofBatch0064 ProofBatch0058 ProofBatch0090 ProofBatch0084 ProofBatch0089 ProofBatch0062 ProofBatch0008 ProofBatch0009 ProofBatch0017 ProofBatch0019 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0071 ProofBatch0079 ProofBatch0086 ProofBatch0116 ProofBatch0101 ProofBatch0102 ProofBatch0093 ProofBatch0113 ProofBatch0098 ProofBatch0099 ProofBatch0096 ProofBatch0094 ProofBatch0097 ProofBatch0105 ProofBatch0016 ProofBatch0015.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem crepProps loopSem loopProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation SourceDeclarations BaselineCompiler.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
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
Module QcGo.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF QZ Qap Qad Qbo Qae QJ QQ QG QN QT Qbt QCM QrE QHU.
Import QbQQ QbQT QOx QOv Qbu Qah Qbe QaU QbQU Qab Qaa QbU Qbn QQo ProtectedGlobal Qg2 Qa2 QcR.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_create_finish).
Import Qb8Z QU QdN Qao.
Import extra.
Local Opaque evaluate Yh.
Import QcGn Qjz Qnm QbQW.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->(forall a,Yg8b child a ->memory y a=memory x a) ->P x ->P y.
Let live(x:state 64 F):=P x/\YF x child.
Definition Yhr9:=match Y0U with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Local Example emptiness_binding:Y0U=DecCall(strlit "e")One(strlit "acct_is_empty")[Var Local(strlit "pre")]Yhr9.
Proof. reflexivity. Qed.
Local Example fee_tail_checked:YeN(arithmetic_read_only(arithmetic_reader 5))Yo4 Yhr9=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhrA raised(s t:state 64 F)ret:mapped s ->live s ->evaluate(Y0U,s)=(Ydy raised ret,t) ->P t.
Proof.
rewrite emptiness_binding;intros M(Ps&Ev)E.
destruct(Yd82 raised _ _ _ _ _ _ _ _ _ _(proj1 M)
(YhT(strlit "acct_is_empty")eq_refl) (reached_root _ _)E)as(vs&b&ls&rt&v&fin&last&Args&Lookup&In&Read&Post&Tail&Exit).
rewrite(proj1 M)in Lookup.
pose proof(YbV 5(strlit "acct_is_empty")eq_refl _ _ _ _ Lookup(set_locals ls(dec_clock s))_ _(proj1 M)Read)as Same.
destruct(evaluate_invariants _ _ _ _ Read)as(D&_&Bt&_).
assert(Flow:YaX(Ydy raised ret))by(destruct raised;[reflexivity|exact I]).
lazymatch type of Tail with evaluate(_,?post)=_=>set(u:=post)in*end.
assert(U:mapped u)by exact(YQ _ _ _ _ Read M).
assert(L:live u).
{ split;[apply(Move s u M Same D Bt Ps)|unfold YF;rewrite(f_equal snd Same:globals u=globals s);exact Ev]. }
destruct(Yg8c P child Fr Move Heap Transfer _ fee_tail_checked u _ last U L Tail Flow)as(Pl&_).
assert(Ml:mapped last)by exact(YQ _ _ _ _ Tail U).
apply(Move last t Ml);[exact(f_equal(@Yy F)Exit)|exact(f_equal(@memaddrs 64 F)Exit)|exact(f_equal(@be 64 F)Exit)|exact Pl].
Qed.
Import QaH Qac Qga QY Qdj.
Local Example pre_read_active:call_global_check(strlit "ev")(enabled(YFr(strlit "ev")))(Yi guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhrB raised(s t:state 64 F)msg key ret:mapped s ->YF s child ->Yan s child 112 msg ->Yj s msg 24=Word(n2w 0) ->Yj s msg 32=Word key ->evaluate(YaI,s)=(Ydy raised ret,t) ->P s ->
(forall en fin v,reached YaI s(Yi guestFn_get_pre_state_account)en ->Ya en(strlit "addr")key ->evaluate(Yi guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
assert(Frame:forall u v:state 64 F,mapped u ->Yl v=Yl u ->P u ->P v).
{ intros u v Mu E;exact(Move u v Mu(f_equal(@Yy F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)). }
destruct(Yhr7 raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yj arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yj x msg 32)Fa)Key)).
destruct(Yhr8 raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YQ _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YQ _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbI _ _(@YmU F _)_ pre_read_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(YhrA raised post last ret Mp(conj Ppost Active)Tail)).
Qed.
End Caught.
End QcGo.
Module QcGp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF Qbn QOx QbQO QbQV QbQW QcGB QbQT QY QU Qtn QcG8 QcN QiL QaR QbG Qav Qai QAl QQ QG QcH Qae QJ Qbu Qah Qac Qab Qaa QaV Qaf Qao QcR QcG9 Qbo QaU QT QN Qap Qad.
Open Scope N_scope.
Import QaV QAl QbG Qav Qb3n Q1W Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import QDp QcGD QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE QdN Q9l QOv Qah QaH Qbu.
Import QcGE Q1W.
Local Abbreviation pre_getter:=(Yi guestFn_get_pre_state_account).
Import QcGR Qc7 QZ QcGF QcGo QaH Qjz Qga QvW Qdj QcGe QZi Qbs QjW QjA QbQW Qk1 Qa5.
Local Opaque evaluate Yh guestAst Yi.
Theorem YhrC input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key raised fr te cursor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower YaY en msg packet ->reached QG.entry_call start YaY en ->evaluate(YaY,en)=(Ydy raised val,mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->YH fr ->scratchStart<=w2n cursor<w2n fr ->YgX en fr cursor ->Yd8(w2n cursor)(globals en) ->YF en fr ->Yan en fr 112 msg ->Yj en msg 8=Word te ->Yj en te 152=Word(n2w 0) ->Yj en msg 24=Word(n2w 0) ->Yj en msg 32=Word key ->Yb6 20 owns key ->reg en ->commit_rows en tx fence ->reg mid/\(forall a,watch a ->memory mid a=memory en a) /\Yj mid fr 112=Word msg/\commit_rows mid tx fence/\YgX mid fr cursor/\forall a,Yevf fr a ->memory mid a=memory en a.
Proof.
intros D start reg U Pa Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Record Span Logs Order Ev Link Env NoAuth Zero Key Query Init Rows.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(Sub _ _(or_intror(conj eq_refl eq_refl)))as Owned.
set(high:=fun a:word 64=>a=(fr+n2w 112)%w \/(w2n cursor<w2n a/\Ye0F fr a) \/Yevf fr a).
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_&Top&_);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
assert(HighRange:forall a,high a ->w2n cursor<=w2n a).
{ intros a[->|[[A _]|(i&In& ->)]];[rewrite Yq by lia;lia|lia|].
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia);rewrite Yq by lia;lia. }
assert(Apart:forall a,high a ->Yg8b fr a).
{ intros a[->|[[_ Loc]|(j&J& ->)]];[exact(YYc fr Record)| |].
2:{ intros i I E;destruct J as[<-|[<-|[<-|[]]]],I as[<-|[<-|[<-|[<-|[]]]]];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
intros i I E;subst a;destruct Loc as[L|E].
- destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in L by lia;lia.
- apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia. }
set(P:=fun s=>reg s/\(forall a,watch a ->memory s a=memory en a) /\(forall a,high a ->memory s a=memory en a) /\commit_rows s tx fence).
assert(Before:forall a,watch a ->w2n a+8<=w2n packet)by(exact(fun a W=>proj2(Range a W))).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R&W&L&Rows0);split;[exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(L a A))|change(commit_rows(Yl t)tx fence);now rewrite E]]. }
assert(Heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->(forall a,Yg8b fr a ->memory t a=memory s a) ->P s ->P t).
{ intros s t h Ms Fr A I Cell(R&W&L&Rows0);split;[exact(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
split;[|split;[intros a Ha;exact(eq_trans(Cell a(Apart a Ha))(L a Ha))|]].
2:{ refine(YOz s t bs tx msg fence first owns h h(proj1 R)_ Fr Rows0).
apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet(w2n stop-w2n packet)Owned);lia]. }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|intros a _;now rewrite Mem|exact Ps]. }
destruct(YPE raised en mid fr msg te val(proj1 M)Ev(proj1 Link)(proj2 Link)Env NoAuth Run)as(site&last&v&To&Frame&Body&Exit).
pose proof(path_mapped _ _ _ _ M To)as Ms;pose proof(YQ _ _ _ _ Body Ms)as Ml.
enough(Pmid:P mid).
{ destruct Pmid as(R&W&H&C);split;[exact R|split;[exact W|split;[|split;[exact C|split]]]].
- exact(eq_trans(H _(or_introl eq_refl))(proj2 Link)).
- apply(Ye0G en mid fr cursor Record Logs);intros a A Loc;exact(H a(or_intror(or_introl(conj A Loc)))).
- intros a A;exact(H a(or_intror(or_intror A))). }
apply(Same last mid Exit).
refine(YhrB P fr Record Move Heap Transfer raised site last msg key v Ms(eq_trans(f_equal(fun z=>FLOOKUP(globals z)(strlit "ev"))Frame)Ev)_(eq_trans(f_equal(fun z=>Yj z msg 24)Frame)Zero)(eq_trans(f_equal(fun z=>Yj z msg 32)Frame)Key)Body(Same en site Frame(conj Init(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)Rows))))_).
- destruct Link as(Dom&L);split;[rewrite(proj2 Ms);now rewrite<-(proj2 M)|exact(eq_trans(f_equal(fun z=>Yj z fr 112)Frame)L)].
- intros x fin v0 Earlier Addr Read(Rx&W&Cellx&RowsX).
pose proof(Yn _ _ _ _ _ _ To Earlier)as Nested.
assert(O:wrapper_packet_origin start lower pre_getter x msg packet).
{ destruct Origin as(o&ls&ret&V&E&Ex&C&N&Hp&Earlier0);exists o,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(YaO _ _ _ _ Nested)as T;rewrite Run,Read in T;cbn[snd]in T.
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0 key D U Pa Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root Nested)Read ltac:(lia)Room Range Sub Covered Addr Query)as Updates.
destruct(regular_account_read pre_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0(or_intror(or_intror eq_refl))ProofBatch0118.QcGF.pre_getter_checked D U Pa Nib Sponge Bl O(Yn _ _ _ _ _ _ Root Nested)Read ltac:(lia)Room Before Sub(ex_intro _ key(conj Addr Query))Updates Rx RowsX)as(RowsF&Rf&Keep).
split;[exact Rf|split;[exact(fun a A=>eq_trans(Keep a A)(W a A))|split;[|exact RowsF]]].
intros a A;transitivity(memory x a);[|exact(Cellx a A)].
pose proof(HighRange a A)as High.
exact(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en x fin v0 key a(w2n cursor)D U Pa Nib Sponge Bl Arr Floor O Root Nested Order High ltac:(lia)Read ltac:(lia)Room Sub Addr Query Rx).
Qed.
End QcGp.
Module QcGq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah.
Import SourceSemantics Parameters.
Import Qe2 QLN Qe9 QjA Qap QbG QG QQ Qab Qa4 Qaj QbC QZ QCb.
Import extra.
Theorem YhrD input ctxt s0 k after child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yay after ->opened_child_layout after child ->FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->YgX after child(rec+n2w 103)%w.
Proof.
intros D start At(Record&Active&other&Current&Gap)Cur.
rewrite Cur in Current;injection Current as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Yko _ _ _ _ _(proj2(proj2 preparation_origins)) (proj1 M)At eq_refl)as(x&Open&Call).
pose proof(YP _ _(proj1 M)_ _ Open)as Cx.
change(child_run root_open x YP9 after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Ybpv L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>set(entry:=en)in*;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs&Args&Lookup&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Ybpv Lookup)as ->.
assert(Visit:reached QG.entry_call start Yfv entry)by(eapply reached_child;[exact Open|unfold root_open;eapply bound_run;exact Enter]).
destruct(Yez input ctxt s0 k _ _ entry(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Parent).
pose proof(Yez input ctxt s0 k _ _ entry(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cont.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite Cx,Ybpv in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Yfh msg(eq_sym Shape))as[m ->].
assert(Kind:Ya entry(strlit "kind")(n2w 0))by(reflexivity).
assert(Msg:Ya entry(strlit "msg")m)by(reflexivity).
destruct(YcNJ entry _ parent(n2w 0)m _(path_mapped _ _ _ _ M Visit)Parent Cont Kind Msg Body)as(c&r&Ret&Ac&Cr&Bound&Cells&Fresh&Order).
cbn[set_var set_locals globals]in Active,Cur;rewrite Active in Ac;injection Ac as<-;rewrite Cur in Cr;injection Cr as<-.
apply Ye0D;[exact Fresh|].
intros l data H B;pose proof(Order l data H B);rewrite Yq by(pose proof(w2n_lt child);lia);lia.
Qed.
End QcGq.
Module QcGr.
Import QaE Qat Qb5x QcGQ QcGU Qa8 QhQ Q7B QqS QcGV Qk1 QaF3 Qc7 Qdz QaD Qaz QkN QbFE QcGk QcGm QM2.
Import QaV Qav Qg2 ProtectedGlobal Qag Qa2.
Import QT0 Qmi QtA QbY QadM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qe9 QdL Qe2 Qa4 QaK Qav6 Qic QiL QaR QiG Qys QaA QbF Qar QgF Qae Qvd Q75 QY Qab QZ Qbo QfJ Qad Qai Qcb Qaj QT QN QU QaQ Qas Qbq QaI Qbh Qky QcN.
Open Scope N_scope.
Import panLang.
Import QbJl QJh QcGC QiI QaN QcH Qdm QaU QaF Qb4 Qjn QdB Qdc QcR Qah Qaq Qdj QBZ Qjz Qdq QcGp QdX Qao Qgs Qcz Qan QaR Qar Qbl.
Local Opaque evaluate Yh guestAst.
Import QZi QcGe Qbs QcGq QjW QjA QMs QbnR QOq Qce QdZ Q0k QbAd Qb5t.
Section Child.
Context {F:Type}(entry start:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YhrE:=forall s ls rt fr mid,caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->reached creation_body entry Ye5 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycj,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->reg call ->(forall a,watch a ->memory call a=memory entry a) ->forall after last hp,table_heap_frame call after hp hp ->wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord fr)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")fr ->Ya after(strlit "msg")msg ->opened_child_layout after fr ->Yl6 after fr ->Yj after fr 112=panSem.Word msg ->Ydf after fr msg ->reg after ->commit_rows after tx fence ->Yj after msg 24=Word(n2w 0) ->(exists key,Yj after msg 32=Word key/\Yb6 20 owns key) ->(forall a,watch a ->memory after a=memory entry a) ->
(forall p u r z,Y3T after p u fr r ->reached Yay after p u ->evaluate(p,u)=(r,z) ->lower<=clock z ->p<>YaY ->Yj u msg 104=Word(n2w 0) ->p=driver ->~YzW u ->~YAy u ->Yf96 u fr ->Yj u fr 16=Word(n2w 0) ->Ym2 owns u ->Yhqk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch u lower).
End Child.
Import QcGN QcGZ.
Theorem YhrF input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->(forall a,watch a ->exists b len,owns b len/\YB b len a) ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->watch(msg+n2w 24)%w ->watch(msg+n2w 32)%w ->Yj entry msg 24=Word(n2w 0) ->
(exists key,Yj entry msg 32=Word key/\Yb6 20 owns key) ->watch(msg+n2w 16)%w ->(exists sender,Yj entry msg 16=Word sender/\Yb6 20 owns sender) ->watch(msg+n2w 48)%w ->YhpG entry msg fence ->(forall a,YQJ msg fence a ->watch a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->YbO bs tx log bo arr floor ->Ybt entry log ->
(forall s,caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->lower<=clock s ->commit_rows s tx fence) ->YhqA entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->YhrE entry start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->Yhpq entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof.
intros D start U P Origin Root Owned Room Span Before Cover Digit Nib Sponge Bl Arr Floor Low Includes W24 W32 Zero(key&K&Query)W16(sender&SCell&SQ)W48 Env0 WatchEnv Away Geo Journal Rows Replay Sites s ls rt fr mid Path At Enter call Name Ev Time R Cells.
pose proof(YbN creation_body entry Ye5 s _ _ Ycj ls rt At ltac:(split;reflexivity)Enter)as Inside.
assert(OriginCall:wrapper_packet_origin start lower Ycj call msg packet).
{ destruct Origin as(site&ls0&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls0,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Inside))))))). }
set(wide:=Yah owns packet stop).
assert(Down:forall b len,wide b len ->owns b len)by(intros b len[B|[-> ->]];assumption).
assert(Lift:forall x:state 64 HostMemory.HostMemory,Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) <->Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros x;split;intros(G&Cat);split;try exact Cat.
- exact(YdY x bs tx msg fence first owns wide Down G).
- exact(YdY x bs tx msg fence first wide owns(fun b len O=>or_introl O)G). }
assert(Below:forall h,Yo call h ->forall a,watch a ->w2n a+8<=w2n h).
{ intros h H a W;pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;pose proof(Fits _ _ Owned);pose proof(Before a W);lia. }
enough(Broad:Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\forall a,watch a ->memory mid a=memory call a)by(exact(conj(proj2(Lift mid)(proj1 Broad))(proj2 Broad))).
refine(Yfp7 input ctxt s0 k lower bo arr pl rows n bs ws D U P call mid fr msg tx log buf dir floor fence first packet stop owns watch OriginCall(Yn _ _ _ _ _ _ Root Inside)Ev Time Name Room Span Below(proj1(Lift call)R)_).
intros after last h OpenPath Frame Names Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle _ _ Init.
assert(Wa:forall a,watch a ->memory after a=memory entry a).
{ intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Cells a A)|exact(Below h(table_heap_before _ _ _ _ Frame)a A)]. }
assert(AtCall:commit_rows call tx fence).
{ change(commit_rows s tx fence);apply(Rows s Path).
pose proof(evaluate_clock _ _ _ _ Ev);change(clock mid<=clock s-1)in H;lia. }
assert(AfterRows:commit_rows after tx fence).
{ refine(YOz call after bs tx msg fence first owns h h(proj1 R)_ Frame AtCall).
apply Includes;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
pose proof(Sites s ls rt fr mid Path At Enter Name Ev Time R Cells after last h Frame Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle(proj2(Lift after)Init)AfterRows ltac:(unfold Yj;rewrite(Wa _ W24);exact Zero)ltac:(exists key;split;[unfold Yj;rewrite(Wa _ W32);exact K|exact Query])Wa)as Writers.
pose proof Cur as(rootRec&RootCur&RootLow&_).
pose proof Layout as(RootRecord&_&sameRec&RootKey&RootGap).
rewrite RootCur in RootKey;injection RootKey as<-.
set(cursor:=(rootRec+n2w 103)%w).
assert(Address:w2n cursor=w2n rootRec+103)by(unfold cursor;rewrite Yq by(pose proof(w2n_lt fr);lia);reflexivity).
set(Seed:=fun st:state 64 HostMemory.HostMemory=>commit_rows st tx fence/\FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rootRec) /\YgX st fr cursor/\Ygu st fr/\Yj st fr 16=Word(n2w 0)).
assert(InitialStack:Ygu after fr/\Yj after fr 16=Word(n2w 0)).
{ destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(YdhD input ctxt s0 k lower after D U1 P1(Yn _ _ _ _ _ _ Ra(Yqy after))ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(other&rec0&_&_&_&Named0&_&_&Stack0).
unfold YF in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as<-;split;[exact Stack0|].
exact(YhqT input ctxt s0 k after fr D(Yn _ _ _ _ _ _ Ra(Yqy after)) (proj1(proj2 Layout))). }
assert(InitialSeed:Seed after)by(exact(conj AfterRows(conj RootCur(conj(YhrD input ctxt s0 k after fr rootRec D Ra Layout RootCur)InitialStack)))).
refine(YfpF True Seed input ctxt s0 k lower bo arr pl rows n bs ws D U P after last fr msg tx log buf dir floor fence first packet stop owns watch Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle Room Span Init InitialSeed _ _ _ _ _ _ _).
- intros x y E Rx;change(Seed(Yl y));now rewrite E.
- intros x y hp Reg Frame0(Gl&Cells0) (Qx&NameX&LogsX&StackX&HeightX);split.
+refine(YOz x y bs tx msg fence first owns hp hp(proj1(proj2(Lift x)Reg))_ Frame0 Qx).
apply Includes;left;left;left;unfold Ybq;right;right;right;right;right;auto.
+split;[now rewrite Gl|split;[|split;[exact(YfBQ x y fr rootRec RootRecord RootGap StackX Gl(Cells0 rootRec NameX))|]]].
2:{ rewrite<-HeightX;apply(Cells0 rootRec NameX).
pose proof(proj2(Yevg fr rootRec _ RootRecord RootGap(ex_intro _ 16(conj(or_intror(or_introl eq_refl))eq_refl))))as Above.
intro Same;rewrite Same,Yq in Above by(pose proof(w2n_lt fr);lia);lia. }
apply(YtJ x y fr cursor RootRecord LogsX).
intros a Later;apply(Cells0 rootRec NameX);intro Equal;subst a;rewrite Yq in Later by(pose proof(w2n_lt fr);lia);lia.
- intros st(_&_&_&S)_;exact S.
- intros st ptr(_&NamedRec&Fresh&_)_ H;rewrite NamedRec in H;injection H as<-.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(YfDu st fr cursor ltac:(lia)Fresh).
- intros a A;destruct(Cover a A)as(b&len&O&Fit);exists b,len;exact(conj(or_introl O)Fit).
- intros p u r z Kind To Ex Tmath AtWords StartLink StartRows Placed G.
destruct(classic(p=YaY))as[->|Remaining].
+destruct(YhpD entry after msg fence(proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(_&_&Env&Empty).
destruct Kind as[(_&Eq&raised&v& ->)|([Bad|(Bad&_)] &_)];try discriminate Bad.
pose proof(f_equal fst Eq:memory u=memory after)as Mem;pose proof(f_equal snd Eq:globals u=globals after)as Gl.
assert(Ru:reached QG.entry_call start YaY u)by(exact(Yn _ _ _ _ _ _ Ra To)).
assert(Ou:wrapper_packet_origin start lower YaY u msg packet).
{ destruct Oa as(site&ls0&ret0&V&E&Ex0&C&N&Hp&Earlier);exists site,ls0,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)Ru)as Mu.
destruct Layout as(Record&Active&rec&NameRec&GapRec).
destruct(YE9 start u(evaluate_decls_functions _ guestAst s0 D)Ru)as(_&current&NameCur&fp&sp&Fp&Sp&Bound).
rewrite Gl,NameRec in NameCur;injection NameCur as<-.
rewrite RootCur in NameRec;injection NameRec as<-.
destruct(StartRows(or_introl eq_refl))as(RowsU&NameU&FreshU&StackU&HeightU).
assert(NameZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rootRec)).
{ rewrite(YbI _ _(@YmU _ _)_(proj2 depth_frame_keys)u z _(proj1 Mu)Ex);exact NameU. }
assert(Order:Yd8(w2n cursor)(globals u))by(exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]).
enough(B:Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory z a=memory u a) /\Yj z fr 112=Word msg/\commit_rows z tx fence/\YgX z fr cursor/\forall a,Yevf fr a ->memory z a=memory u a).
{ destruct B as(Rz&W&L&Qz&LogsZ&Fields).
pose proof(YfBR u z fr raised v(proj1 Mu)StackU Ex Fields)as StackZ.
refine(conj(conj(proj1(Lift z)Rz)W)(conj(fun _ _=>L)(conj(fun _=>conj Qz(conj NameZ(conj LogsZ(conj StackZ(eq_trans(Fields _(ex_intro _ 16(conj(or_intror(or_introl eq_refl))eq_refl)))HeightU)))))_)));intros _ Bad;discriminate Bad. }
refine(YhrC input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u z v key raised fr fence cursor D U P Nib Sponge Bl Arr Floor Ou Ru Ex Tmath Room(fun a W=>conj(Low a W)(Before a W))Includes Cover Record ltac:(lia)FreshU Order _ _ _ _ _ _ Query(proj2(Lift u)G)RowsU).
*unfold YF;now rewrite Gl.
*split;[exact(Ycg u fr 112 Mu Record ltac:(lia)eq_refl)|unfold Yj in*;now rewrite Mem].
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
assert(Restore:Yhqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch driver u lower).
{ intros q args x body ls0 rt0 out fin Hit.
exact(YhqB entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)Root)Includes Room Cover Replay q args x body ls0 rt0 out fin(Yn _ _ _ _ _ _ Inside(Yn _ _ _ _ _ _ OpenPath(Yn _ _ _ _ _ _ To Hit)))). }
destruct(Placed I eq_refl)as(StackHead&LogsHead&Height&ActiveHead&HeadLink).
assert(TargetOwned:Ym2 owns u).
{ intros ev0 A;unfold YF in A,ActiveHead;rewrite ActiveHead in A;injection A as<-.
exists msg,key;split;[|split;[exact HeadLink|split;[|exact Query]]].
- pose proof(proj1(proj2(Lift u)G))as(hp0&os&fs&warm&Ptr0&Al0&Max0&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
destruct(Bounds _ _ Owned)as(_&_&Top);change(w2n hp0<=scratchStart)in Max0;lia.
- unfold Yj;rewrite(AtWords _ W32),(Wa _ W32);exact K. }
assert(Effect:Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\forall a,watch a ->memory z a=memory u a).
{ destruct(classic(YzW u))as[Stopped|ActiveRoot].
- exact(YexQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch u z v Mu Owned Room Stopped Ex(proj2(Lift u)G)).
- destruct(classic(YAy u))as[Matched|Different].
+destruct(YaL YI driver u)as(cost&Work).
exact(proj2(YhqI u z v cost bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch
Mu Matched Owned Room Before Ex Work(proj2(Lift u)G))).
+exact(Yhql bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch start u z v lower(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start) (Yn _ _ _ _ _ _ Ra To)Mu Owned Room Before Ex Tmath(fun en fin rv=>YfLe input ctxt s0 k en fin pl rv D Digit)
(Includes _ _(or_introl(Yki bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)))Bl Floor Arr Low(fun en fin val target ev0 rec0 origin Hit=>YhqS input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch Yay after
D U P Nib Sponge Bl Arr Floor Oa Ra Room(fun x X=>conj(Low x X)(Before x X))Includes Cover
en fin val target ev0 rec0 origin(Yn _ _ _ _ _ _ To Hit))TargetOwned ltac:(intros ev0 A;unfold YF in A,ActiveHead;rewrite ActiveHead in A;injection A as<-;unfold Ybj;rewrite Height;reflexivity)StackHead Restore(SitesAt eq_refl ActiveRoot Different LogsHead Height TargetOwned) (proj2(Lift u)G)). }
destruct Effect as(Gr&W).
split;[exact(conj(proj1(Lift z)Gr)W)|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ SiteEq;discriminate SiteEq]]].
*destruct Kind as[(Wrong&_)|([Wrong|(-> &NQ&Active&Fr&Empty&rec&Cur0&Low0&Gap)] &v& ->)].
-- contradiction.
-- subst p;rewrite(proj2(bool_decide_spec _)eq_refl)in IsDriver;discriminate.
-- pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)
(Yn _ _ _ _ _ _ Ra To))as Mu.
assert(Ou:wrapper_packet_origin start lower(Yi guestFn_frame_start)u msg packet).
{ destruct Oa as(site&ls0&rt0&V&E&Ex0&C&N&Hp&Earlier);exists site,ls0,rt0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
assert(J:forall x,reached(Yi guestFn_frame_start)u(Yi guestFn_move_ether)x ->Ybt x log).
{ intros x Visit;refine(YlU creation_body entry _ x log(proj1(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)Root))ltac:(split;reflexivity)_ Journal).
exact(Yn _ _ _ _ _ _ Inside(Yn _ _ _ _ _ _ OpenPath(Yn _ _ _ _ _ _ To Visit))). }
assert(Target:Yj u msg 32=Word key)by(unfold Yj;rewrite(AtWords _ W32),(Wa _ W32);exact K).
assert(SenderU:QM4.YL0 u bs tx msg fence first).
{ exists sender,owns;split;[unfold Yj;rewrite(AtWords _ W16),(Wa _ W16);exact SCell|exact(conj SQ(proj1(proj2(Lift u)G)))]. }
destruct(StartRows(or_intror eq_refl))as(ReadyU&CurU&LogsU&_).
assert(StartLogs:exists ptr,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w/\w2n ptr+104<=w2n fr/\YgX u fr(ptr+n2w 103)%w).
{ exists rootRec;split;[exact CurU|split;[change(scratchStart<=w2n cursor);lia|exact(conj RootGap LogsU)]]. }
pose proof(Yhr2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u fr D U P Nib Sponge Bl Arr Floor Ou(Yn _ _ _ _ _ _ Ra To)Room(fun a W=>conj(Low a W)(Before a W))Includes Cover(ex_intro _ key(conj Target Query))Active Fr(StartLink I eq_refl)Away Geo J StartLogs ReadyU SenderU)as Actions.
set(seen:=fun a=>watch a \/Yfbj fr a).
assert(ActionsFields:Yfbm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen u lower).
{ intros en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx)as((Rt&Keep) &Logs).
split;[|exact Logs];split;[exact Rt|intros a[Aw|Field];apply Keep;[exact(or_introl Aw)|right;exact(proj2(Yfbk fr rec a Fr Gap Field))]]. }
assert(SeedStart:Y0u u fr(w2n rec+104)).
{ rewrite Cur0 in CurU;injection CurU as Erec;subst rec.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(YfDu u fr cursor ltac:(lia)LogsU). }
destruct(Yfbn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen True u z fr rec v lower
Mu Owned Room ltac:(intros a[Old|Field];[exact(or_introl(Before a Old))|exact(or_intror Field)])Active Fr Empty Cur0 Low0 Gap(or_intror(conj(or_introl(WatchEnv _(or_intror(or_intror eq_refl))))(conj Code(conj(StartLink I eq_refl)ActionsFields))))Ex Tmath(proj2(Lift u)G) (fun _=>SeedStart))as(Gr&W&Vec).
split;[exact(conj(proj1(Lift z)Gr)(fun a A=>W a(or_introl A)))|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ _;split;[intros a Field;exact(W a(or_intror Field))|intros ptr Found;rewrite Cur0 in Found;injection Found as<-;exact(Vec I)]]]].
- intros depth finish v handler done Dp E Rv Reach Same L Snap(bank&Bank&SavedCell)Kept Ex G.
assert(Md:mapped depth)by(exact(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)(Yn _ _ _ _ _ _ Ra Dp))).
destruct(YhpD entry after msg fence(proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(MsgCap&_&Env&Empty).
pose proof(f_equal fst E:memory depth=memory after)as Mem.
pose proof(f_equal snd E:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Fields:YdT fr)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth fr _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(Match:YAf handler).
{ apply Snap;rewrite<-Gl;refine(Yd9a depth finish fr msg fence _ Md _ Rec Fields _ MsgCap _ _ Rv _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
assert(Active:YF handler fr).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Rv),Gl.
exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite L).
pose proof(proj2(Lift handler)G)as LocalReg.
assert(Cell:Yj handler msg 48=Word bank).
{ unfold Yj in*;rewrite(Kept _ W48);exact SavedCell. }
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(Yhr6 start handler done lower fr msg bank(ValWord fr)bs pl rows n bo arr tx log buf ws dir floor fence first owns packet(w2n stop-w2n packet)
(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D))
(Yae _ _ _ D)U1 P1(Yn _ _ _ _ _ _ Ra Reach)ltac:(pose proof(YaO _ _ _ _ Reach)as Tdone;rewrite Run,Ex in Tdone;cbn[snd]in Tdone;pose proof(evaluate_clock _ _ _ _ Ex);lia)Rec Active Hmsg Match Bank Cell Ex Owned Room LocalReg)as(Final&Words).
split;[exact(proj1(Lift done)Final)|intros a W;exact(Words a(Before a W))].
Qed.
End QcGr.
Module QcGs.
Import Base.
Import words.
Import panSem.
Import QY QdB QaR.
Import QM4 Q2P QiI.
Lemma YhrG {F}(s:state 64 F)bs tx msg fence first(owns extra:word 64->N->Prop)key:let current:=fun b len=>owns b len \/extra b len in
Y7 s bs tx msg fence first current ->Yb6 20 current key ->YL0 s bs tx msg fence first ->exists(both:word 64->N->Prop)sender,let wide:=fun b len=>owns b len \/both b len in
Y7 s bs tx msg fence first wide/\Yb6 20 wide key/\
Yj s msg 16=Word sender/\Yb6 20 wide sender.
Proof.
intros current Tables(Fit&Cover) (sender&region&Cell& (SFit&SCover) &SGroup).
exists(fun b len=>extra b len \/region b len),sender;cbv zeta.
split.
- refine(YdY s bs tx msg fence first _ _ _(YqH s bs tx msg fence first current region Tables SGroup)).
unfold current;tauto.
- split;[split;[exact Fit|]|split;[exact Cell|split;[exact SFit|]]].
+intros a W;destruct(Cover a W)as(b&len&R&C);exists b,len;unfold current in R;tauto.
+intros a W;destruct(SCover a W)as(b&len&R&C);exists b,len;tauto.
Qed.
End QcGs.
Module QCR.
Import QQO QhQ Q7B QqS QT0 Qmi QaR QdB QcGF QcGN QcGH Qac Qdz QKZ QaD QcGB QcGE QcGA QcGO QZi Qb3o QTJ QbQT Qah.
Import panLang.
Import QcGP QcGr QOm QZ QY.
Import string.
Import mlstring.
Import QU Qtn QcGD.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Section Updates.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs ws:word 64).
Definition YhrH msg tx log buf dir floor fence first base(watch:word 64->Prop):=forall en mid val packet stop,let child:=Yi guestFn_process_create_message in
let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->(forall a,watch a ->w2n a+8<=w2n packet) ->Ya en(strlit "msg")msg ->Yj en msg 24=Word(n2w 0) ->YhpG en msg fence ->YhpN en bs tx msg fence first owns ->registered en ->forall key(extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in
Yj en msg 32=Word key ->Y7 en bs tx msg fence first protected ->Yb6 20 protected key ->let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
YhqC en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen(YhrE en start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen).
End Updates.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import QDp Qb3P Qaj QiI QM4 QUu QcGs.
Definition YCe {F}(s:state 64 F)bs tx log msg fence first owns:=YhpN s bs tx msg fence first owns/\Ybt s log/\YhpG s msg fence/\Yj s msg 24=Word(n2w 0) /\Yy7 s msg/\YL0 s bs tx msg fence first.
Lemma YhrI {F}(s t:state 64 F)bs tx log msg fence first owns:Yl t=Yl s ->YCe s bs tx log msg fence first owns ->YCe t bs tx log msg fence first owns.
Proof.
intros E(Rows&J&Env&Z&Loc&Sender);split;[exact(YhpO s t bs tx msg fence first owns E Rows)|].
split;[change(Ybt(Yl t)log);now rewrite E|].
split;[apply(YhpH s t msg fence Env);intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|].
split;[unfold Yj in*;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|split;[|exact(YhpC s t bs tx msg fence first E Sender)]].
apply(YII s t msg);[unfold Yj;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|exact Loc].
Qed.
Import QDD Qaz.
Theorem YhrJ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len/\YB b len a) ->YbO bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->w2n(YE bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->YhrH start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->Yert start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch(fun en packet stop=>Y1b en bs tx msg fence first(Yah base packet stop) /\Yvd en tx fence/\Ybt en log/\YhpG en msg fence/\Yj en msg 24=Word(n2w 0) /\Yy7 en msg/\YL0 en bs tx msg fence first)
(fun st packet stop=>YCe st bs tx log msg fence first(Yah base packet stop)).
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid child val packet stop owns registered[[-> ((KeyRegion&Target) &InitialStorage&InitialNames&Env&Zero&Loc&SenderSeed)]|(-> &Named&Seed&Names&Env&Zero&Loc&SenderSeed)]Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct KeyRegion as(key&previous&Addr&Gr0&Q0).
destruct(YhrG en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)as(extra&sender&Gr&Operand&SenderCell&SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(YhpF en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:Yvd mid tx fence/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _(ex_intro _ key(conj Addr Operand))_(conj Gr(proj2 Init))InitialStorage).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
split.
{ apply(YerJ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen(path_mapped _ _ _ _ M Root)).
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
*apply(YjW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YDL x z a v C);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Broad as(AfterStorage& (Final&Cat) &Keep);split.
{ intros _;split.
2:{ split;[|split;[apply(YhpH en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(YII en mid msg(Keep _(or_intror(or_introl eq_refl)))Loc)|];exists sender,wide;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(Yerw(Yi guestFn_account_deployable)en mid _ log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact(Target key Addr). }
split;[split;[|exact Cat]|intros a W;exact(Keep a(or_introl W))].
exact(YdY mid bs tx msg fence first wide owns(fun b len R=>or_introl R)Final).
- destruct(proj2 Seed)as(target&previous&TargetCell&Gr0&Q0).
destruct(YhrG en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)as(YKj&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
set(protected:=fun b len=>owns b len \/YKj b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target YKj TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(YhpF en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YJ)).
{ intros a[W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&H&BoArr&ArrTx&_);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YB b len a).
{ intros a[A|Fields].
- destruct(Covered a A)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YB;lia]. }
assert(BroadKey:YhpI en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(YdY en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
split;[intro Wrong;discriminate Wrong|].
enough(Broad:Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) /\forall a,seen a ->memory mid a=memory en a).
{ destruct Broad as((Gr&Cat) &W);split;[split;[|exact Cat]|intros a K;exact(W a(or_introl K))].
exact(YdY mid bs tx msg fence first protected owns(fun b len O=>or_introl O)Gr). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Nonce:Yhpn en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(Yn _ _ _ _ _ _ NAt Visit)as Path.
destruct(YlU(Yi guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YOo u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(YfsQ u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Path))(Arg key Key)Query _ Room _ AwaySeen
Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(Yn _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaO _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Path)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->Yy s=Yy en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->Yhpl t bs tx msg fence first protected/\reg t/\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(YhqH en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold&NamedKey&KeptKey&Rt&Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b&len&O&C);exact(Keep b len a O C)]. }
assert(Hashed:Yhpz en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(YhqE en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen(path_mapped _ _ _ _ M Root)_ Names Bounds Room BeforeSeen _ AwaySeen _(fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V)KeyEnd _(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))_).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(Yhpx input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Visit)Ev Cut Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _ Arg Query R).
+destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))).
+intros b len B;apply Cover,Protect;exact B.
+intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a[W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&_&_&TxEnd&_);lia].
- destruct Published as((Opened&Replay) &Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(YhrF input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect(or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl))Zero(ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))Env(fun a W=>or_intror(or_intror(or_intror(or_introl W))))AwaySeen Bounds Names(fun s Path Cut=>YhqF en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen s(fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root)Named(proj1(proj1 Seed))Path Cut(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(Yl y)tx fence);now rewrite E)ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K&Ry&_);exact(conj K Ry))Nonce(conj TargetTables(proj2 Init)))Replay Opened). }
assert(Calls:Yhpu en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhq0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M(Yae _ _ _ D)Root _(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)_ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
refine(Yhpv en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen mid val(path_mapped _ _ _ _ M Root)Run Time(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen _ _ Named(proj1(proj1 Seed))Mark(YhqG en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)Nonce)Calls(conj TargetTables(proj2 Init))).
+exact(QbG.Yez input ctxt s0 k QG.entry_call _ en _ D Root(or_introl eq_refl)).
+intros s t fr Visit Exec;pose proof(YaO _ _ _ _ Visit)as T;change(clock(snd(evaluate(Yi guestFn_process_create_message,en)))<=clock(snd(evaluate(QaK.Ycj,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(QAl.YcSV start s t _ fr lower M(Qav.Yae _ _ _ D)_ _(or_introl eq_refl) (Yn _ _ _ _ _ _ Root Visit)Exec ltac:(lia)).
*intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia)Arena).
*intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia)S A).
Qed.
End QCR.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QdN Qao Qbn Qbt QbX Qab Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 QiT Qbr Qam Qgo Qak Qgy Qag QdJ Qdq QcV Qa5 QL6 QW4 QA0 Qc2I QFC Qck QfZ Q1V QaX Qbw QaC QZA QAd.
Example settled_output_route:unique_route[binding_tail](YaeN "used_before_refund")YcP Yeu.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhrK {F}(start s:state 64 F)lower bo:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yeu s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->exists out,Ya s(strlit "out")out/\w2n bo+88<=w2n out/\w2n out+96<=dimword 64/\YjJ(Yky(w2n out+96))s.
Proof.
intros M B Prior Saved Site Time Name.
destruct(YeG _ _ _ _ _ _ settled_output_route(proj1 M)Site)as(c&At&q&u& [= <-] &Edge&_& <-).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Yma _ _ _ _ _ _ _ _ c u settled_output_route C Edge)as(pc&ls&rt&val&z&Entry&Returned& ->).
pose proof Entry as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yh(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock c))in*.
assert(W:reached QG.entry_call start Ybf en)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]).
destruct(YAW en z val C Returned)as(out& -> &Heap&Room).
destruct(YdLV start en z lower out M B Prior Saved W Time Returned)as(b&Hb&Gap&Fit).
change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo))in Name;rewrite Name in Hb;injection Hb as<-.
pose proof(YbiO _ _ _ Returned)as Earlier.
destruct(YdKE start en(lower+1)M B Prior Saved W ltac:(change(lower<=clock z)in Time;lia))as(b&h&_&Hp&_&Top).
rewrite Heap in Hp;injection Hp as<-.
exists out;split;[apply YaS|split;[exact Gap|split;[exact Fit|exact(YbiQ en z out C Heap Top Returned)]]].
Qed.
End QcGt.
Module QcGu.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QQ8 Qlk QVg QSm Qgo Qbi QaT Qbj QbJ Qbw QaM QRb QcGt QL6 QaeN Qb1q.
Theorem YhrL {F}(s u:state 64 F) (out:word 64):mapped s ->YjJ(Yky(w2n out+96))s ->reached Yb4 s YdLJ u ->exists dst,eval u(YdLI(strlit "stable_lp"))=Some(ValWord dst) /\w2n out+96<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed&Root&Bad&Shapes&Ex).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p&x&Read&Seen&Path).
pose proof(Yc4 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YdVL _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:YdVL p=YdVM)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(YdVN _ Eq)as(rest& -> &Off).
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(q&y&E&Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x YdLG=Some ?val|- _=>destruct(YdLH s x out _ val M Floor Seen V)as(data& -> &Older&Hi)end.
destruct(Ya2 _ _ _ _ Next)as[(E0&_)|(q&z&E0&R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(YaU _ _ Ex YdVK(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YP _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(YdVK,_)=(None,?z) |- _=>destruct(YcY _ _ _ _ Zero)as(v& [= <-] & ->)end.
destruct(Ya2 _ _ _ _ R0)as[(E1&_)|(q&w&E1&R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached YdLM ?st _ _=>assert(Init:YdLN st data)end.
{ exists 0;split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with YdLN ?st _=>destruct(YdLS st _ data _(path_mapped _ _ _ _ M Seen)Init R1)as(i&D&I&Fit)end.
exists(data+n2w(i*8))%w;split;[exact(YdLO u _ data i D I)|rewrite Yq by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _=>pose proof(YaU _ _ Ex tail st YdLJ u
ltac:(eapply Yfi;[|exact E1];exact(YP _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
End QcGu.
Module QcGv.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QdN Qao Qbn Qbt QbX Qab Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QiT Qbr Qam Qgo Qak Qgy Qag QdJ Qdq QcV Qa5 QL6 QW4 QA0 QcGu QSm QQ8 QRb Qb1q QcGt.
Lemma YhrM {F}(s:state 64 F) (out:word 64)frame p args:
(forall a,cells frame a ->w2n a+8<=w2n out) ->mapped s ->YjJ(Yky(w2n out+96))s ->YN p(strlit "lst_new")args ->YcF Yb4 s(fun st=>holds frame(memory st))p(strlit "lst_new")args.
Proof.
intros Low M Floor Here.
intros u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yh(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(Re:reached Yb4 s(Yi guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(Yph _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Re eq_refl)as(hp&Heap&Old&Limit).
apply(holds_local frame(memory en)(memory v));[|exact Live].
intros a Owned;exact(YdL2 en v hp r a(path_mapped _ _ _ _ M Re)Heap Limit
ltac:(pose proof(Low a Owned);lia)E).
Qed.
Theorem YhrN {F}(s:state 64 F) (out:word 64)frame:mapped s ->YjJ(Yky(w2n out+96))s ->
(forall a,cells frame a ->w2n a+8<=w2n out) ->YdLW s frame ->
(forall p,List.In p(invariant_sites YKs Yb4) ->YdKx p=true ->YdLU p=false ->Yd0 Yb4 s(fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites YKs Yb4) ->YdKy f=true ->YN p f args ->YcF Yb4 s(fun st=>holds frame(memory st))p f args).
Proof.
intros M Floor Older(Writes&Calls);split.
- intros p In Store Counter;destruct(classical_dec(p=YdL5))as[->|Other].
+intros u r v At Live Run Flow;destruct(YdLC s u out M Floor At)as(hp&Ptr&Bound&Cap).
apply(holds_local frame(memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
refine(proj2(proj2(Yelc u v _ _ _ a r(path_mapped _ _ _ _ M At)
(Ybe _ _ _(n2w 8)Ptr)_ Run))).
rewrite Yq by(change(w2n hp<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia);lia.
+destruct(classical_dec(p=YdLJ))as[->|NotCopy];[|exact(Writes p In Store Other NotCopy Counter)].
intros u r v At Live Run Flow;destruct(YhrL s u out M Floor At)as(dst&Addr&Bound).
apply(holds_local frame(memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
exact(proj2(proj2(Yelc u v _ _ dst a r(path_mapped _ _ _ _ M At)Addr ltac:(lia)Run))).
- intros p f args In Writer Here;destruct(classical_dec(f=strlit "lst_new"))as[->|Other];[exact(YhrM s out frame p args Older M Floor Here)|exact(Calls p f args In Writer Other Here)].
Qed.
End QcGv.
Module Q0n.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QagK QRb QbB QagL QSt QCm Qbi QaT Qdg Qa6B Qbw Q8h Qak QY QcX QZ.
Local Opaque Ya9.
Lemma YhrO {F} high(s:state 64 F)j dst:Ya s(strlit "index")(n2w j) ->eval s(YP5 high)=Some(ValWord dst) ->exists bo arr,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yj s bo 32=panSem.Word arr/\
dst=(arr+n2w(16*j+(if high then 8 else 0)))%w.
Proof.
intros Id V;destruct high;cbn[YP5 List.app eval extra.OPT_MMAP]in V;rewrite Id in V;destruct(eval s(Ya9(strlit "bo")32))as[[[a]|xs|nm xs]|]eqn:A;try discriminate V.
all:destruct(Yaui _ _ _ A)as(bo&Bo&Cell);exists bo,a;split;[exact Bo|split;[exact Cell|]].
- change(Some(ValWord(a+((n2w j*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord dst))in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w in V;injection V as<-;replace(16*j)with(j*16)by lia;reflexivity.
- change(Some(ValWord(a+((n2w j*n2w 16)+n2w 0))%w)=Some(ValWord dst))in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w in V;injection V as<-;replace(16*j+0)with(j*16)by lia;reflexivity.
Qed.
End Q0n.
Module QcGw.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QTd QmO QDX QcV QaG QY Qak QaO QaC Qag Qbc QJy QLG Q0n QSt QCm Qkj Qdq QdJ Qaa.
Local Opaque guestAst Yh Ybf Yeu.
Import Qak QL6 QDX.
Example receipt_keeps_block_name:keeps_key(strlit "bo")Yny Yb4=true.
Proof. vm_compute;reflexivity. Qed.
End QcGw.
Module QcGx.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QTd QmO QDX QcV QaG QY Qak QaO QaC Qag Qbc QJy QLG Q0n QSt QCm Qkj Qdq QdJ Qaa.
Local Opaque guestAst Yh Ybf Yeu.
Import QcGw Qb1L QLG QED Qqt Qah7 QL6 QAL QAt Qsv Qgo QZ Qbu Qc4.
Local Opaque guestAst Yh Ybf Yeu.
 
Example field_store_sites:YeY YdX0 Yb4=
[panLang.Store(YP5 false)(YVv false);panLang.Store(YP5 true)(YVv true);panLang.Store(YP5 false)(YVv false);panLang.Store(YP5 true)(YVv true)].
Proof. vm_compute;reflexivity. Qed.
Lemma YhrP {F}(s w:state 64 F)a e:code s=Yh ->reached Yb4 s(panLang.Store a e)w ->YdX0(panLang.Store a e)=true ->exists high,a=YP5 high/\e=YVv high.
Proof.
intros C At Mark;pose proof(Yc4 YdX0 Yb4 s w _ C At Mark)as I.
rewrite field_store_sites in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as<- <-;
[exists false|exists true|exists false|exists true];auto.
Qed.
 
Lemma YhrQ {F}(caller:state 64 F)(bo arr out:word 64)(j n:N):code caller=Yh ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->Ya caller(strlit "index")(n2w j) ->j<n ->w2n bo+88<=w2n arr ->w2n arr+16*n+16<=w2n out ->YdXI caller bo arr.
Proof.
intros C Bo Id Count Above Room a e w dst At Mark Fw D.
destruct(YhrP caller w a e C At Mark)as(high& -> & ->).
assert(Iw:Ya w(strlit "index")(n2w j))by(unfold Ya;rewrite(YejO high caller w C At);exact Id).
destruct(YhrO high w j dst Iw D)as(b&p&B&Cell& ->).
rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ C receipt_keeps_block_name At)),Bo in B.
injection B as<-;unfold Yj in Cell;unfold field_word in Fw;rewrite Fw in Cell;injection Cell as<-.
intro E;apply(f_equal w2n)in E;pose proof(w2n_lt out)as Top.
destruct high;rewrite !Yq in E by lia;lia.
Qed.
 
End QcGx.
Module QcGy.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QdN Qao Qbn Qbt QbX Qab Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QiT Qbr Qam Qgo Qak Qgy Qag QdJ Qdq QcV Qa5 QL6 QW4 QA0 QcGu QSm QQ8 QRb Qb1q QcGt QcGw QVg Q0n QCm QSt QQS QcGx QAt QagL Qb1L.
Definition YhrR {F}(s:state 64 F)frame:=forall high u dst,reached Yb4 s(Store(YP5 high)(YVv high))u ->eval u(YP5 high)=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Theorem YhrS {F}(s:state 64 F)frame:code s=Yh ->YhrR s frame ->YdVi s frame ->forall p,List.In p(invariant_sites YKs Yb4) ->YdKx p=true ->p<>YdL5 ->p<>YdLJ ->YdLU p=false ->Yd0 Yb4 s(fun st=>holds frame(memory st))p.
Proof.
intros C Fields Slots p In Store Length Element Counter.
assert(L:YdL6 p=false)by(destruct(YdL6 p)eqn:Test;[apply YdLF in Test;contradiction|reflexivity]).
assert(El:YdVJ p=false).
{ destruct(YdVJ p)eqn:Test;[|reflexivity].
assert(J:List.In p(filter YdVJ(invariant_sites YKs Yb4)))by(apply filter_In;auto).
rewrite(proj2 remaining_stores_checked)in J;destruct J as[<-|[]];contradiction. }
assert(J:List.In p(filter YdVW(invariant_sites YKs Yb4))).
{ apply filter_In;split;[exact In|unfold YdVW;now rewrite Store,Counter,L,El]. }
rewrite(proj1 remaining_stores_checked)in J;apply in_map_iff in J as([a e] & <- &Member).
intros u r v At Live Run Flow;cbn[fst snd]in*.
apply(holds_local frame(memory u)(memory v));[|exact Live];intros addr Own.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u a)as[[[dst]| |]|]eqn:A;try solve[injection Run as _<-;reflexivity].
destruct(eval u e)as[value|]eqn:V;[|injection Run as _<-;reflexivity].
destruct(YdVX s u a e value C At Member V)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)));injection Run as _<-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|Ne];[|reflexivity].
assert(Ne:addr<>dst).
{ destruct Member as[H|[H|[H|[H|[]]]]];injection H as<- <-.
- exact(Fields false _ _ At A addr Own).
- exact(Fields true _ _ At A addr Own).
- exact(YdVm false s u frame dst C Slots At A addr Own).
- exact(YdVm true s u frame dst C Slots At A addr Own). }
congruence.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qah Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qax Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP QagL Qagf QcV Qbe Qwa QagN Qagh Qbu QdN QA0 QaG Qak Qgy QCm.
 
Import QAt Qagi QcGy QQS.
Lemma YhrT {F}(s:state 64 F) (out:word 64)frame p args:mapped s ->YjJ(Yky(w2n out+96))s ->YdWB s out ->YdXL frame(w2n YG)(w2n out) ->YN p(strlit "encode_receipt")args ->YcF Yb4 s(fun st=>holds frame(memory st))p(strlit "encode_receipt")args.
Proof.
intros M Floor Sponge Window Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yh(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yi guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached Yb4 s(Yi guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct(YdXD s out M Floor _ Re)as(hp&H&Low&Hi).
pose proof(YdXC s M _ Re(proj2 Sponge))as Actual.
apply(holds_local frame(memory(set_locals ls(dec_clock u))));[|exact Live].
intros a Owned;destruct(Window a Owned)as(Bottom&Top).
exact(YdWt _ v hp _ _ _ rv(path_mapped _ _ _ _ M Re)H Hi Actual E a Bottom ltac:(lia)).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(YdX5 u args ls rt err v Cu Enter E).
Qed.
Theorem YhrU {F}(s:state 64 F) (out:word 64)frame:mapped s ->YjJ(Yky(w2n out+96))s ->YdWB s out ->YdXL frame(w2n YG)(w2n out) ->YhrR s frame ->YdVi s frame ->
(forall p f args,List.In p(invariant_sites YKs Yb4) ->(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YN p f args ->YcF Yb4 s(fun st=>holds frame(memory st))p f args) ->YdLW s frame.
Proof.
intros M Floor Sponge Window Fields Slots Mutators;split;[exact(YhrS s frame(proj1 M)Fields Slots)|].
intros p f args In Writer Other Here;unfold YdKy,receipt_writers in Writer.
apply existsb_exists in Writer as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In k[strlit "create_ether";strlit "lst_new";strlit "encode_receipt";strlit "lst_push";strlit "clear_account_preserving_balance"])in K.
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Mutators _ _ _ In(or_introl eq_refl)Here).
- contradiction.
- exact(YhrT s out frame p args M Floor Sponge Window Here).
- exact(YdVl s frame p args(proj1 M)Slots In Here).
- exact(Mutators _ _ _ In(or_intror eq_refl)Here).
Qed.
End QcGz.
Module QcH0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QQ QaP QJ Qaf QN QL6 QcGv Qb1q QW4 Qaw QZ Qag Qgo Qkj QA0 Qbu Qdx Qfl Qao Qak Qab Qc4 QcV Qc1 Qac QcGz QED Qagi QQS Qan QcGy QSt Qagf.
Open Scope N_scope.
Local Opaque evaluate.
Definition YhrV {F}(s:state 64 F)frame:=YhrR s frame/\
forall p f args,List.In p(invariant_sites YKs Yb4) ->
(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YN p f args ->YcF Yb4 s(fun st=>holds frame(memory st))p f args.
End QcH0.
Module QGH.
Import QaP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8.
Import Qzj QPN Qf7 QOg QsU ProtectedGlobal Qa2 Qag QaL QaG.
Local Abbreviation body:=(Yi guestFn_lst_push).
Import Qb1l.
Definition YhrW {F}(s:state 64 F)(hp:word 64)bs pl rows n bo arr cell(read:word 64->Prop):Prop:=
(forall a,read a ->w2n a+8<=w2n hp) /\ read(bo+n2w 64)%w/\
forall(t:state 64 F)top,Yo t top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbR t bo arr pl rows n bs cell.
Definition YhrX {F}(s:state 64 F)l bs pl rows n bo arr cells:=exists hp data count cap,Yo s hp/\w2n hp<=w2n Yz/\16*cap<dimword 64/\count<=cap/\
Yfg s l data count cap/\forall c,cells c ->exists read,YhrW s hp bs pl rows n bo arr c read/\
(forall off,List.In off[0;8;16] ->~read(l+n2w off)%w) /\
(count<cap ->~read(data+n2w count*n2w 8)%w).
End QGH.
Module Q2n.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaG Qak QY Qan QbE Qbj Qgo QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX QOg Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QcX QbJ QPt QLv.
Import QGH Qca QZH ProtectedGlobal Qa2 Qag QaL QaP.
Example raw_row_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 5)YvK)YhC=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhrY {F}(s t:state 64 F)hp top bs pl rows n bo arr cell read:YhrW s hp bs pl rows n bo arr cell read ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YhrW t top bs pl rows n bo arr cell read.
Proof.
intros(Below&Count&Frame)Grow D B W K;split;[intros a R;specialize(Below a R);lia|split;[exact Count|]].
intros u stop H Range Du Bu Wu Ku;apply(Frame u stop H ltac:(lia)(eq_trans Du D)(eq_trans Bu B)).
- intros a R;exact(eq_trans(Wu a R)(W a R)).
- intros k In;exact(eq_trans(Ku k In)(K k In)).
Qed.
Definition YhrZ {F}(s:state 64 F)bo arr pl rows n bs cell l(read:footprint):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yan s bo 40 l/\
read(bo+n2w 40)%w/\YB4 s l read/\
exists hp,Yo s hp/\YhrW s hp bs pl rows n bo arr cell read.
Lemma Yhra {F}(s t:state 64 F)bo l read hp:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 40 l ->YB4 s l read ->Yo s hp ->evaluate(YvK,s)=(None,t) ->exists top,Yo t top/\w2n hp<=w2n top.
Proof.
intros M Bo(Dom&Ptr) (old&data&count&cap&H&Words&Pos&Size&Head& (End&Limit) &_)Hp Run.
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y0h false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIk _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YdVj false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YLf s _ _ _(YdC s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ya9(strlit "bo")(YQ8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call;destruct Words as(Base&Len&K).
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YeB3(YLX s l)z l hp count cap 8 rv M Hp Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Call)as(Frontier&Gain).
destruct(YcY _ _ _ _ Step)as(value&_& ->).
set(stop:=if count<?cap then hp else Yab hp(n2w(8*cap*2)))in*.
exists stop;split;[unfold Yo;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop));rewrite(proj2(Ybl _ _ _ _ Store));exact Frontier|lia].
Qed.
Theorem Yhrb {F}(s t:state 64 F)bo arr pl rows n bs cell l read:mapped s ->YhrZ s bo arr pl rows n bs cell l read ->evaluate(YvK,s)=(None,t) ->YhrZ t bo arr pl rows n bs cell l read.
Proof.
intros M(Bo&Slot&R&Live&hp&H&Reads)Run.
destruct(Yhra s t bo l read hp M Bo Slot Live H Run)as(top&T&Grow).
destruct(YfFI s t bo l read M Bo Slot Live Run)as(New&Keep).
assert(Keys:forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof raw_row_catalog_globals as All;rewrite forallb_forall in All.
exact(YbI k _(Ybx k 5)YvK(All k In)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[rewrite Keys by(unfold YhC;cbn;tauto);exact Bo|split].
- destruct Slot as(Dom&V);split;[now rewrite D|unfold Yj;rewrite Keep by exact R;exact V].
- split;[exact R|split;[exact New|exists top;split;[exact T|exact(YhrY s t hp top bs pl rows n bo arr cell read Reads Grow D B Keep Keys)]]].
Qed.
End Q2n.
Module QD6.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaG Qak QY Qan QbE Qbj Qgo QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX QOg Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QcX QbJ QPt QLv.
Import QGH Qca QZH ProtectedGlobal Qa2 Qag QaL QaP.
Import Q2n Q1X Q2C Qds.
Definition Yhrc {F}(s:state 64 F)bo arr pl rows n bs c raw stable read:=YhrZ s bo arr pl rows n bs c raw read/\Yan s bo 72 stable/\
YB4 s raw(YfFK bo stable) /\YB4 s stable read.
Lemma Yhrd {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:mapped s ->Yhrc s bo arr pl rows n bs c raw stable read ->evaluate(YvK,s)=(None,t) ->Yhrc t bo arr pl rows n bs c raw stable read.
Proof.
intros M(Raw&Slot&Peer&Stable)Run.
pose proof(Yhrb s t bo arr pl rows n bs c raw read M Raw Run)as New.
destruct Raw as(Bo&RawSlot&_&Vec&hp&H&_).
destruct(Yhra s t bo raw read hp M Bo RawSlot Vec H Run)as(top&Top&Grow).
destruct(YfFI s t bo raw _ M Bo RawSlot Peer Run)as(Next&Keep).
assert(Credit:YaJ(w2n hp)(globals t)).
{ destruct Next as(last&data&count&cap&L&_&_&_&_& (_&Limit) &_).
unfold Yo in L,Top;rewrite Top in L;injection L as<-;exists top;auto. }
split;[exact New|split;[split|split]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- unfold Yj;rewrite Keep by(right;left;reflexivity);exact(proj2 Slot).
- exact Next.
- apply(YfFN s t stable read hp Stable H Credit).
intros off In;apply Keep;right;right;exists off;auto.
Qed.
Theorem Yhre {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:mapped s ->Yhrc s bo arr pl rows n bs c raw stable read ->evaluate(YsG,s)=(None,t) ->Yhrc t bo arr pl rows n bs c raw stable read.
Proof.
intros M Live Run.
set(I:=fun u:state 64 F=>mapped u/\Yhrc u bo arr pl rows n bs c raw stable read).
enough(Final:I t)by exact(proj2 Final).
refine(Ybn2 I _ YvK eq_refl _ _ s t(conj M Live)Run).
- intros u Inv;exact Inv.
- intros u z(Mu&Pair)E;exact(conj(YQ _ _ _ _ E Mu)(Yhrd u z _ _ _ _ _ _ _ _ _ _ Mu Pair E)).
Qed.
End QD6.
Module QYJ.
Import Qak Qca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw.
Import Q0b Q1s QCm QED Qkj Qbu QQ8 QSm QcV QdN Qkc.
Local Abbreviation encoder:=(Yi guestFn_encode_receipt).
Import QYt QF5 Qkh Qbp QagL Q0b QRb Qb1j QagN QSt QagM Qwa QPw QQS Qf7 Qb1k Qb1l QiO Qak Qzj QCm.
Import QdN.
Definition Yhrf stable tail:=DecCall(YIh stable)One(strlit "lst_push")(Y0h stable)(Seq(YdVb stable)tail).
Definition Yhrg stable:=match filter YdVh(invariant_sites YKs(YekI stable))with|[DecCall _ _ _ _(Seq _ q)]=>q|_=>Skip end.
Definition Yhrh:=List.firstn 2 QYt.residual_stores.
End QYJ.
Module QcH1.
Import QGH Qak Qca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw.
Import Q0b Q1s QCm QED Qkj Qbu QQ8 QSm QcV QdN Qkc.
Local Abbreviation encoder:=(Yi guestFn_encode_receipt).
Import QYt QF5 Qkh Qbp QagL Q0b QRb Qb1j QagN QSt QagM Qwa QPw QQS Qf7 Qb1k Qb1l QiO Qak Qzj QCm QYJ Qw1 Q4R Q2s QQ QdN Qbu.
Section Walk.
Context {F:Type}(stable:bool)(caller x:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation root:=(YekI stable).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
Hypothesis Mc:mapped caller.
Hypothesis Cells:exists c,cells c.
Hypothesis Piece:if stable then reached Yb4 caller stable_push x else x=caller.
Hypothesis Pl:w2n YG<=w2n pl.
Hypothesis Order:w2n pl+64<=w2n bo.
Hypothesis Scratch:Yb5 x Yc9 Yc8 YG.
Hypothesis Fields:forall q,List.In q Yhrh ->Yd0 root x inv q.
Hypothesis Accounts:forall p f args,
(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YN p f args ->forall s pc ls rt rv z,reached root x p s ->inv s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->inv z.
Hypothesis Geo:forall s l,reached root x(Yhrf stable(Yhrg stable))s ->inv s ->eval s(Ya9(strlit "bo")(YQ8 stable))=Some(ValWord l) ->YhrX s l bs pl rows n bo arr cells.
End Walk.
End QcH1.
Module QcH2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGH QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import Qkj QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbu Qbn.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw Qw1 Q1s QHT Qa4 QED QdJ Qbr QeD QbN QaB QYt Qb1j QcH1 QYJ Qb1l QcFm QXD Qcb QF5 QSt QCm Q0b Qak QagL QQS QP8.
Section Settlement.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(first:state 64 F).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
End Settlement.
End QcH2.
Module QWk.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbw QbC Qax QN QT Q1S Qbj.
Local Opaque evaluate Yh guestAst.
Section Enclosing.
Variables owner mark:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint enclosing_on_spine(p:prog 64):option(prog 64):=if owner p then Some p else if mark p then None else match p with|Dec _ _ _ b=>enclosing_on_spine b|Seq a b=>if excludes_site mark allowed a then enclosing_on_spine b else None|DecCall _ _ f _ b=>if allowed f then enclosing_on_spine b else None|_=>None end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Theorem Y3a {F} p outer:enclosing_on_spine p=Some outer ->forall(s u:state 64 F)q,code s=Yh ->reached p s q u ->mark q=true ->exists v,caller_path owner outer v p s/\reached outer v q u.
Proof.
revert outer;induction p;intros outer Check st last goal Code Path Hit;cbn[enclosing_on_spine]in Check;destruct(owner _)eqn:Own in Check;try solve[injection Check as<-;exists st;split;[now apply at_mark|exact Path]];destruct(mark _)eqn:Miss in Check;try discriminate Check;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&t&Edge&Within)];try solve[rewrite Miss in Hit;discriminate];pose proof(Yfi _ _ _ _ Code Edge)as Ct.
- inversion Edge;subst;destruct(IHp outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_dec;[exact Own|eassumption|reflexivity|exact Before]|exact Inside].
- destruct(excludes_site mark allowed p1)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Ct Safe Within);congruence.
+destruct(IHp2 outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_seq;[exact Own|eassumption|exact Before]|exact Inside].
- destruct(allowed _)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allowed closed _ _ _ _ _ _ Code E Safe)as Bad end.
pose proof(YaU mark allowed closed _ _ _ _ Ct Bad Within);congruence.
+destruct(IHp outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_bind;[exact Own|eassumption|eassumption|reflexivity|reflexivity|exact Before]|exact Inside].
Qed.
End Enclosing.
End QWk.
Module Q2R.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX QOg Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP.
Local Lemma at_raw_binding {F}(s u:state 64 F)q:code s=Yh ->reached YvK s q u ->YP3 q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site YP3 outside_transaction child=true).
{ pose proof(YaU _ _(proj1 raw_push_closed)child v q u(Yfi _ _ _ _ C E)Off Next);congruence. }
unfold YvK in E;inversion E;subst;[eapply Yer;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem Yhri {F}(s u:state 64 F)q bo arr pl rows n bs c l read:mapped s ->YhrZ s bo arr pl rows n bs c l read ->reached YsG s q u ->YP3 q=true ->YhrZ u bo arr pl rows n bs c l read.
Proof.
intros M Live At Mark;remember(clock s)as fuel;revert s M Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Live At ->.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold YsG in E;inversion E;subst.
- rewrite(at_raw_binding(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+match goal with Run:evaluate(YvK,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;exact(IH(clock z)ltac:(lia)z(YQ _ _ _ _ Run M)
(Yhrb(dec_clock s)z bo arr pl rows n bs c l read M Live Run)Next eq_refl)end.
+exfalso;match goal with H:evaluate(YvK,_)=(Some panSem.Continue,_) |- _=>exact(YfT YvK eq_refl _ _ _ H)end.
Qed.
Local Opaque YfFO.
End Q2R.
Module QNI.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX QOg Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Definition YsV(p:prog 64):=match p with Seq(While _ row)_=>YP3 row|_=>false end.
Definition Yhrj:=enclosing_on_spine YsV YP3 outside_transaction(YekI false).
Definition Yhrk:=match Yhrj with Some(Seq _ tail)=>tail|_=>Skip end.
End QNI.
Module Q0y.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbw QbC Qax QN QT Q1S Qbj.
Local Opaque evaluate Yh guestAst.
Section Replace.
Variable mark:prog 64->bool.
Variable replacement:prog 64.
Definition Yhrl(build:prog 64->prog 64)(rest:option(prog 64)):=match rest with Some q=>if mark(build q)then None else Some(build q)|None=>None end.
Fixpoint replace_spine(p:prog 64):option(prog 64):=if mark p then Some replacement else match p with|Dec k sh e b=>Yhrl(Dec k sh e)(replace_spine b)
|Seq a b=>Yhrl(Seq a)(replace_spine b)
|DecCall k sh f args b=>Yhrl(DecCall k sh f args)(replace_spine b)
|_=>None end.
Theorem Yhrm {F} target(u s:state 64 F)p:caller_path mark target u p s ->mark replacement=true ->forall new,replace_spine p=Some new ->caller_path mark replacement u new s.
Proof.
intros Path Hit;induction Path;intros new Check;cbn[replace_spine]in Check;try rewrite H in Check.
- destruct target;cbn[replace_spine]in Check;rewrite H in Check;injection Check as<-;apply at_mark;exact Hit.
- destruct(replace_spine b)as[next|]eqn:R;cbn[Yhrl]in Check;[|discriminate Check].
destruct(mark(Dec k sh e next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_dec;[exact Off|eassumption|assumption|apply IHPath;reflexivity].
- destruct(replace_spine b)as[next|]eqn:R;cbn[Yhrl]in Check;[|discriminate Check].
destruct(mark(Seq a next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_seq;[exact Off|eassumption|apply IHPath;reflexivity].
- destruct(replace_spine q)as[next|]eqn:R;cbn[Yhrl]in Check;[|discriminate Check].
destruct(mark(DecCall k sh f args next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_bind;[exact Off|eassumption|eassumption|assumption|assumption|apply IHPath;reflexivity].
Qed.
End Replace.
End Q0y.
Module QYb.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX QOg Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Definition Yhrn:=enclosing_on_spine YsV YqB outside_transaction Yb4.
Definition YAm:=match Yhrn with Some(Seq _ tail)=>tail|_=>Skip end.
Example stable_loop_routes:Yhrn=Some(Seq YsG YAm) /\
replace_spine YsV(Seq YsG Yhrk)Yb4=Some(YekI false) /\
enclosing_on_spine YqB YqB outside_transaction YAm=Some stable_push/\
replace_spine YqB stable_site YAm=Some YfFO/\
excludes_site YqB outside_transaction YsG=true/\
excludes_site YqB outside_transaction(Seq(YdVb true)(Yhrg true))=true/\
stable_push=Yhrf true(Yhrg true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example stable_copy_keys:forallb(fun k=>globals_check k(preserves_key k 5)(before_mark YqB YAm))YhC=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhro {F}(s t:state 64 F)q:code s=Yh ->reached stable_push s q t ->YqB q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
destruct stable_loop_routes as(_&_&_&_&_&Safe&Shape).
exfalso;enough(Off:excludes_site YqB outside_transaction child=true).
{ pose proof(YaU _ _(proj1 ProofBatch0082.QX9.exclude_stable_push)child v q t(Yfi _ _ _ _ C E)Off Next);congruence. }
rewrite Shape in E;unfold Yhrf in E;inversion E;subst;
[eapply Yer;[exact(proj1 ProofBatch0082.QX9.exclude_stable_push)|exact C|eassumption|reflexivity]|exact Safe].
Qed.
End QYb.
Module QcH3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGH QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import Qkj QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbu Qbn.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw Qw1 Q1s QHT Qa4 QED QdJ Qbr QeD QbN QaB QYt Qb1j QcH1 QYJ Qb1l QcFm QXD Qcb QF5 QSt QCm Q0b Qak QagL QQS QP8 QYb QD6 QX9 QcH2 QNI Q2n Q0d QPt QaN.
Section Sites.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).
End Sites.
End QcH3.
Module QcH4.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx QfA Qaz QaiC Q8u Qlg QaiD Qdp Qdw Qac Qb4.
Definition YEK {F}(sys:state 64 F):=forall target,Ya sys(strlit "target")target ->forall launch,reached(Yi guestFn_process_unchecked_system_transaction)sys Yce launch ->memory launch target=memory sys target ->YQ0 launch target.
Definition Yhrp {F}(start sys:state 64 F):=forall b first target,reached QG.entry_call start YaV b ->reached YaV b(Yi guestFn_process_unchecked_system_transaction)first ->Yl first=Yl b ->Y2L YkW b YoZ first sys ->Ya sys(strlit "target")target ->memory sys target=memory first target.
Theorem Yhrq input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->Yhrp start sys ->YEK sys.
Proof.
intros D start Sys U P T Prior target Name launch R E.
destruct(YdbC input ctxt s0 k sys lower target D Sys Name T U P)as(b&B&From&Miss).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcvS YkW YoZ b sys(path_mapped _ _ _ _ M B)From)as(first&First&Frame&Cases).
apply(Miss Yce launch(Yn _ _ _ _ _ _ Sys R));rewrite E.
destruct Cases as[<-|Later];[|rewrite(Prior b first target B First Frame Later Name)].
all:exact(f_equal(fun st:state 64 _=>memory st target)Frame).
Qed.
End QcH4.
Module QcH5.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QdN Qao Qbn Qbt QbX Qab Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 QiT Qbr Qam Qgo Qak Qgy Qag QdJ Qdq QcV Qa5 QL6 QW4 QA0.
Lemma Yhrr {F}(s t:state 64 F)bo off n name r:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off<dimword 64 ->n<dimword 64 ->off<>n ->evaluate(accumulate n name,s)=(r,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros Bo Fit Bound Apart W;unfold accumulate in W.
set(e:=Op asm.Add[Ya9(strlit "bo")n;Var Local name]:exp 64)in*.
pose proof(YdC s(strlit "bo")bo n Bo)as A.
destruct(eval s e)as[v|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _<-;reflexivity. }
destruct(Yxh s _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _<-;reflexivity].
- destruct(YbK _ _ _ _ _ _ A V W)as(_&_&Keep);apply Keep.
intro Eq;apply Apart;exact(proj1(Yds bo off n Fit Bound)Eq).
Qed.
End QcH5.
Module QcH6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).
Import Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QjF Qcf Qbp Qw1 Qlo Qb38 QcFn Qcb QcH5 QcGv QcGt QaP Qck Qjw Qgo Qag QZ Qdq QdJ.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(YkJ bo arr pl rows n bs cells s/\Yo0 s bs bo arr).
End Pointer.
End QcH6.
Module Q2S.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Lemma Yhrs {F}(s u:state 64 F)bo arr pl rows n bs c raw stable read ptr:mapped s ->Yhrc s bo arr pl rows n bs c raw stable read ->caller_path YqB stable_push u YAm s ->eval u(Ya9(strlit "bo")(YQ8 true))=Some(ValWord ptr) ->YB4 u ptr read.
Proof.
intros M((Bo&_&_&_&hp&H&Foot) &Slot&Peer&Stable)Path Operand.
destruct stable_loop_routes as(_&_&_&Replace&_).
pose proof(Yhrm YqB stable_site _ _ _ _ Path eq_refl _ Replace)as Full.
pose proof(cut_path_reaches _ _ _ _ _ Full)as At.
pose proof Stable as(old&data&count&cap&Ho&Words&Pos&Size&Head& (End&Limit) &Sep).
unfold Yo in Ho;rewrite H in Ho;injection Ho as<-.
destruct(YfFb s u stable_site hp M H Limit At eq_refl)as(Credit&Keep).
assert(Keys:forall k,List.In k YhC ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In;pose proof stable_copy_keys as K;rewrite forallb_forall in K.
exact(YbCu k _(Ybx k 5)_ _ _ _ _ Path(proj1 M)(K k In)). }
assert(D:memaddrs u=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ M At));exact(eq_sym(proj2 M))).
destruct Credit as(top&T&Gain&TopLimit).
pose proof Peer as(h&pdata&pn&pc&Hpeer&_&_&_&_&_&Psep).
unfold Yo in Hpeer;rewrite H in Hpeer;injection Hpeer as<-.
assert(CU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Keys by(unfold YhC;cbn;tauto);exact Bo).
assert(SU:Yj u bo 72=Word stable).
{ unfold Yj;rewrite Keep by(apply(proj1(Psep _(or_intror(or_introl eq_refl)))));exact(proj2 Slot). }
pose proof(YLf u _ _ _(YdC u _ _ _ CU)ltac:(rewrite D;exact(proj1 Slot))SU)as E.
change(eval u(Ya9(strlit "bo")(YQ8 true))=Some(ValWord stable))in E;rewrite E in Operand;injection Operand as<-.
exists top,data,count,cap;split;[exact T|split].
- destruct Words as(W&X&Y);unfold Yfg,Yj;split;[|split];rewrite Keep;try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros x R;destruct(Sep x R)as(Old&Hdr&Buf);split;[exact(N.le_trans _ _ _ Old Gain)|exact(conj Hdr Buf)].
Qed.
Lemma Yhrt {F}(s:state 64 F)l P:mapped s ->YB4 s l P ->YcMq s l P.
Proof.
intros M(hp&data&n&cap&Heap&Words&Pos&Size&Header& (End&Limit) &Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
apply(YdWK s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Example raw_loop_receipt_path:enclosing_on_spine YsV YP3 outside_transaction Yb4=Some(Seq YsG YAm) /\
excludes_site YP3 outside_transaction YAm=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q2S.
Module QcH7.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qml Qew QRK Qwa QxT QSX QU5 QcG Qc4 QaS Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg Q2S QcH5 QCm QagL Qagf QAt QUI QPw QiA QL6 QSm QQ8 QSt Qeu Qcd Qan Qfl Qdx Qc1 QaeN QA0 Qbu.
Section Receipt.
Context {F:Type}(s:state 64 F)(bo arr pl rows n bs c out:word 64).
Local Abbreviation word:=(bo+n2w 24)%w.
Local Abbreviation frame:=(YiE word(memory s word)).
End Receipt.
End QcH7.
Module QcH8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).
Import Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QjF Qcf Qbp Qw1 Qlo Qb38 QcFn Qcb QcH5 QcGv QcGt QaP Qck Qjw Qgo Qag QZ Qdq QdJ QcH6 QcH7 QED Qan Qaj Qi9 Q1V.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(YkJ bo arr pl rows n bs cells s/\Yo0 s bs bo arr).
End Pointer.
End QcH8.
Module QcH9.
Import Base.
Import words.
Import panLang.
Import panSem.
Import QcH2 QcH8 QcH7 QcH3 QNI QYt QaN QD6 QPt Q2S QQS QaP QQ.
Open Scope N_scope.
Section SharedLoop.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).
End SharedLoop.
End QcH9.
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
Import Qic QaA Qc0 QtD Qr7 Qbr QeD Qdq QiV Qgo QbT QrH Qob QaT Qbi QG QJ QQ Qav Qaa Qaj QaM Qai QU Qau Qad Qac QY QiB Qlo Qf0 Qar QZ Qab Qa6 QaD Qa4 Qaz QeE QN QT Qaf Qca QgF Qib Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yhru {F}(site:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:=Ya site(strlit "m")msg/\Yj site msg 24=Word ptr/\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)YbC=Some(ValWord buf) /\
w2n buf+64<=w2n tx/\w2n arr+128<=floor/\
YaT site bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\len=Yc6 bo arr)) /\
Ygd site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Theorem Yhrv input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val msg ptr tx log buf dir floor fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->let s:=set_locals ls(dec_clock site)in evaluate(Ybf,s)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YkJ bo arr pl rows n bs(fun c=>c=ws)site ->Yhru site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->YepB bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Run Cut Inv(Named&Target&Low&Journal&Buffer&Top&Floor&Tables&Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Here:reached QG.entry_call start Ybf s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed&Root&Bad&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Root Bad Here)as(q&out&Mark&Out&Path).
pose proof(Yc4 _ _ _ _ _(proj1 M)Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp&old&fresh&warm&Hp&_&_&_&_&_&MsgEnd&FirstEnd&Bs&_).
destruct(Yo7 input ctxt s0 k out _ s D Out Path)as(owner&Owner&Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as<-.
pose proof(Yvg input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_&_&Ix&hp0&d&parts&records&zones&keybuf&fl&_&_&_&_&_&KeyEnd&_).
destruct Ix as(hi&journal&kb&items&row&_&_&Buf0&Align&Order&_).
change(FLOOKUP(globals site)YbC=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as<-.
destruct(YbiN start s lower M(Yae _ _ _ D)U P Here ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(h&fp&sp&A&O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:Ya s(strlit "msg")msg).
{ destruct Enter as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as<-.
rewrite(YP _ _(proj1 M)_ _ At)in Look.
assert(Fn:FLOOKUP Yh(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)))by(vm_compute;reflexivity).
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
*exact(YAk site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence)eq_refl Cat).
Qed.
End QQs.
Module QSx.
Import QQO QhQ Q7B QqS Qbo QM4 QUu QT0 Qmi Qw1 QbF Qtn.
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
Import Qic QaA Qc0 QtD Qr7 Qbr QeD Qdq QiV Qgo QbT QrH Qob QaT Qbi QG QJ QQ Qav Qaa Qaj QaM Qai QU Qau Qad Qac QY QiB Qlo Qf0 Qar QZ Qab Qa6 QaD Qa4 Qaz QeE QN QT Qaf Qca QgF Qib Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QQs QSS QRx QcFn QHr QcEV QFE QaR QiI QdJ QaV QsS QP9 QcEU QGe Qag.
Import Qa7 Qas Qaq QeH.
Lemma Yhrw {F}(s:state 64 F)bs tx msg fence first regular lo base arr:w2n lo<=w2n base ->w2n base<=w2n arr ->YaT s bs tx msg fence first(YLy regular lo arr) ->YaT s bs tx msg fence first(YLy regular base arr).
Proof.
intros Low Hi(hp&old&fresh&warm&Ptr&A&Cap&Bs&Tx&Fence&Msg&End&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact A|split;[exact Cap|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact End|]]]]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|split;[exact W|split;[|split;[exact ND|]]]]]]].
- split;[|exact(proj2 Group)];intros item I;destruct(proj1 Group item I)as(R&Apart);split;[exact R|].
intros b len d size[Reg|(-> & ->)]Seg;[exact(Apart b len d size(or_introl Reg)Seg)|].
pose proof(Apart lo(Yc6 lo arr)d size(or_intror(conj eq_refl eq_refl))Seg).
unfold YV,Yc6 in*;lia.
- intros b len[Reg|(-> & ->)];[exact(Bounds b len(or_introl Reg))|].
pose proof(Bounds lo(Yc6 lo arr)(or_intror(conj eq_refl eq_refl))).
unfold Yc6 in*;lia.
Qed.
Definition Yhrx {F}(s:state 64 F)(a:word 64):=exists env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) /\a=(env+n2w 32)%w.
Import Qdz QDp QOm Qjn Qan QdX Qbs QCR Qwu QPb QSv QzP QbG.
End QSx.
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
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QcFP QcFO QpE Qlo Qc2 QPI QbW Qmw QJP Qca QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcFB QcF8 Qcb QcFQ.
Import words.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qab Qaa Qai Qam QJP QbW QTk QiB QJp Qdw Qff Qb2 Qlo QfA QgF Qa4 Q7d Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 Qbp QaM Qay Qbm QeC Qaux Qez QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq QavA Qcy QiQ QaB QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaW QaP QFo QDa Qb1 Qdc Qa3 QbA Qad QZ Qar.
Import panSem.
Import Qb1 Qbs Qcm Qbq Qas QaI QaW Qa9 Qbd Qae Qfh Qa3 Qaq Qdc Qgg Qc6 Qf0 Qcq Qoy QQ QY QaQ Qaj Qab Qa4 Qak Qad QaV Qgs Qai QfD QZ Qha Qg3.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qb7 QeS Qev Qf0 QaD QGa Qbs Qa9 Qas Qaz QaI Qfp Qh3 Qaq Qb3 Qad.
Import alignment.
Import QFl QbIl Qc6 QaI Qb1 QcFR QSM QcFx Qb61 Qlo QoY Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QU Qav Qaj Qbj QcA QaM Qdp QbW Qq9 Qmr QvV QD3 Qon QY Qad QeC Qax Qmw Qac QGR QTk QGG QiB QP8 QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QbN QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR Qcb QcFy QcFi QcEa QcEZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation mark:=(Yfd "sender").
Local Abbreviation price:= (Yfd "price").
 
Theorem Yhry input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->Ya en(strlit "tx")decoded ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path price YfS p(Ydg false)m ->lower<=clock p ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->YjT en bs bo ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr ->exists key ts log buf dir floor,let regions:=YmS(fun b len=>Yhni bs pl rows n bo arr ts log buf decoded b len \/Yexj bs bo b len)key in
Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n ts/\
Ycy bs pl rows n bo arr ts log buf regions p/\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor/\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(YmS(Ype bs pl rows n bo arr ts log buf)key)key/\
Ycy bs pl rows n bo arr ts log buf(YmS(Ype bs pl rows n bo arr ts log buf)key)p/\
Yo en ts/\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage/\YhJ ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr EnvRows KeyLo KeyBo BoArr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycp _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhoj _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yexi start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)as(_&Inv&Word&Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YVn start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yai en(Ydg false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc2.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YekT start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old&Gap).
destruct(Y3h start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof(Yhnc start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc&key&Head&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&Words&La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _(Yhow m bs pl rows n bo arr ts log buf _(Yhnf m bs pl rows n bo arr ts log buf _(Yhnh m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_&_&_&_&_&_&_&Span&_);lia) (Gap ts log buf G))
(Yhox start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)EnvRows ltac:(lia)BoArr ts log buf G)KeyLo KeyBo))Ca)as(Fit&Q&L&C&RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(Yn _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct(Yhn7 start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(obj&recip&Dlo& (Obj&_) &_).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as<-.
destruct(YtW start en m lower M B Site U P Te Fresh)as(top&Htop&Tsm&_&_&_&FreshWords).
pose proof G as(h&_&_&H&_&_&_&Th&_&Gt&_);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah&_&_&Ha&_&_&_&AF&_).
unfold Yo in Heap,Ha;rewrite Heap in Ha;injection Ha as<-.
destruct Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")Yny Yai=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code(eq_refl:keeps_key(strlit "journal")Ydm Yai=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QcHA.
Module QcHB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpE QcFw QcFy QcFz QcFh QGe QbXI QSM QpT Qa4 QbXC QRc QcFR QcFB QcFW Q3D Qb61 Qc2 QcE4 QJ Qaf QG QU QN QT Qcb QQ Qab Qaa Qaj Qav QFg QN3 QaN Qkg Qgo Qaz QgJ Qaq Qob Q0N Qsv QbXF Qao Qad Qae QnD Qam Qai Qan QaF QbW QbXB QcFv Qb7 QaD Qb1 QaM QPI QbXH QcP Qbi QbT QaT Q5D QcEV QgF Qas QFl Qcj QoY.
Import List.
Import words alignment.
Import lemmas.
Import QFl QsG QsO Qd8 Qdh Qfd Qog Qgn Qgc Qcz Qan Qaj QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml Qau QbP Qtx Qaw ProtectedGlobal Qa2 QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Q5D QcFP QcFO QPI Q8J QTe Qgo Qag QeH Qa7 QcFB QcF8 Qcb QcFQ QpE Qmw Qb61 QoY QMX Qca QnD Qab Qaa Qai Qam QJP QbW QTk QiB QJp Qdw Qff Qb2 Qlo QfA QgF Qa4 Q7d Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 Qbp QaM Qay Qbm QeC Qaux Qez QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq QavA Qcy QiQ QaB QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaW QaP QFo QDa Qb1 Qdc Qa3 QbA Qad QZ Qar.
Import panSem.
Import Qb1 Qbs Qcm Qbq Qas QaI QaW Qa9 Qbd Qae Qfh Qa3 Qaq Qdc Qgg Qc6 Qf0 Qcq Qoy QQ QY QaQ Qaj Qab Qa4 Qak Qad QaV Qgs Qai QfD QZ Qha Qg3.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qb7 QeS Qev Qf0 QaD QGa Qbs Qa9 Qas Qaz QaI Qfp Qh3 Qaq Qb3 Qad.
Import alignment.
Import QFl QbIl Qc6 QaI Qb1 QcFR QSM QcFx Qb61 Qlo QoY Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QU Qav Qaj Qbj QcA QaM Qdp QbW Qq9 Qmr QvV QD3 Qon QY Qad QeC Qax Qmw Qac QGR QTk QGG QiB QP8 QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QbN QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR Qcb QcFy QcEa QcEZ QRx QcFi QcHA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example price_before_environment:first_before(Yfd "price")YeE(Ydg false)=Some YfS.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yhrz input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall x z r,reached QG.entry_call start Yai x ->evaluate(Yai,x)=(Some(panSem.Return r),z) ->lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->YjT en bs bo ->YjT e bs bo/\Yhlw e bs arr/\
exists be he,let a:=(be+n2w 32)%w in
memory e a=memory en a/\
w2n YG<=w2n a/\w2n a+8<=w2n he/\Yo e he/\w2n he<=w2n Yz/\
forall q t,reached Yai en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yhp0 t bs bo.
Proof.
intros D start guard U P Init Prior Input At Fresh Path Time Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycp _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhoj _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhn7 start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Prior en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YwK(Yfd "price")YeE _ _ _ _ _ Path price_before_environment)as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhry input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Init Prior Input At Named Fresh Head ltac:(lia)Mf Seed Low Sponge ltac:(lia)ltac:(lia)Rows ltac:(lia)ltac:(lia)Arr)as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(ToM:reached Yai en(Ydg false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Head))as ToP.
pose proof(Yn _ _ _ _ _ _ ToP(cut_path_reaches _ _ _ _ _ Tail))as ToE.
pose proof(Yn _ _ _ _ _ _ At ToP)as Rp.
destruct ProofBatch0117.QcE4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc4 Yh2 _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yhou input ctxt s0 k lower en D U P At Te)as(be&actual&ben&Word0&BenLo&BenHi&BeEnd&Loc).
set(a:=(be+n2w 32)%w)in*.
destruct(Loc _ _ ToP)as(BeP&Bo0&Lbs&Lsk&Lj).
rewrite BoP in Bo0;injection Bo0 as<-.
pose proof(proj1 L)as(h&old&fresh&Ptr&Align&Cap&BsTop&TxTop&BsName&TsName&_).
destruct(Yo7 input ctxt s0 k out YfS p D Ro Site)as(owner&Owner&Sk).
rewrite BsName in Owner;injection Owner as<-.
pose proof(Lbs bs BsName)as BsA;pose proof(Lsk _ Sk)as KeyA;pose proof(Lj _ J)as LogA.
set(reg:=YmS(fun b len=>Yhni bs pl rows n bo arr ts log buf decoded b len \/Yexj bs bo b len)key).
assert(High:forall b len,reg b len ->w2n bs<=w2n b).
{ intros b len[[[[[_ H]|[->_]]|[->_]]|[->_]]|[->_]];lia. }
assert(Own:w2n bs<=w2n(YE bs) ->reg(YE bs)64).
{ intro H;left;left;left;left;split;[apply QgJ.active_key_region|exact H]. }
destruct(Yhoy input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage reg
D U P Ro Site Tail ltac:(lia)BoP J Sponge ltac:(lia)Arr ltac:(lia)Fl ltac:(lia)Low Size Fit Sender High Own Q L Qs Ls C Above Empty)as(Le&Frame).
assert(Covers:reg(YE bs)(w2n bo-w2n(YE bs)))by(left;right;split;reflexivity).
assert(Inside:YB(YE bs)(w2n bo-w2n(YE bs))a)by(unfold YB;lia).
pose proof(Frame _ _ a Covers Inside ltac:(lia) (or_intror LogA)ltac:(lia))as Ke.
assert(BeforeOutput:w2n a<w2n bo+88)by lia.
pose proof(PriceWords a ltac:(lia) (or_introl BeforeOutput)ltac:(lia))as Kp.
pose proof(proj1 Le)as(he&_&_&He&_&HeCap&_&TsEnd&_).
split.
- intros h0 xs Bind Ready r In b0 len c size Owned Seg.
exact(Yhoz e bs pl rows n bo arr ts log buf reg Le h0 xs Bind Ready r In b0 len c size(or_introl(or_intror Owned))Seg).
- split.
{ refine(Yhlx e bs pl rows n bo arr ts log buf reg Le Covers _ ltac:(lia)Arr).
left;left;right;split;reflexivity. }
exists be,he;fold a.
repeat first[split;[assumption|]|split;[lia|]|split;[exact(eq_trans Ke Kp)|]].
intros q t R;destruct(Loc q t R)as(X&Y&_&_&Journal).
split;[exact X|split;[exact Y|]];intros env Name;rewrite X in Name;injection Name as<-.
exact(conj BeEnd(conj KeyA Journal)).
Qed.
End QcHB.
Module QcHC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qaa QU Qav Qai Qan Qaz QaD QY Qlg Qany Qane Qu7 Qac Qbp QaN.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import Qbz Qxt QbXE Qb2M Qd9 Qag QoO Qqt QbW QaX QG QQ QN QT QJ QaM Qai Qab Qgo Qaa Qah Qa4.
Import alignment.
Import Qdw Qdp Qex QRv QcD.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QaB Qgi QaX Q7Z Qgz Qb2 QeC.
Import words alignment.
Import QFl QFo QsG QsO Qd8 Qdh Qfd Qog Qgn Qgc Qcz Qan QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz QaH Qcy QaP QHm Q3B Q6d Qvh QSY Q4j QdK Q3C Q4y QgN Qbg Qb3.
Import Q4k QpH Q6z Q5i Qml QbP Qtx ProtectedGlobal Qa2 QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QpT Qd7 Q7Q QYj Q61 Q3D Q7D Q5D QW5 Qfc Q8x QOL QbI.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB.
Import Qb2c QFg Q9D QuU Qb2f Qkh QcE4 QcEO Q8J QTe QeH Qa7 QN3 Qb2N QcEQ QcER Qob Qb7 QcES Qw1 QBT QBL Qff Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QRc QSq QcET Qb2u QcFW QpE QcFB QcFN QPI QbX6 QcFT QIL QcFk QcFm QcFl QXD Qcb Qb38 QcFn QSS Qxt Qlg Qqt QHr QcFt QcFv QEU QaE Qat Qah Qgo Qau Qcw QcG QbT QZ Qbi Qb62 QoO QWI QWS Qa1 Qag QJP QVE QaX QbC Qbp QaT QLG Qb1L Q8h Qcf Qao QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qdp QbW Qq9 Qmr Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QiB QP8 Qb1 Qar Qez QeD QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import QoO Qxt QMu QTZ Qdw Q6u.
Open Scope N_scope.
 
Theorem Yhs0 input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YcP sc ->lower<=clock sc ->exists b sys bo arr pl rows n bs cell,reached QG.entry_call start YaV b/\lower<=clock b/\
reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys/\lower<=clock sys/\
globals sys=globals b/\memory sys=memory b/\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\
w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yh9l start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YIm start en M Ren)as(init&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Ti.
destruct(Yhp8 input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia)ltac:(lia))as(b&bret&h&hret&Rb&_&Beacon&_&_&Ch&Hist&Ci&_).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S&A).
pose proof Beacon as Run;rewrite A in Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid0&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yi guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as Eq;subst pc.
assert(Rsys:reached YaV b(Yi guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached YaV b Yj8 b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(YaE _ _ _ _ Rsys)as Tsb.
destruct(Yhp5 input ctxt s0 k b _ lower D Rb Rsys ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&cell&Ws&Pl&Sp&Lo&Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End QcHC.
Module Q4F.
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
Import QaB QbXI QbWe Qgo Qag Qbz Qav QJi QGe QbWl Qan Qaj QaM Qa7 QaD QbXG QQ Qab Qai QJ Qqt Qaa QG Qbv Qae Qam QN QoO QIL QcFw QbW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition Yhs1 {F}(start:state 64 F)lower:=forall b initial be,reached QG.entry_call start YkM b ->reached QG.entry_call start(Seq Yek Yfu)initial ->lower<=clock initial ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w.
Theorem Yhs2 input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->lower<=clock en ->exists be bo key,(Yey6 start lower ->Yhs1 start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YG<=w2n key/\w2n key+27<=w2n bo/\
w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yai en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YIm start en M En)as(initial&head&ordinal&ls&rv&last&Init&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Te.
destruct(YgQo input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdJ _ _ _ _ _ Route)as ToInit;pose proof(YaE _ _ _ _ ToInit)as Ti.
destruct(YXx start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tb.
destruct(YXN input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&Digit&Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
assert(KeepAt:forall key allowed q t,forallb(Qag.entry_ok key allowed)(functions guestAst)=true ->keeps_key key allowed Yoc=true ->reached YkM b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yal _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(Yn _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached YkM b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yal _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Yny YkM=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached YkM b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Yny YkM=true)R));exact BoB. }
assert(ToEnF:reached YkM b Yai en)by exact(Yn _ _ _ _ _ _ ToInit ToEn).
destruct(YgPd input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)as(st&raw&env&hdr&_&_&_&_&EnvName&RawKey&Floor&KeyEnd&cap&Top&Limit&_).
rewrite Be in EnvName;injection EnvName as<-. unfold Yo in Hp;rewrite Hp in Top;injection Top as<-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret KW.
destruct(Yey9 input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier&Init2&_&_&Words).
assert(earlier=initial)by(exact(Yexw start earlier initial M Init2 Init));subst earlier.
 
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w)by exact(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _))).
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }
now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(Yn _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_&_&_&Skey&Jr&Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydm Yoc=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key Ydm Yoc=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")Ydm Yoc=true)R)in N;exact(Jr log N).
Qed.
Theorem Yhs3 input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yey6 start lower ->Yhs1 start lower ->reached QG.entry_call start Yai en ->lower<=clock en ->exists be bo key,memory en(be+n2w 32)%w=Word key/\w2n YG<=w2n key/\w2n key+27<=w2n bo/\
w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yai en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n(be+n2w 32)%w).
Proof.
intros D start U P Ret KW At Cut.
destruct(Yhs2 input ctxt s0 k lower en D U P At Cut)as(be&bo&key&W&H).
exists be,bo,key;exact(conj(W Ret KW)H).
Qed.
End Q4F.
Module QcHD.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg Qj9 QdP Qmb Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll.
Import QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE.
Import QjU Quc QeY QiY Qzz Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf.
Import QWv.
Import QIW QJz QOt Qdj QVO QcP Qy2 QaC QaG QaL QpY QDO QDT QxO QeP Qmf QcS Qae3 QZ1 Qvo Qde QbZ Qxp QnJ.
Import Qox Q4N Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK QC2 QPT Qe7 QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QVi QVv.
Import QbQ4 Qpy Qnk Q9J Q9K QMT Q9Y QRU QWe Quh Qb3x Qb3y.
Import Qcr QeN Qvd QbCX QR8 Qes Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QKl QlM QYr Q0M Q1b Qact QQV QzT Qzq Qtm Qj2 QT8 QCq Qcw QcM Qr9 QbQ5 QtV.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Import Qsl QbQ8 QAa QiR Qsm QbQ9.
Import Qso BBPc.
Import Qrz QbQA QiC Qqm QbQB QbQC QbQD QVj Qlr QC5 QEN QTy.
Import BBCopy Qoo.
Import Qet Qew QvT.
Import QOP Q74 QdN QpQ QxL QRO QQk QHa QDg QoF QkZ QPY Qb5F Q9M QO9 QgQ QYh Q42 Q9v Qb5G Qb5H QbDB Qci Q6h Q8H Q5L QAf.
Import QIq QdY Qwj QoR Qhr QmY Qa0 QhU QL2 Qpq Qw4 Q73 Qrg Qe8 Qcv QzX Qmu QcN QiL QaR Q9Z Q7w Q0s QcR Q5R Q9e QP2 QoD Qk1 QOw Q90 QbQX Q7S Q7z QAv QdT Q91 Q76 Q86 Qh5 QMF QhC QQ9 Qqy.
Import QbQY QQz Qyx QPa Qxw QAK.
Import QNS QSO QDb QDC Qpz Qjr Qrq QxF QmG QyS QBr QpU Qce Qpj QcX Qd3 Qql QcD QbH QRa Q2W QvL QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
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
Import QA1 Qj0.
Import Qcd QpB Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qar QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY QaA QbF Qcm Qbs Qbh QaR Qb9 QMj QJS Qbm QfS QaI Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QNH QkZ QxL QRO Q7y QSK QQk Qe0 QOP Qbo Qhy QkM Q5B Qkz QHa.
Import Qlk QcS Q9k Qom QCW Q8b QxO QakY Qmf QaDM.
Import Q6A QTD QbE5 QbQb Qo3.
Import SiteEm Qr0 QsF Qix Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP QnV Qor Qkb QtO QsK QfH QeA QoW QtB Qmg QhK Qtr QsN Qtj Qm8 CoreSites3 QaB QqX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu QPY QbQJ.
Import QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QbQi QbQj QGi QbI QbQk QbQm QPR QbQn QbQZ Qcl QaT Qrv QPM QQh QAJ.
Import Qew Qfw QdR.
Import Qsa.
Import Q77 QRo Qbg QOx QHM Q5u Q6B QbM2 QbK8 QbQo QbQq QbQr QbQt Q2W Qu1 QpK Qqa QP1 QaJu.
Import QadL QbJ Qje QcW Qpy Qy7.
Import QN9 QmY QIq QY0 QlJ QqJ QwG Qkx QBK QaMf QbQu QN4 QXc QqD Qci QzE QFz Qxd QtW QaZ QZ5 QaV.
Import Qkp QkV Qmz Qdu Qan QKF QdN QagN Qbn QcR QaqQ Qut Qhr QaqS QadR QadQ QvT QL2 Qa9P QkA.
Import Qx9 QW2 QdH Qgk QV5 QIT QGE QBq QpL QPz QJw Qwx QxA.
Import QNS QvL QRa QQz SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qv3 Qrq QxF QmG QyS QBr QpU Qei Qpj QcX Qd3.
Import QhF QAv Q9L QDx QSN QLT Qcp Qas Qkt QsL Qwt QIe QbK QNw Qcs Qi3 Qax Qj1 QfR QcU Qbj QkW QSO QWy QbRJ QBx QbRK Qch Qai QAP Qyu Qh4 Qc8 Qaa Qbx Qiq Qns QdY QlL Qwj QoR Qdm Qbz QbE Qmn QaX QaM QDm QaF QET QaKA QjL QDn QX0 QfZ QtU Qiz Qmh Qkr QL5 QjG QnZ QxY QkF QdZ QYC Qk5 QQJ QFf Qgp.
Import Q1I Qno.
Import Q3f Q0L QQp Q2Z QOV Q3I Q2f QbH QYT QYE.
Import QBW QbU QwF Qsk Qx3 QbZ Qbk.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import Qto QcY QCo QCp QFH QGK Qju Qyi QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 QbV QGW QIN QzM QxC QdG Qe5 QaJ Qah Qui QqB QaK Qb4 QdM Qbf Qaf QG Qaj Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QhO QbY QbD QbG Q2V Q3o QTt QnO Q36 Qau QZb Q3O QEM QAT Q0k Qby Q4l Q2k QYV QLN QT5 QDA Qzg QLO QaP Qf7 Qs5 Q2l QiJ.
Import QdE QQR QSA QmH QdV Qxb QVr QVA QSJ QVI QSC QAF QBe Qt2 Qi1 Qjo QpS Qd5 QBs Qba QoS Qgq Qqy QzV Qc7 QuG Qzh Q8s QbB Qam Qcv QhU Qwe QlT QjT Qja QcM Qcg Qcx Qrk Qbl Qdb QXM QYX QAw Qh5 Qa8 Qkf QbO Qqn Qce Qb0 QH8 Qrz Qav Qyx QqY QdU Qdr Qaw Qfi QgQ QaO Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import QcZ Q5s Q5Z Qjl Qae QaCn Qad QeP QlC QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY Qa5 QZ Qos QaY QaC QN QT QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import Qb9w Qb9z Q7A Q2j QbAA Qip.
Import QPz QoF Qki.
Import QmH Qae9 QSC QAF QSJ Qkz QBq Qad6 QGE Qgk QkM Qqe QeU QjV.
Import QWw Qd6 QR8.
Import QbCw Qik QbD7 QbCy QEL QbI Qjn QbD6 QbCx QbAN Qhv Qnq QC2 QlJ QEh QVc QbDA Qvd QbDF QbDJ.
Import Qe0 QbDI QqV Q1L.
Import Qyw Qot QhN Qkh Qye QeF QhK Qo3 Qh7 QEr QbDM.
Import QbDN Qjz QbDO.
Import QJb QbHG QbCO QtV Q51.
Import Qad7 QqU QRU QDl QzX QdL QbRL Qfr QbRM Qqm QqY QyR Qfb Qeq QaKv Q2Q Qa7Z.
Import QJw QjU Qio QIT QaL QdE Qacs QnW Qk9 Q0E QGi Qa61 QbY Qi0 QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QNj Qpa QPc QadU QDA QEM QoD.
Import QOq QXM QDm.
Import QNz QmL Qc7 Qmz Qkp QkV QNw Qb4 QbAy QbAx QN8 Qgw.
Import QlO Qo1 QiW Qgp Qkl QpS QaP Qa5 QbD QBs Qka Qcx.
Import Qeg QAn QyC Qdr QkY QaY.
Import QQ1 QwH.
Import Qrl Ql8 Qx5 QET QxW MessageFields.
Import QbDT Qxv QjW Qmv Qs5 Q5J QjA QbDV Qj8 QdG QbBQ QsL QBP Qks Qk5 QaF.
Import QzS QXR QyQ QAT QXf QRY QkJ QbAD QNR QHF Q5S QG1 QdZ QdH QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 Qaqf QHE Qxb Qqn Qt2 Qrk Qby.
Import QOd QV7 Qfa QjN QfQ QwS QiJ Qkk QSf QbO QbDW QbEQ QoB QMi Qj4 Qk1.
Import QR9 Qkx QqJ QwG Qa9a QDf Ql3 QjF QbDL QpP QbDK Qom Qa0 Qqy Qbx QeN QqQ QbEP QXS QbS Qzt.
Import QbET QbES Qil QjI Qbu Qzh Qcg Q3g QcZ QcW QoT Qb5 QIe QVl QkF QYX QJE Qb0 QoS QzT Qh5 QFm Qes Qj2 Qgv QxD QSD QAw QbDP Qgq QbDX QO6 QJ9 Qm9 Qba QbDa Q3W Qwk QaR Qm3 QHL Q45 QTY QbDb QSg Qnu QTR QCq Qcw QnC QEN QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker.
Import Qx7.
Import QdY QbZ QN9 Qpy Qje Qhr QaC.
Import QaU Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui Qa2 QQo Q2w QCp Qa60 Q6l QCo QbV QBW.
Import QbER Qqv Q8y QcJ QbG Qbg Q4s Qd3 Qce Qyj Qa56 QNn Qa55 Qa53 Qat QaE QcS QcB QbM Qqd QP6 Qk7 Qbf.
Import QEe QCF QaER.
Import QbNL QjX Qpi QyZ QRl QbEV QUH QJc QbEW Qkd QWN QbEX QYH QbEY QrR QbEZ Qeb QeW QfU Qgj Qg8 Qjf QCg QdO Qgg QaG QqE Qp5 Qdi QfF Qbm Qfs Qv2 Qly QnK Qfp Qb3 QvB Qfn QiH QAe Qdm Qgh Qbc Q0O QLV Qbe QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C QA4 QbK QlN QaAC Qgl QTw QgH QcQ QzI.
Import QuY Qcp Q3A Q71 Qr1 QjS Qb9 Qoy QnQ QTb QAu QeQ QgT QNG Qaix Qar QaA Qbh Qcs QdA Qaiw QfX QNq QdC Qgr Qkn Qgc Qgn.
Import QQK Qcy Qj5 Qcz Qdu Qjg Qm2 Qii QW5 QcK Qbs Qgs Qai QfD Qha Qg3.
Import QN QT QJ Qaf QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC QaZ QQ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qa9 Qb1 Qc0 Qaq QaI Qfh Ql7 Qbo.
Import Ast HostMemory.
Import Qb21 Qvc Qfc QdC QE0 QbU Qpg QEk QD0 QSl QTw QeQ QbF QbY Qadd Qb9 QVz Qfh Qp2 Qade QjS QHH QAu Qacz QtF Qad0 QuY.
Import Qn5 QnK QfV Qh3 Qcm Qbs Qf6 Qeb Qb1 Qgr QiS QgH Qbq.
Import Qaao Qacw.
Import Qoy QQD Qkn QdA Qcy Qj5 QgN QFI QsV QiQ QZh QAI Qa6 QxH QBY Qb7 Qym QgJ.
Import QTi Q7P Q6x QZC QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw Qaz Q1J QML.
Import QO4 Q9d Q8m Q9i Q9s Q9H QXZ QgB Qaid Qaj7 QCD Ql7 QP2 QoD Qa9 QaA QaW QmI Qas Qa3 QiN Qaif Qaih Qaig Qail Qcp QPA Qaip Q3A Qaj8 Qain Qaim Qm3 Qb9J Qb9K QTb.
Import QcD QaO QaP Qg1 Qfs QdR Qdd Qbf Qc1 Qlj QbN QgO Qai QbE QgM QfZ Qck QlG QmD QmE Qjf Qdy QcQ Qdi QdO QlI Qiw Qjm Qdn Qgj QhS QfU QfF QmC Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ Qd4 QA3 QfS Quo QcK QDH Qip Qbd Qsb QDY QDZ QD8 Qbp Qcf QDy Qe8 QDz Qc9 Qa7 Qdg Qdl QaVg QaYA QqW Qrh QpV Qxj QxM Qjg Qcz QaYB Qii.
Import QQK QNq QajG Qb9L QWq Qxn Q5I QSw Qs4 QPQ Qbh QU2 QXJ.
Import QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QNe QaI QgT QwN Qr1 Qgl QNG QeI Qaiy Qaj1 Qb9M Qb9I Qb9N QnQ QZ9 Qbc QBA Qtq Qfu QxK QAc Qc5 QbJ QaB QHX Q28 Q1U Qfj QvJ QG QacT QaN Qac Qb9P Qb9O QOQ QgG Qqq QOL QbS.
Import Qa2 Qdj QaK Qah Qat QaE QbH QyF QajD Qdk QJe QfX QfR QsC Qbr QbX Qcs Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qae Qv6 QMQ QiU Qfl Qy8 Qrj Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB Qge QdS QoM QcG Qdx Qi3 Qgm QR8 QPS Qes Q1L Qvd QeN QoS QEM QaR Qbo Qad QbI Qjn QCF Qeq Qnj QVc Qh7 Qye Qi2 Qaa QlJ.
Import Qag Qaqf QHE Qaqg QGX Qzq QcW QbEY QbEZ Qkd Qyw Qfa QwS Qqv Qg2 QRg Qcn QFy.
Import Qwt QadH Qxk Q7B Qav Qaj QdK QjC QrB QbCQ Qbe QRn Qa0 Ql8 QpY QbCS QbCR QLg QeF Qe0 QbCV Qwk QbCW Quh QCS Qbu QJ9 Q9N.
Import QBq Qgk Qbt ProtectedGlobal.
Import QbCP QVb QjV Qkx.
Import Qak Qgd QaFW Qx3 FrameIterationWork QbZ Qeh Qdr.
Import QQ5 Qaw QEh QQV Qsk QaC Qyk Qa8t QB2 QeU QbCN QadG QNC QbCO QJb QdN QO6 QbCf QbCg QbCe QbCb QbCd QkJ Qgv Qt2 QEL QoF QMT QtV QBF Qnu QC2 QbCp QEN QyR QN QT QU QcL Q69 QZ QY Qap QQ QGz QnY QbK QdZ Qby Qf9 Qau Qce QbD QaY Qa5 Qih QaG QaF Qj2 Qgq Qh5 Qqy Qrk Qb0 Qqn Qd5 Qd3 Qbb Qa8 Qar3 Q35 Q53 Q5A QJ Qaf Qab Qcx QaL Qbl QhO QcY QPT QbCk QbCl Qo3 QQd.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qjd Qjj Qia QqB QXs Q7H Q8v Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet QbBV.
Import QTY.
Import QbBy QbC0 QbC2 Qh7 QOI QbC1 QbC3 QiC QbC5 QbC6 QbBt QbC7 QlM Qki QiX QkX QhK QbC8 QbC9 QbC4 QyR QDl Qpi QbCA Qmg QhI Qe3 QbCB QbCE Quh QXX QI8 Q35 Q53 QM1 Qe7 Qeq QnC QbCq QbCG QQX Qye QVc QC2 QlJ QbCJ.
Import Qk2 QqS QbBp Qnu Q45 Qi2 QbCr QqK QbCs QbCt QbCu QTy.
Import QzT Qcr.
Import QbA2 QYV Qzg Qf4 QbA5 Q7A QzS QmI QjU QsU QLv QPN Qb9l Qlk QbA6 Q2l.
Import QgU Qi5.
Import QbAC QRV QAT QXR Qpz QEM QDA.
Import Qm3.
Import Qmv QsL QbAF QlO QkT Qvd QbAS QbAR QbAA QPm QeP Ql2 Qg1 QgA Qos Qi6 Qmk QnU QlC.
Import Qnl Qvk Qeo QxB Qph Qy3.
Import QPu QLC QuW.
Import Qx0 QaCj Qef Q6e QRY Q6M Q5Q QaBh QS1 QyQ QSs QRW QSF QSG QyO QLR Qs6 QPK QgZ QSp Qx4 QTa QSH QTI Ql5 QKb QTB QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG QIE QjQ QWT QWU QUi QXl QXx QXu.
Import QX7 QXm QX4 QabV QYN Q3G Qabb Qabf Qabc Qip Qdk QbEY QbEZ QadD QadE QadF QaAB Q51 Qar0 Qt2 Qgq Qrk QbBx QbBd Q7B QrB QaMk.
Import QbDa QbCU Qgv QkJ Q9N QUJ QCS Qwk QbO QHL QuX Qxk QdD QhQ QMT QEL QWe Qei QoF Qb4D Qka Qo3 Qb4E QO6 QPS QoS QOd QG1 Qkk QWw Q2P Qb7b QbEx QP3.
Import Q2q QaZZ Qcw.
Import QLN QT5 QjA QjW QaqU.
Import QbEz QbBQ QfQ Qs5 QbDT QSf QiJ Qj8 QV7 QwS Qes Qb0 Qh4 QkD QFm QXS QeN Qzt Q3e Qgs QfD Qha Qg3.
Import QeK Qem.
Import Qhj QfY Qhl Qg0 Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj Qhp Qgz QbT QhY QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qff QeS Qev Qf0 Qgr QiS QFI QsV QiQ.
Import Q8K QZD Q8l Q1J QXZ QwN QXJ QU2 Q9d Q8m Q9i Q9s Q9H QpL QBX Qmt QiO Qom QqV QeY Qyj Qks Qrl QB6 Qk5 QkU Qth QuB QC3 QDj QCz Qqi QtM QEK QDQ QCL QDI QDE QF3 QBt QGY QHk QmH QHc QBP QHd.
Import QYF Qadt QajN QajS QVu QajW Q8L.
Import Q8w QajJ.
Import QadZ QaMj Qada.
Import QEB Q2z Q5g Qads Q8g Qajc QiA Qajs Qajb.
Import QbF4 QAU.
Import QZ9.
Import Qrg QbF5 QbGl QbES QbGm QbGn QbGq QbGr QbGs QbGj Qpa QbGt QbGx QbH0 Qaja QbGa QbH5 QuJ Qjo QkF QbH6 QbH7 QGF.
Import QbH8 QbH9 Qpy Qcg Qje QbHL.
Import QGf QbEw QbEy.
Import QWv.
Import QNG QgT QbEa QPQ QxJ Qgd QEh.
Import QVH QbEu.
Import QakM QbEv QnW Q1y Qqv Qkd QIl QHQ Qb9e QO7 Qqf Qfq QakV QoR Qwj QoT Qfa Qyh QSw QTw.
Import Qadb QC1 Qadl Qadm Qadc Qadn QO4 QPA QgB QG6 QV6 Qr1 QeI QajY QajZ Qmf QTb QWV QFy Qj2 Qd3 QbK Qh5 Qqy.
Import Qou QCw Qkt QVz QD0 QSl Qacr QaxZ QDL Qt6 QaxY QEX QCX QHZ Qawh QIm Qb0B QaxR Qax5.
Import Q0w QaMT QdT QfZ QrR QbHM QKJ QbNM Qjh Ql9 Qkh Qow Qa9M Qss Qix.
Import Qxe QxU QaCz QaCx QaDH QaDK Qxw QaDJ QaDG QbH Qik Qyv Qqj QkK QvU QlQ Qa3K Qkp.
Import QacN QDU.
Import QacO QE0.
Import ReachReturning QXY.
Import Qrb QVD Qsi QkC Qado Qhy QadY QOP Qe0.
Import QjF QhN QnT QQR QQQ.
Import QVG Qgy Qv3 QwF.
Import ReachKey QHu QK6 QE1 QEk QbU.
Import Qqs Qvr QqO Qvi QeM Qi3 QfR Qya QzH Qpc QBd QaCv QyF QaMn QaMq QGn.
Import QaMr Qgk QxF Qxd QeU QaMU QeD Qf1 QP7 QjI Qk7.
Import Qxa QbM QbRP QRZ QpY QAs.
Import QCD QaAl Qacq QZW QAJ.
Import QbRQ QEs QbRO QbRN Qil QpP Qpg Qbx Qa1 QCT Q9c QeF QkA.
Import QbBX QbBa QbBb QbBZ QdY QlL Qcv.
Import Q3W Qmp QbBl Qwo QayX QCC.
Import Quz QbRV QbRU QtP BBCall QbRS QbRR QbRW QbBc QbBz QbBu QbBs QbBo Q93 QbBr QbBY Qmh.
Import QcC9.
Import Qfk Qdq QdJ Qck Qbi Qf3 QfC QaZ Qfy Qf2 QeG QcU QeB Qd4 Qdn Qc6 Qdl QcE QfB QeL Qft Qf8 QdS Qgb QeC Qhb Qgm Qg6 QgW Qge Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qd9 QhM QbW QfA.
Import Q6r Q59.
Import Qac2.
Import QcS Ql8.
Import Qauy Qav2 Qfc QtD Qr7 Q6H Qaz2 QazI QazJ QazK Qi7 QanC QcF Qci Qgx.
Import Q6L Qwr QQC Qabp QxS QbN Qe6.
Import Qyp QvW.
Import Qahn Qii Qrh QWJ Qac6 QCe Qac1.
Import Qgl Qad3 Q6X.
Import QCP QacA QaiY QaiX QwR QacC QaiZ Qaia Qaib Qaic QacX QacW QacZ Qacb QaiP QE9 Qaap.
Import Qkn QfX Qco Qgc Qgn Qcz Qj5.
Import QfU Qgj Qg8 Qjf QCg QdO Qp5 QfF Qfs Qv2 QvB QAe QLV Q8C.
Import QI7 QQD QacJ.
Import Q7P Q6x QacU.
Import QgH QnK.
Import QOW Qa6 QML QgJ QacB Q5P QacE QacG QZ8 Qmn QVy QgO QjL Qc8 QL5 QgM QdR QV3 Qjw Qjm QWd QiT Qvg QmJ QyE Qfw QXk Qrn QvC.
Import QXd Q5z QnZ FrameIterationWork.
Import Q4Q QSW QPP QTo QTu Q2d Qfv.
Import QaY QgG QPk Qpm QdI Qabx Qih QeW QqE Qly Q68 Qac7 Qac9 Qsk Qx3 QbZ QaJ Qeh Qbk Qat QG3 QiD QcZ Qto Qba QFH QGK Qju Qyi QGD QGh Qf9 Qf5 Qd2 Qi1 QGW QIN QxC Qq5.
Import Qct Qw2 QD5 QnJ QJm QNd.
Import QoM.
Import Quf.
Import QNJ QNZ.
Import QacD.
Import Qdi Qfl QfE Qcn QaS Qb0N Qb0P Q6s QB1 QKN Q9b Quw.
Import QaiG QZh Qac5 QacH QTi Q8k QZC Qajx Qacc Qacd QaiQ QacY QacI QaiT Qb0O Q6c QacV QaiR QaiU Qace Q8M QcCB QcCA.
Import QjG Qch.
Import Q85 Q5C.
Import Qbz.
Import QdQ.
Import Qb2.
Import Qb7.
Import QLW Qof QpV Qp3 QGu Qbm Qvb QxH QgN Qym QK5 QOD QPv QA4 Q70 Q6W.
Import QCB.
Import QaNb Qb0R Qsh QZG.
Import Qc2.
Import QBY QGa.
Import QjR.
Import QIZ Qib QKB QNN.
Import Qa7.
Import Qc9 Qdw Qdp Qex QiH.
Import Qb0Y Qb0X.
Import Qcl QdM QcP QgP QaT Qc5 QcH QcV QlW QbL Qld Qll Qcs Qb0b Qb0c QcC7.
Import QbRX Qi8 QbPm QiZ Qfe Qb0W Qo9 QJ6 QvS QHr Qc0 QP9 Qb33 QYi.
Import QbPn.
Import QbPq QbPs Qej QcCE QbIA QbLX Q6f Quk QbPr QbPp Qac3 Q52 QiI QgQ.
Import Qul Qk3 Qwm.
Import QcCG QcCF Q9h Qd5 QaqV Qacn QdH Q0c QbAM QX5 Qak7 QdF QZp QKd QaEr Qacm QWG QaA5 Q89 QaA3 QaG QhO QjO Qmy QaA9 Q1p.
Import QQv Qbv QwY Qzv QbG QjC QaEu Qjx QaMv Qabw QUh QXw QaEw QaEx QaEy QaEv QaF3 Qno QaF6 QaAa Qa5t QdA QacK QNF QSV QAl QPW QaYU QacL Qcf QAI Qw3 QVF QCb QgE Qo1 Qcx QiW Qkl Qqn Qk1 QaiS QVN QV2 Qc7 Qsc QkV QmL QNz Qn4 QoH QMs QOq QaE.
Import QhF Qb60 Qb9f Qad5 QFY Qce QFu QdZ Qb0Q Qayq QdE Qgp QnO Qgw QV1 QdG Qde Qui QbV QaAG QW1 QUR Qe5 QaAH Qacj QaRL Qaci Qj4 Qack QadX QkI QzM QcC8 Qxy QdV Qh8 Qbt QA0.
Import Qb3C Qwu Qn3 QyM QqG QQB Qcc QbX QJh QPb QtA QbY Qbl Qav QoD QBZ QcN QiL QIG QbJl Qic QgF Qe2 QdL Qky Qbo QXv QD9 Qg2 Qabv Qeg Qb4 Qdj QaK Qe9 Qaj Qai Qcb Qb3H QbJt QEF QbJs QbJv Qb3R QdX QgK Qcy QDD Qaz QTE QbJw QacF QQN QHU Qi0 QrE QBc QJs QJx QbJx QYQ QbKD QbI0 QbK4 QbK6 QbK2 QacP QQ7 QLF QbJz QbJy QbK1 QLi Qt4 Qb3I.
Import QYO Qbu QdN QOv QgI QcD QcR.
Import QA7 Qcm Qbs QaW QcK QaQ Qbd QwT Qb1 QoX Qig Qfd Qk4.
Import QawD QawF Qaw9 QWo QU3 QfJ QaEo Qaw8 QfS QbHh QawI QbHj QwG Qkx Qjz QtK QVw QbHi QqJ QbI4 Qbf Qbe QbI7 QbI8 QaV QO0 QbNw QbS QazO.
Import Qdm QaX Qa8 Qa5 Qfn Qau Qhi Qnh QoL QoV QmT Qdg Qhm Qe8 QrL Qdu QFn QFU QqR QbD Qao Qak Qfb Qbn Qda.
Import Qgg Qyd Q0O QMS Qeb QbC QbE QaNd Q5O ProtectedGlobal Qa2.
Import Qbj QbB Qbr QcY QzP Qga QMr Qaad QAH Qxj QaA8 QVq QaO Qbw QaL QjM QFj QaF QA9 QbPt QcCC QFL QuT QC0 Qkr QiV Qmi QOe QCM QbKp QbIe QbIf Q18 QbKE QHb Q9n QbIZ Qbg.
Import QpQ SiteTracker.
Import QbKG QcCH QbIY Qbb Q6O Q7g Qar QcCI QcCK QbKF QM3 QCc Qdc QGM QaU Qnm Q0h Qah QQW Qnq QaB Qhv Qlx QjS QbJ5 QOR QBg QxL QazQ QO9 Qxm QzO Qsq QkZ QaD Qbq QiN Qb5 Qby Qap QbA QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QZ QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qa9 Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI QbP QawE Qw5 QaR QaA QC7 Q21 QbF QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas QaI Ql7 Qa3 Qatq Qh3 Qcj Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca Qcq QeR Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qjs QaD QgU Qm0 Qj7 QC7 QQr Ql7.
Import Qn0 Qb7C Qb7B Qay9 QBG Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb Qd4.
Import QbIf QbId QbKF Q7g QbIe QbIc QO0 QvB QqE Qly Qh0 Qb8P Qiw Q3G QWM Qb9 QR6.
Import Qfh Qc0 QbKH QjH.
Import Q63 QbKf QbMD Qky QhF QbKa QbMI QbMJ QbMH QbNw QazO QcCJ QcCM QbMO QHG Q1u QcCK.
Import QcCO Q0u QcCN.
Import Qb5 Qby Qb3C QOv Qn1 QeJ Qic QfJ Qga QBc QVq Qb3E QcR QdT Qb0I QbP Qg2 QJs QJx Qt4 Qb3F Qb3G Qb3H Qb3J QiI QbF Qhm QaN QbEL.
Import Qmw ProtectedGlobal Qbr Qbp Qyk QjF.
Import Qa2 QaeX QHU QsU QMh Qbb Qpm QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak Qwa Qbm QgM QgA QVa Qdq QUA QWf.
Import QarN QuP QYs QzZ QSu QSe QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QdW QbKE Qcj QbME QbKb Qd8 QaA Qbd QcK Qa9 QaI Qbq QaW Qd6 Qbh QaR QYR QRu QqS QiK QRh Qem QnK Qgh Qme QcE Q79 Q8U QHX Qb3 QfV Q8t Q4Z Q8V QaNl Qlh QdO QcQ Qfp Qdi QaH.
Import Qh3 Qk2 QaQ QcC.
Import QbMG QbMF QM3 QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe QmI Q2B Qav QbI6 QbI9 QCc QbI8 QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3 QbIW QbIX QbIY Q9n QbIZ QcD QgI Qac Qbg QbIa QqG QrE QCM Qag Qcc Qdy QbU Q1p QbIb QIw Qcp QQW Qdc Q9E QbIz QbJ0 QbJ1 QbJ7 QbJc QbJV QbJW QbJY Qfl QbJa Qay QdA Qfu QbI QaZ Qbw Qb14 QahH QaX QayM Qb1A QSY QFk QbC Qcl QaT QAA QcV QFD QaKi QayJ Qb1D QFG Qb1F Qb1G Qmg Qb1H Qb1I Qb1B Qb1C QbJd QbJe Qb1J QGb QFK Qb1E QdK QjC QdR QayI QCl QyG Qnq Qo3 Qkx QwG.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qci QU QY.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18 Qj1 Qqs QG QcU Qan Qaj Qkc Qcd Qmd QfE QdN QhC QpQ Qah QaU Qbn QbJR QbJS QbJ8 QbJ9 QAL Qbt QbJg QbJf QbJT QbJU.
Import QbJJ QyG QbJN QbJQ QbJM QPU QbJF QbJH QbEI QbDx QbDw QbEF QQW Qhv Qcp Q0h Qoy Qip Qlx Ql7 Qfh Qb73 Qbq QaH Qax9 Qnm Qbj QhC.
Import QbT Qa7 Qbv Qc1 QbJa QbI3 QVw QM3 QbKf QbKe QCc QbJ0 QtK QEy QgJ QaD QeH Qav Qaz Qb7 QcG Qa6 Qar QbKk Qyl QjC Qdl QeL QbC QaJ.
Import Qor Qalg QcA Qeq SiteTracker Qd0.
Import QO0 QtI QbIx QpQ QbIy QaC QUS Qqo QtW QbE QbI8 QbJ3 Qcl QaT QHG QbJ2 Qnq QbMI QbJ4 QIw QWM QR6 QaI QaA QaW QaQ Qcm Qbs QbF QbML QcO QcE Qc9 QdK Qbi Qts QbMN QbMK QbJR Q9E QRP Qci QRh Qb5 Qby QjH QGM QbQ Qas Qdc Qa3 Qdy Qf6 QbMG Qbh Qt4 Qjn QbP Q2B QdI QaN Qyk Qds Qir QfN Qhm QaO QayL QjF QaB QbI QiY Qb3 QbiS QbEL Q18 QbKa QbKP QbMJ QcCP QcCQ QbIc QRu QaEv Qc6 QvB QaMq Qa4 Qbf QaMn Qvu QaMu Qi0 QaMo QaYR QacR QacQ QacP QacS QeD Qqq Qbm QgG QHU Qau Qa5t QaAa QaEx Qkx QwG QqJ Qaw QQ QdN QaR Qic QfJ Qaq Qn1 QeJ QfG QbA Qa9 QZ QbX Qab Qaj QQ7 QrE Q9l Qbe Qac QOv Qbg Qb3h QxK Qb0I Qam Qcy Qbn Qgg Qyd Qb3i QjM Qq5 Qct Qw2 Qbu QaU QJ Qaf Qao Qag Qcc QaP QdG Qfb QN QU Qiy Qah QcD QT.
Import ProtectedGlobal.
Import Qa0 QcZ Qap QaY QaL QY QcCR QTE QbMM QdT Qa2 Qco QpD QbL Qmd QfE Qfl Qc4 QaS Qdx QaM QG Qvi Qi3 QfR QdA Qcs Qax QcR QaV Qaa Qad Qae QbMO Q1u.
Import HostMemory.
Import QbCL QbCK QbCI Qba Qcg Qrv Qot Qfb QqX QbCM Qbn QdZ QRK Qtl QIY Qa0 QaO QaG Qgy QfN QaC QbJ QaY Qdr QcJ QaB Qa8e QFV Qir Qsw Qa8f Qpm QoM QcX QQJ Qa5n Qa5m Qa2 Qy2 Qak QaL.
Import Qa8g QsK QCl QFM Qua QPU Qhi QdI.
Import QbCN QRn Qfu QdA QbI QlM Qsr QGj Qeq QbCH.
Import Qhv.
Import QbH QnL Qgk Qei Qd3 QVc QJb QyR Qnj Qj2 Qb0 Qh7 QbK Qye QeF Qi2 QEh QC2 QlJ Qgl Qaid Qr1 Qa9a QuX.
Import Qb3K QiG QbKQ QbMH QL8.
Import QWY QbJq Qic QfJ QfG QcCT QcCS QbJr Qoy QbKf Qn0 QSn Qk4 QjH QR6 QCc QM3 Qjn QaR QKb Qfh Qs1 QaZu QaZg QIE QaI Qo0 Qcp QCD Ql7 QXt QaJq Qabi QCw Qkt Qbh QcCU QeQ Qb5 Qby QiK Q2P QiI Qap.
Import QFl QsG QsO Qdh Qez Qfd Qog QbA Qa9 Qbq QcK Qbs QaQ Qcm Qdc Qas Qaq Qaz Qar Qb1 QaH Qac Qjs QdW QauC Qhz QbP Qig Qtx QPO QgF QmQ Qa3 QHm Qau5 Qob Qvj QavE Q0O QLV Qvb QFo QnK Qb3 Q2O QTe Qb2L QcQ Qb2V Qb2U Qb2T Qf6 QnQ Qcj Qd4 QaW Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC.
Import QoX Qbm QbKb QRh Qd8 QNT Qb9 QbMF QbME QbMN QbMG QbHM Q3A Qaie Qk2 QYR QcCV QbHO Q71 QgJ QcCW QcCX Qeb QXZ QdK Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc Qb3h QxK Qo3 QyG Qco QbKd Qsa Qbb.
Import QDJ QPw QAm ProtectedGlobal Qe6.
Import QbJb QbJa Qnm Q0h Qay Qfw.
Import QbJ9 QbJg QbI4 QVw Q18 SiteTracker QtK QbI8.
Import QvC QEo Qcd QgO QDr QagU Qkj Qkc QdJ QmO QJy QED QagV QahF.
Import QbMM QHU QxM Qxj Qp3 QqW Qrh Qfy Qm2 Qjg Qj5 QbMO QQK QbMP Qvi QwQ Qqs Q4g Qzk QeA QfH QaZ QqJ QwG.
Import Qi0 QiV QaYU Qga QZ Qzv Qb4 QrE QaEx Qkx.
Import QbC QaT Qcl Qbr QsC Qaw QU Qbi QbN QbHk Qagg QDw QDq QbG Qew Q3z QvE Qa4 QaeL QyF QEf Qcf.
Import QbJh Qkp QV2 Qc7 Qss Qdj Qi3 Qix QkV QVN Qno QaF3 Qe2 QbI0 QTE QbI1 QzG QC9 QyE Qc4 Qdx.
Import Qc1 Qeu Qcw QgI QcD Qbe QbX QdN Qbu Qah Qbt QjO QjC QaCw Qsc Qbd QgP QbB QaEp QaEt QBc QY QcG Qbv QaK QaYR QUh QeL Qa7 Qii Quf QQv QwY Qdm QeK QAe QlU QOh Qb8 QcF Qne Qcn QaM QaS QfB QT Qbj Qab Qan QdD QaWw QCP QaEu QbE QfY QaN QaYV Qax Qb3P Qya Qcy Qag QaMn Qvr Qav Qaj QaP QQ QQ7 Qcz Qai Qaqa Qaf QfZ Qao QJ Qaa QN Qae QaU QG Qam Qgc QaYX Qaqb Qad Qgn QbJi QZ9 QaMo QaMu Qvu Qau QbJj.
Import Qap QcCY Qvu QbJk QbMQ Q1W QWY Qb3m QSn QdB QaA QbF Qar QvC Qa9 QaQ Qbd QaW QZ Qaq QaH Qb3I Qyd Qiw Qcl QwY Qde QdG Q4h QiO.
Import QcCW Qb3n Qc6 Qgg.
Import Qb3R Qcy QdN Qbu Qbe QcD Qac Qbn QaU QgI QQ QG Qaf Qab Qbo Qae QcN QaR QbP QU QN QT Qaw QTE Qb3h QxK QHU QdT Qa2 ProtectedGlobal QwG QcR.
Import QcCa QcCZ QcCb Q9l QOv QbKl Q8a Qad QA2 Qak Qbj Qpb QaY Qv9 Qax QBd QAL QJ Qaa Qao Qdu Qag QY QaO Qbt Qam QbI QbX QcCc QcCd Q1u QCF Qhv Qah QaC Qa0 Qqo Qjn QaV Qnq.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QcCe QcCh QwG QbMH QbHs QcCc Qam Qnq.
Import Qc6 Qgg Qp5 QfU Qdy QfF Qly Qdi QqE QYM QBM Qax Q0h QjO Qde Qah QbX QaU QcCi QcCW QnQ QvB QiK QcCU QtK QQd Qo3 Qaby.
Import SiteTracker.
Import Qn1 QeJ QfG QcCK QbMG QRu Q9n Q1u QcCJ QbIy QbC QcCj QbIZ QbIY QOv QaV.
Import QbiS QN4 QBK Qjr QRo Qbg Qbf.
Import QbU QQo Qbt ProtectedGlobal Qa2 Qak.
Import QOx Qbm QhF QZD Qpm Qbb QDx QaH QaL QaZ QfH QeA Q4g Qcd Qzk QsK QaP Qb07 Qas Qa3 Qbh Qcp QeQ Qby Qql QbP QbiT Q6C Qjn QG QT QN QJ Qaf Qaa QQ Qap QkA QbLD QHM QcA QbJ Qay Qyk Qew Q7R Q5u Q6B QbLF Qbo Qac QY Qpj QU Qab Qad Qae QZ QbLE.
Import Parameters.
Import QgN QAI QcCk QbLG QfZ QcCb QcCa QiG Qb2y QcN Qb30 QDp QTJ QZX Qb3p QWY QiL Qb3q QFQ QFt Qtn QdB QZi Qew QCI QWn Qbo QbKz Qb4J QaxY Qb8S QcCS QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qbh Qbq QauB Qxz Q1i Qab Qd6 Qn0 QfG QRu Qb37 Qb36 Ql7 Qb3L QbJp QSn Qoy QcCU QcCl QbJq QnQ QcCW QcCV QaZX QcCm QcCi QQ QaH QcQ QYq Qaf QfI QT QN QGA Qbc QU QY QJ QG Qaa QxG Qds Qbu Qac QaO Qay QaZY Qbm QcJ QKN QaN QaX Qsb QaD QZ QaL QlJ QA1 QtH QaC Qfc QgA Qpm Qaah Qae Qi6 QdI Qaae.
Import QgU Qaai QbB Qaaj Qda Qdz QiI Qb8R QeQ Qcp QI9 Qi5 QbKy QZJ QKZ.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt.
Import Qb3n QdN QgI QcCZ Q9l QOv QaV.
Import list rich_list.
Import QxP QiF QbB QBd QwQ QqK QcCa QcCb QcCZ QcCd.
Import Qnq QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbEC QbKs QbKv QjO Q0h QbLH QHM Q6C Qao Q1p QtK Q9h Quf Qo2 QbE0 QGj Qax Qan QG Qbj Qkc Qcd Qav Qgu Qqs Qj1 Qix Qcw Qai Qau QbE QcG QfR QbLI QbEB Q19 QaB QT QU QZ QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qam Qay QbX Qad QN Qait Qa2 QbI QaO QcCp Qbo QbKw QcCo.
Import QcCq QcCr QcCn Q9n QcCj Qd0 QcCJ QbIy Qci QcCs QcCt QcCf QcCg QcCh.
Import FunctionalExtensionality PropExtensionality.
Import QcCf.
Import QbPl QbPk QaEz Qdj Q85 Qb0R Qic QbG Qfe Qw3 Q2q QvS QjL QAl QdL Qe9 QV1 QiW QbD QcH QCb QaK QlW QdG Qap Qgp QEH QxR QlU QdD QbPr Qe2 Qj5 QaY9 Qdw Qgz Qex QaNl Qsh QaZH QaZK Qak Qbb QXq QXr Q20 Qfu QF1 QnO QMh QaO0 QaO3 QaC Qa0 QaZ9 QaS4 Qru Q4Z QNh QaZA QaZD QaYc QaYf QaNT QaYP QaYG QaZG Qdm QHX Q1U QLV QeK QaYC QiH QiT QaYF Qk2 Qf0 Q3e QcCu QM3.
Import QbKj Qts QeL Qc9 Qc4 Qdx QbBm QbBn.
Import QfC QaS QbE QaZI QAR Qbv Qc1 Qda Qay QbKl Qdz QcN QbLH QbKv QbF QZi QjH QL8 QiG Qb8R QdB QaI QEy QgK QbMO.
Import Qul QcCF.
Import QcCI QWn QcQ Qd4 Qbo QcCN QA9 QiZ QcCC QcCO Q0u QcCv.
Import QcCz QcE1 QcD8 Q2a QcCy QcE2 QcE3 QZK.
Import QFl QFo QsG QsO Qd8 Qdh Qfd Qog Qgn Qgc Qcz QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz QaH Qcy QaP QHm Q3B Q6d Qvh QSY Q4j QdK Q4y Qbg Qb3.
Import Q4k QpH Q6z Q5i Qml Qtx ProtectedGlobal Qa2 QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QwB QaG QmO QF5 Qkg QcP Q7u Q7v QpT Qd7 Q7Q QYj Q61 Q3D Q7D Q5D QW5 Qfc Q8x QOL QbI.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB.
Import Qb2c Q9D QuU Qb2f Qkh QXD QcE4 QcEO Q8J QTe QeH Qa7 QN3 Qb2N QcER QcES Qw1 QBT QBL Qff Qb2 Qlo Qb28 Qb29 Qb1z Qb2G Qb2g QRc QcET.
Import QPO QaD QcEU QoY QcEV QcEW QcEY QaR.
Import QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq Qav Qbj QcA Qdp Qq9 Qmr QvV QD3 Qon QeC Qac QGR QTk QGG QP8 QjF Qbm Qaw QZA Qc5 QbN QL7 QbJ QaB.
Import QcEQ.
Import Qb2R QcEg QcEh Qb2T QcEr Qb2W QcED QcEa QcEZ QRk Q3C QtD QgN Qb1 Qar Qez Qan Qae Qdq Qbr QbP QU Qaj Qaf QeE QP9 QFg Qjn Qb2u Qad Qtn QgF Qc0 QaA Qmi QY QM4 QHr QFE QcEs QcEt QcEu QcEv QiK QiB Qca Qcq QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qaa QG Qb62 QoO QWI QaV QWS Qa1 QaM Qag QJP QVE QaX QbC Qmw Qbp QaT QLG Qb1L Q8h Qcf QeD Qao QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import Qak Qml QaY Qau QkR QPL QwB Qbw QWI QVE QGR Qa1 QbC QMX Qw1 QiB QTk QcEw QcEx Qb2f QbXD QcEK QcEy QcED QcFS Qax Qkh QcFU QcFV QcFA QcFf QcFg QcFX QoI QoZ Qjn QYj QPO QcFP QcFO Q8J QTe QeH QjR QcF8.
Import QcFQ Qay Qda QcEa QcEZ.
Import Qb2u QcFN QJP Qmw QbX6 QcFT QcFk QcFm QcFl.
Import QcEW QcG0 QcFj QcFi QcG1 QcG2 Q7d QeR Qahn QqW Qp3 QGu Qa7 Qane Qu7 Qbp.
Import Qbz QbXE Qb2M Qd9 Qag Qah QRv QcD QaB Qgi Q7Z Qgz Qb2 QeC QSS QaX Qqt QoO Qxt QMu QTZ Q6u QcG3 QcG4 QIL.
Import Qlg Qany Qb1N QBL QZ QdX Qb1M Qb1f QF5 QJy QmO Qff Qb1h Qb1m Qb1l Qf7 Qfx Qb1n Q3N Qlo Qa9 QaQ QbA Qd4 Qbd Qdw Qex Qac Qdp QaYG Qru QPH QaV Qmr Qb0g QP8 Qon QaZJ Qhc Qd7 Qsh Qca Qcq QY QXD Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QaP QPb Qwu QQN QD6 QcH2 QcH3 Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QzP Qaw4 QcFe QdJ QSx QHr QRx QJp QfA QpE QcFw QcFy QcFz QcFh QGe QbXI QSM QpT Qa4 QbXC QRc QcFR QcFB QcFW Q3D Qb61 Qc2 QcE4 QJ Qaf QG QU QN QT Qcb QQ Qab Qaa Qaj Qav QFg QN3 QaN Qkg Qgo Qaz QgJ Qaq Qob Q0N Qsv QbXF Qao Qad Qae QnD Qam Qai Qan QaF QbW QbXB QcFv Qb7 QaD Qb1 QaM QPI QbXH QcP Qbi QbT QaT Q5D QcEV QgF Qas QFl Qcj QoY.
Import List.
Import QpE Qmw QMX Qca QJP QTk QiB QJp Qdw Qff Qb2 QfA QgF Q7d Qxt QuR QP8 QjR Qc2 QD3 Qmr QwI Qlg Qda Qw1 Qbp Qay Qbm QeC Qaux Qez Qar QtD QaA Qc0 Qeb QnK Qac QaH QavA Qcy QiQ QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaP QFo QDa QbA Qcm Qbq QaW Qbd Qfh Qa3 Qdc Qgg Qf0 Qcq Qoy QaQ Qak Qbs Qa9 Qas Qaz Qfp Qh3 Qaq Qb3 QFl QbIl Qc6 QaI Qb1 QcFR QSM QcFx Qb61 Qlo QoY QcFy QcEa QcEZ QRx QcHA QnD QU Qvh QSq QN3 Qkg QaN QaX Qd9 QCH QqZ QbWt QhQ Qau QaXP QbX6 Qg5 QN QT QY Q6m QZ QPL QpH QcFT Q7X Q7M Q1S QcFU QbXC QcFM QbX4 QbX5 Q1c Q0N QFg QbWu QbXB QOb QGs QbWw QbXA QcFV Qcw Qax Qa4 QPI QcFK Qc5 Qix QfR Qbc Qaf Qad QcFg QcFe QcFX QRk Qjn Qaw4 QoZ Qbt QcFj QcFh QcFi.
Import QcHC Qb7 QaB QbXI QbWe Qgo Qag Qbz Qav QJi QGe QbWl Qan Qaj QaM Qa7 QaD QbXG QQ Qab Qai QJ Qqt Qaa QG Qbv Qae Qam QoO QIL QcFw QbW QcHB Q4F.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Opaque guestAst Yh.
 
Theorem Yhs4 input ctxt s0 k first en m e u lower bs pl rows n bo arr ws array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yey6 start(lower+1) ->Yhs1 start(lower+1) ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall x z r,reached QG.entry_call start Yai x ->evaluate(Yai,x)=(Some(panSem.Return r),z) ->lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->caller_path YDl Yno u Yeb e ->lower<=clock u ->Yo u array ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->YjT en bs bo ->Yhog u array.
Proof.
intros D start guard U P Ret KW Init Prior Input At Fresh Path Au Time Hp Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(ToM:reached Yai en(Ydg false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as ToE.
pose proof(Yn _ _ _ _ _ _ ToE(cut_path_reaches _ _ _ _ _ Au))as ToU.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Au))as Tu.
destruct(Yhrz input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Prior Input At Fresh Path ltac:(lia)Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows)as(_&_&be&he&Ke&_&Before&He&HeCap&Loc).
destruct(Ycp _ _ _ U P)as(Up&Spair).
destruct(Yhs3 input ctxt s0 k(lower+1)en D Up Spair Ret KW At
ltac:(pose proof(Yhoj _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia))as(env&output0&ben&Word0&BenLo&BenHi&_&Names).
destruct(Names _ _ ToU)as(En&Out&_);destruct(Loc _ _ ToU)as(En0&Out0&_).
rewrite En0 in En;injection En as<-;rewrite Out0 in Out;injection Out as<-.
set(a:=(be+n2w 32)%w)in*.
pose proof(YgQi start e u a he M(Yn _ _ _ _ _ _ At ToE)Au He Before HeCap)as Ku.
destruct(YdKO _ _ start u lower address_allocation_after_record M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ At ToU)Time)as(output&top&BoU&Htop&_&Limit).
destruct(Loc _ _ ToU)as(BeU&Output&_);rewrite Output in BoU;injection BoU as<-.
unfold Yo in Hp;rewrite Hp in Htop;injection Htop as<-.
exists be,ben;split;[exact BeU|split;[change(memory u a=Word ben);rewrite Ku,Ke;exact Word0|split;[exact BenLo|lia]]].
Qed.
Theorem Yhs5 input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
let inv:=YkJ bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yey6 start(lower+1) ->Yhs1 start(lower+1) ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
(forall pre,reached QG.entry_call start Yai pre ->lower+1<=clock pre ->inv pre ->YjT pre bs bo) ->forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e.
Proof.
intros D start guard inv U P RetAt KW Init Body Input Mf Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr Code EnvRows
pre mid e a mv At Ipre Fresh Path TimeE Msg MsgMid TimeA Ha Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tf.
destruct(Yhol input ctxt s0 k first pre mid e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path TimeE Mf Seed Low Sponge BsBo BoArr Code)as(Gap&RowsE&Kept&RecipientSeed&tx&ts&Name&Ne&H&Ts&Keep&Keys&Band).
split;[|exact RecipientSeed].
assert(Mid:reached QG.entry_call start(Ydg false)mid)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(EnvRows pre At ltac:(pose proof(Yhoj _ _ Fresh);lia)Ipre)as GapPre.
refine(Yhoi input ctxt s0 k pre e a lower tx ts mv D U P Input At ltac:(lia)Name H(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path))Ne Keys Band Keep Msg TimeA Ha Limit _).
intros u array Ou Hp.
destruct(YwK _ _ _ _ _ _ _ Msg(proj1 lr_checks))as(other&Early&Tail).
pose proof(YY6 _ _ other u _ _ Early Ou)as ->.
exact(Yhs4 input ctxt s0 k first pre mid e u lower bs pl rows n bo arr ws array
D U P RetAt KW Init Body Input At Fresh Path Ou
ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia)Hp Mf Seed Low Sponge Bs88 BeforeKey KeyBound BoArr GapPre).
Qed.
End QcHD.
Module QcHE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QjS QT QZ Qanx Q15 Qcm QgT QQ Qai Qc2 QJ Qbh QN QG QaQ QdQ QjR Qae QaW QeQ Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yi guestFn_get_code).
Theorem Yhs6 {F}(start s t:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->evaluate(Qc2.fresh_tx_call,s)=(None,t) ->
(forall bs h,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yo s h ->sourceBase<=w2n bs/\w2n bs+80<=w2n h/\YcG s bs) ->Yax t.
Proof.
intros M B At U P Time Run Prior bs tx BG TG.
destruct(YtW start s t lower M B At U P Time Run)as(base&H&Ts&G&Dom&Byte&Mem).
rewrite TG in Ts;injection Ts as<-;rewrite G in BG.
destruct(Prior bs tx BG H)as(Low&Above&h&r&Hr& (D&Cell) &R&W).
unfold Yo in Hr;rewrite H in Hr;injection Hr as<-.
destruct(YNM start s t M B At Run)as(owner&stop&_&Floor&Tx&Ptr&A&Cap&Rows).
rewrite TG in Tx;injection Tx as<-.
destruct(YeYN start s t M B At Run)as(owner&Tx&Fl).
rewrite TG in Tx;injection Tx as<-.
split;[exact Fl|split].
- intros spec I.
destruct(Ydv3 t tx(Yab tx(n2w 72))stop stop tx_rows spec ltac:(lia)
(N.le_refl _) (tx_row_compatible _ I)I Rows)as(q&Sq&Tq&_).
exists stop,q;exact(conj Ptr(conj(proj2 Sq)Tq)).
- exists stop,r;split;[exact Ptr|split;[split;[now rewrite Dom|]|split;[|exact W]]].
+unfold sourceBase in Low;unfold Yj in*;rewrite Mem;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
+apply(YqF t tx stop r ltac:(lia));apply(Yeq s t tx r R Dom Byte).
intros b len x Seg[L End];pose proof(proj1 R)as(Base&Width&Str&Contents).
destruct(Ycw s tx _ _ _ _ Contents Base Str b len Seg)as(Lb&_&Roof).
apply Mem;lia.
Qed.
End QcHE.
Module QcHF.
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
Import Qb1 QPO Qar Qkg QY Qca QFg QpT Qan QcHE QaM QgT QaN QQ Qai QnD Qc2 QJ QXD QN QG Qae Qam QiB Qcu.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Import alignment.
Definition Y4R(start pre m e first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws(cells:word 64->Prop):Prop:=reached QG.entry_call start Yai pre/\
evaluate(Qc2.fresh_tx_call,pre)=(None,m) /\
caller_path YeE Yeb e(Ydg false)m/\lower<=clock e/\
mapped first/\YbR first bo arr pl rows n bs ws/\Y8r start first bs pl rows n bo arr/\
YnC start first bo arr/\w2n YG<=w2n pl/\
(exists c,cells c) /\(forall c,cells c ->w2n c+8<=w2n bs) /\
YkJ bo arr pl rows n bs cells pre/\
Yj m bo 24=Yj first bo 24/\
(forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
Theorem Yhs7 start pre m e first lower bs pl rows n bo arr ws cells:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y4R start pre m e first lower bs pl rows n bo arr ws cells ->YcG pre bs ->Yax m.
Proof.
intros M B U P(At&Fresh&Path&Time&_&_&_&_&Sponge& (c&C) &_& (_&Cats) &_)Link.
assert(Fsite:reached QG.entry_call start Qc2.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Cut:lower<=clock pre)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
apply(Yhs6 start pre m lower M B Fsite U P Cut Fresh).
intros block h Bg H.
destruct(Cats c C)as((Bg0&_&Pl&_) &_& (hp&log&buf&items&r&Ptr&_&_&_&_&_&_&_&_&Bounds&_) &_).
rewrite Bg0 in Bg;injection Bg as<-.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as(_&_&End).
split;[lia|exact(conj End Link)].
Qed.
End QcHF.
Module QIz.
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
Import Qaw4 QSq QY QU QFg Qjn QaN QnD Qc0 Qa4 QaR QN QN3 QmR QcEW.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Import alignment.
Local Example sender_after_environment:spine_slot Ylp(strlit "sender")Yeb=true/\
spine_slot Ym6(strlit "sender")YjI=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yhs8 {F}(m e site:state 64 F):caller_path YeE Yeb e(Ydg false)m ->caller_path Ym6 YcP site(Ydg false)m ->FLOOKUP(locals site)(strlit "sender")=FLOOKUP(locals e)(strlit "sender").
Proof.
intros ToE Path.
destruct(YwK Ylp Ym6 _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(YwK YeE Ylp _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e0&Env&Tail).
pose proof(YY6 _ _ _ _ _ _ Env ToE)as ->.
exact(eq_trans(YxA _ _ _ _ _ _ After(proj2 sender_after_environment))
(YxA _ _ _ _ _ _ Tail(proj1 sender_after_environment))).
Qed.
Definition Y2m {F}(site:state 64 F):=exists bs tx msg fence first key,FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
Ya site(strlit "m")msg/\Ya site(strlit "sender")key/\
Yj site msg 16=Word key/\YiO site bs tx msg fence first key.
Lemma Yhs9 {F}(site:state 64 F)bs tx msg fence first key owns:YaT site bs tx msg fence first owns ->owns key 24 ->aligned 3 key ->Ya site(strlit "m")msg ->Ya site(strlit "sender")key ->Yj site msg 16=Word key ->Y2m site.
Proof.
intros Tables Region Align M Name Cell.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
exists bs,tx,msg,fence,first,key.
refine(conj B(conj T(conj M(conj Name(conj Cell(conj Align _)))))).
exists owns;exact(conj(YAE site bs tx msg fence first owns Tables)Region).
Qed.
End QIz.
Module QcHG.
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
Import QBT Qb2 Qkg QSq QcET QY QU Qb28 Qca QoY Qav QFg QpT Qjn Qan QZ Qaj QaM QBL QaN QQ QcEa QcEs QRk Qlo QHT QcEv Qai QnD Qaf Qc2 QJ QXD Qa4 Qaa QN Qb2g Qb2W QG Qae Qam QiB QcEt QiK Qb2u QcEY QcEW QcEV QHr QcEU Qad.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Import alignment.
Import Qcu QcHF.
Definition YhsA {F}(sc:state 64 F):Prop:=forall msg key,Ya sc(strlit "m")msg ->Yj sc msg 16=Word key ->aligned 3 key.
Import QIz.
Definition YhsB(start site:state 64 HostMemory.HostMemory)lower:=YhsA site/\
exists e,reached QG.entry_call start Yeb e/\
reached Yeb e YcP site/\lower<=clock e/\
(Yax e ->Yax site) /\
Y2m site/\
exists pre m first bs pl rows n bo arr ws cells,Y4R start pre m e first lower bs pl rows n bo arr ws cells.
Theorem YhsC input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkJ bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e) ->forall pre m site,reached QG.entry_call start Yai pre ->inv pre ->Yj pre bo 24=Yj first bo 24/\Yo0 pre bs bo arr ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->caller_path Ym6 YcP site(Ydg false)m ->lower<=clock site ->inv m ->YeaT bo arr pl rows n bs cells m ->
(forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\
inv site/\ ((forall e,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->Yo0 e bs bo arr) ->Yo0 site bs bo arr) /\exists e,caller_path YeE Yeb e(Ydg false)m/\
lower<=clock e/\YeoI e site/\Yj site bo 24=Yj e bo 24/\
(forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,Yuq e bs prop ->Yuq site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(Yhlz e bs pl rows n bo arr protected/\YTC e/\Yg5T e bs) ->Yhm1 e lower ->forall c,cells c ->YhsB start site lower).
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YCI input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Yqa input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(Ydg false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc2.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YekT start pre m lower bs pl rows n bo arr c M(Yae _ _ _ D)U P
ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yq;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yo e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->Yo a mv ->
(forall h,Yo e h ->w2n h<=w2n mv) ->reached YjI a YOB u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,Yem9 u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(Yhma input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(YxA _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(Yend start e a u bs pl rows n bo arr tx log buf key mv _ M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(YenO u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\inv site/\((forall e,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->Yo0 e bs bo arr) ->Yo0 site bs bo arr) /\
exists e,caller_path YeE Yeb e(Ydg false)m/\lower<=clock e/\
inv e/\YeoI e site/\YeoH e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&ToE&TimeE&Ie&Data&AtMessage&Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_&_&PlEnd&_) &_);lia|].
intros h H;pose proof(proj2 Ie c C)as(_&_& (eh&log&buf&items&r&He&_&_&_&BL&BH&_) &_).
unfold Yo in H,He;rewrite H in He;injection He as<-.
pose proof(proj1 Ie)as(h0&kb&bs0&tab0&_&_&_&Bound&_);lia.
- assert(Older:forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as<-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(Yhlv e site bs pl rows n bo arr c prop(proj2 Ie c C)_ Data Older R0).
pose proof Catalog as((_&_&EndPl&_) &_);lia. }
intros protected LoProtected HiProtected(GapE&RecipientSeed&InBlock)Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(tx&log&buf&dir&floor&key&storage&J&B&_&BufLo&EndB&Floor&_&SenderQuery&StorageLo&L&Scan&Empty&SenderE&_).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached Yai pre YcP site)by(eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(YP _ _(proj1 M)_ _ At)as PreCode.
pose proof Data as((fence&h&Fence&Limit) &_);pose proof(proj1 L)as Group.
assert(SB:w2n YG<=w2n bs)by(pose proof Catalog as((_&_&PlEnd&_) &_);lia).
destruct(AtMessage fence Fence RecipientSeed)as(msg&Yhmc&Named&WarmTables&Value&Origin).
pose proof Data as(_&_&Dom&Byte&Globals).
destruct(Yhm5 e site bs pl rows n bo arr tx log buf msg fence Yhmc _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In YhC];tauto)ltac:(apply Globals;left;reflexivity)ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)WarmTables Origin)as(SenderCell&Query&Owned).
destruct(Yhma input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(out&p&q&tx0&log0&buf0&dir0&floor0&key0&_&_&_&Tail&Align&_&Sq&_).
assert(Se:Ya e(strlit "sender")key0)by(unfold Ya;rewrite(YxA _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
assert(Aligned:aligned 3 key).
{ unfold Ya in SenderE,Se;rewrite SenderE in Se;now injection Se as<-. }
assert(Reserve:Y2m site).
{ refine(Yhs9 site bs tx msg fence Yhmc key _ Owned _ Aligned Named _ SenderCell).
- right;right;auto.
- unfold Ya;rewrite(Yhs8 m e site ToE Path);exact SenderE. }
split;[|exists e;split;[exact(Yn _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact TimeE|]]]].
2:{ split.
2:{ split;[exact Reserve|];exists pre,m,first,bs,pl,rows,n,bo,arr,ws,cells.
exact(conj At(conj Fresh(conj ToE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed(conj Sponge(conj Cells(conj Low(conj Initial(conj Ptr Gap))))))))))))). }
apply(YeoK e site bs pl rows n bo arr tx log _ Group Data).
intros hh x H LowX;apply(Older hh x H);lia. }
intros m0 k0 Nm Cell.
unfold Ya in Nm,Named.
rewrite Named in Nm;injection Nm as<-.
rewrite SenderCell in Cell;now injection Cell as<-. }
assert(InvE:forall e,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhmZ input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\inv site/\ ((forall e,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->Yo0 e bs bo arr) ->Yo0 site bs bo arr) /\
exists e,caller_path YeE Yeb e(Ydg false)m/\ lower<=clock e/\
YeoI e site/\YeoH e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yae _ _ _ D)U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhlu e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(YeoG start e a sn s1 mv tab M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End QcHG.
Module QcHH.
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
Import Qb2 QbW Qkg QU Qca Qav QFg QpT Qjn Qan QcG2 QcHG Qaj QaM Q6u QPI QcFt QaN QQ QcEa QpE Qai QnD Qc2 QJ QXD Qa4 QN QG Qaz Qae Qam QiB Qb2u QcEW QcEV QHr Qad.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Theorem YhsD input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkJ bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Yga first bo arr pl rows n bs ws u ->Yga first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e) ->
(forall pre mid e,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->Yhlz e bs pl rows n bo arr bo/\YTC e/\Yg5T e bs/\Yhm1 e lower) ->forall sc,reached QG.entry_call start YcP sc ->lower<=clock sc ->YhsB start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yh9l start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yexi start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YVn start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(YhsC input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)as(Lk&_&_&e&PathE&TimeE&_&_&_&_&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl).
Qed.
Theorem YhsE input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkJ bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Yga first bo arr pl rows n bs ws u ->Yga first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e) ->forall sc,reached QG.entry_call start YcP sc ->lower<=clock sc ->YhsB start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(YhsD input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(Yhp4 input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QcHH.
Module QcHI.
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
Import QN QT QJ QQ QG Qab Qa4 Qaa Qdg QoO Qqt Qbf QbW QaX QaN Qah Qd9 QcD.
Import alignment.
Import SourceSemantics.
Import Qxt Qlg Qdw Qb2 QuR QpE Qlo QoY QiB Qon Qmr QwI QP8 QjR Qc2 QD3 Qca Qb0g QbXE QaM Qai Qbp Qac Qaa Qaf Qae QaB Qbm Qay Qda.
Import SourceSemantics Parameters.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG QaM Qay Qbm QeC QIL QaV Qbg Qav Qaj Qac Qbp QaN.
Import Parameters SourceSemantics.
Import Qbz Qxt QbXE Qb2M Qd9 QoO Qqt QbW QaX QaM Qgo QaC Qaw QcD QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qlj QbN Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL QfY Qbe Qah Qbu QA0 QdN Qbn Qbt QbX Qwa Qfl Qmd QaS QgM QcP QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU QagS QagR QiA QagT QagX Qbv Qagf QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ QU Qbb QaP QgO QDq QbG QDw Qya Qai QbE QyF QfZ Qvr QEf QvE Qa4 Qau Q1V QaN Qbp Qcw Qab Qeu QaeN Qc1 QaMn Qagg QED QagV Q3z QagY QagU QaeL Qew Qad Qvu Qcf QbC QAd.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Import words alignment.
Import QT QN QJ Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ QU QaP QgO QbC QDr QagU Qkc Qdx Qc4 QcG QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import alist.
Import option.
Import QaB QT Qaai QagQ QaP QQ Qab QJ Qac Qfc QN Qae Qam Qad QagV QED Qagg QagX QagR QAt Qagi QEH Qii Qa7 Qgo Qdq QL6 Qaa Qag QeH Qagj QkR QmS Qbm Qcw Qau QcG QbT QZ QPH Qagk QtE Qmr Qb2M QbXE QSM QbXG Qdw Qdp Qex QRv Qaf QcD QTZ.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
 
Lemma YhsF {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop):
(forall a b,Yl b=Yl a ->P a ->P b) ->
(forall a u v,Yhp6 a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->caller_path YlS target fin p s ->history_tail_check p=true ->code s=Yh ->reached root start p s ->clock fin<=clock s/\(P s ->P fin).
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
+eapply Same;[exact(YCt(fun x:state 64 F=>x)no_reads ltac:(intros f Bad;discriminate Bad)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.
 
Theorem YhsG input ctxt s0 k b(first initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let J:=fun s=>Yga first bo arr pl rows n bs ws s/\YjT s bs bo/\memory s x=memory first x in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->88<=w2n bo ->w2n bs<=w2n bo ->w2n x+8<=w2n bo ->w2n bs+72<=w2n x ->reached QG.entry_call start YaV b ->Yl first=Yl b ->J first ->
(forall bret,evaluate(Yj8,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached YkM b Yjs h ->evaluate(Ygx,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->reached QG.entry_call start(Seq Yek Yfu)initial ->lower<=clock initial ->J initial.
Proof.
intros D start J M B U P Low Before XBo XBs R Fm Initial BeaconJ HistJ Site Time.
assert(Same:forall u v,Yl v=Yl u ->J u ->J v).
{ intros u v E(G&Gap&W);split;[exact(Yexh first bo arr pl rows n bs ws u v E G)|split].
- change(YjT(Yl v)bs bo);rewrite E;exact Gap.
- change(memory(Yl v)x=memory first x);rewrite E;exact W. }
destruct(YLt start initial M Site)as(b0&At&Path).
assert(E0:b0=b)by(exact(YfH start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(YtK _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path YlS(Seq Yek Yfu)initial(Seq Yj8 YoZ)b)in Way.
destruct(YxT YlS _ initial b Yj8 YoZ eq_refl Way)as(bret&Beacon&NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration YlS _ initial bret(strlit "lasth")One YcvQ(Seq YDp Yjs)eq_refl NextB)as(val&Arg&Valid&More).
destruct(YxT YlS _ initial _ YDp Yjs eq_refl More)as(h&Hash&History).
change(caller_path YlS(Seq Yek Yfu)initial(Seq Ygx YhQ)h)in History.
destruct(YxT YlS _ initial h Ygx YhQ eq_refl History)as(hret&Run&Tail).
assert(Rb:reached YkM b YoZ bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached YkM b Yjs h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached YkM b YhQ hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:Yl h=Yl(set_var(strlit "lasth")val bret)).
{ exact(YCt(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(Same first b(eq_sym Fm)Initial)as Jb.
pose proof(BeaconJ bret Beacon ltac:(lia)Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh Run ltac:(lia)Jh)as Jhret.
refine(proj2(YhsF _ b initial _ _ _ J Same _ Tail history_tail_checked(YP _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(Yn _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(Yexr p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as((Mu& [Out Cat] &Word&Rows) &Gap&W).
destruct(YtW start u v lower M B Visit U P ltac:(lia)Run1)as(hf&H&_&_&Dom&Byte&Older).
destruct(YekV u v bs pl rows n bo arr ws hf(Cat ws eq_refl)H Dom Byte Older Rows)as(Eq&Next).
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0&key&owner&tab&_&_&_&_& (N&_) &_);exact N. }
split;[split;[exact(YQ _ _ _ _ Run1 Mu)|split;[split|exact(conj(eq_trans Eq Word)Next)]]|split].
+exact(Yczg start u v lower bo arr(n2w 0)M B Visit U P ltac:(lia)Run1 Low Out).
+intros c C;exact(YeCV start u v lower bo arr pl rows n bs c M B U P ltac:(lia)Visit Run1(Cat c C)).
+exact(proj2(YekU u v bs pl rows n bo arr ws hf _(Cat ws eq_refl)H Dom Byte Older Gap)).
+rewrite(YgQm start u v lower bo x M B U P Visit ltac:(lia)BoU XBo Run1);exact W.
- destruct Old as((Mu& [Out Cat] &Word&Rows) &Gap&W).
pose proof(Cat ws eq_refl)as C;pose proof(proj1(proj1 C))as Bs.
assert(Bo:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0&key&owner&tab&_&_&_&_& (N&_) &_);exact N. }
split;[split;[exact(YQ _ _ _ _ Run1 Mu)|split;[split|split]]|split].
+apply(Yefp u v bo arr(n2w 0));[|exact Mu|exact Run1|exact Out].
intros q Bq;rewrite Bs in Bq;injection Bq as<-;exact Before.
+intros c Wc;exact(YeaR u v bo arr pl rows n bs c Mu Run1(Cat c Wc)).
+exact(eq_trans(YgQl input ctxt s0 k u v lower bo 24 D M B U P Visit ltac:(lia)Bo ltac:(lia)Run1)Word).
+exact(Yexv u v bo arr pl rows n bs ws Mu Run1 C Rows).
+exact(Yexu u v bo arr pl rows n bs ws _ Mu Run1 C Gap).
+rewrite(YgQn input ctxt s0 k u v lower x D M B U P Visit ltac:(lia)ltac:(intros bs' Hb;rewrite Bs in Hb;injection Hb as<-;exact XBs)Run1);exact W.
Qed.
End QcHI.
Module QMy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QaB Qgi QaX Q7Z Qgz Qb2 QeC Qex Qac Qdw Qdp.
Open Scope N_scope.
Local Opaque guestAst Yh.
Example history_call_is_system:exists args,Ygx=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args.
Proof. eexists;reflexivity. Qed.
 
End QMy.
Module QcHJ.
Import Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qwr Qvb QxH Qcy QdQ Qc2F Q41 QjR Q2X Qgo Qsv QZ Qc2H Qc2G QiQ Qgc Qgn QbIl Qc6 Qgg Qbm Qay Qc1.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yi guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QaYK.
Import QAe Qgh Qfp Qoy QaI Ql7 QvB QnK.
Import Qc2L.
 
Definition YhsH {F}(en:state 64 F)bo owner tab(gb:word 64)(gn:N):=exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yan en bs 72(Yx r) /\
Yo en hp/\w2n hp<=w2n Yz/\Ybd en hp r/\Qas.table_stride r=24/\24<=gn/\
forall base bytes,(base=bo/\bytes=72) \/ (base=owner/\bytes=72) \/ (base=tab/\bytes=88) \/ (base=gb/\bytes=gn) ->88<=w2n base/\w2n base+bytes<=w2n hp/\let ar:=table_arrays_at r in
YnJ base bytes(Yx r)(array_keys ar)(array_nodes ar)(array_order ar)(YcX ar)(Qas.table_stride r).
Theorem YhsI {F}(en:state 64 F)bo owner tab gb gn:YhsH en bo owner tab gb gn ->YhRn en bo owner tab.
Proof.
intros(bs&hp&r&Bs&Slot&H&Cap&Ready&Stride&_&Outside).
exists bs,hp,r;repeat(split;[eassumption|]);intros base bytes In;apply Outside;intuition.
Qed.
Theorem YhsJ {F}(en fin:state 64 F)bo owner tab gb gn val(a:word 64):mapped en ->YhsH en bo owner tab gb gn ->YB gb gn a ->evaluate(record_read,en)=(Some(panSem.Return val),fin) ->memory fin a=memory en a.
Proof.
intros M(bs&hp&r&Bs&Slot&H&Cap&Ready&Stride&Wide24&Outside)Cell Mark.
destruct(YoV en fin bs(Yx r)val(proj1 M)Bs Slot Mark)as(u&z&rv&key&Entry&Exit&Addr&T&K&V&Call).
destruct(Outside gb gn ltac:(intuition))as(Lo&Hi&Apart).
change(memory(Yl fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:Ybd u hp r).
{ destruct Ready as(Low&Width&Wide&Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(YlA en u hp hp(Yx r) (Yau r) (Qas.table_stride r)3(table_arrays_at r)Content(N.le_refl _)Width Stride).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cell Seg At;change(memory(Yl u)cell=memory en cell);now rewrite Entry. }
assert(Hu:Yo u hp)by(change(Yo(Yl u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Entry).
rewrite(Ykr u z hp r key(n2w 1)rv Ru Hu Cap Mu T K V Call gb gn a Lo Wide24 Hi Apart Cell).
change(memory(Yl u)a=memory en a);now rewrite Entry.
Qed.
End QcHJ.
Module QcHK.
Import Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qwr Qvb QxH Qcy QdQ Qc2F Q41 QjR Q2X Qgo Qsv QZ Qc2H Qc2G QiQ Qgc Qgn QbIl Qc6 Qgg Qbm Qay Qc1.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yi guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Qc2K QLV.
Import Qc2M.
Import QAe Qgh Qfp Qoy QaI Ql7 QvB QnK Qc2L Qbh Qiv QcHJ Qc2N.
 
Definition YhsK {F}(sys:state 64 F)lower bo(gb:word 64)(gn:N):=forall st last rv target owner tab stop,reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ya st(strlit "addr")target ->YsB st owner tab stop ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals st) ->Yo sys owner ->block_prefix_frame sys st owner ->forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->Ya en(strlit "addr")target ->YhsH en bo owner tab gb gn.
Lemma YhsL {F}(sys:state 64 F)lower bo gb gn:YhsK sys lower bo gb gn ->YhRs sys lower bo.
Proof.
intros Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
right;right;exact(YhsI _ _ _ _ _ _(Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key)).
Qed.
 
Definition YhsM {F}(s:state 64 F)cap bo(gb:word 64)(gn:N):=exists bs r,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72(Yx r) /\
88<=w2n bs/\w2n bs+80<=w2n cap/\88<=w2n bo/\
Ybd s cap r/\Qas.table_stride r=24/\
(let ar:=table_arrays_at r in YnJ bo 72(Yx r)(array_keys ar)(array_nodes ar)(array_order ar)(YcX ar)(Qas.table_stride r)) /\
88<=w2n gb/\24<=gn/\w2n gb+gn<=w2n bo/\
let ar:=table_arrays_at r in YnJ gb gn(Yx r)(array_keys ar)(array_nodes ar)(array_order ar)(YcX ar)(Qas.table_stride r).
Theorem YhsN {F}(s en:state 64 F)bo owner tab(stop:word 64)gb gn:YhsM s owner bo gb gn ->block_prefix_frame s en owner ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->w2n tab+88<=w2n stop ->YaJ(w2n stop)(globals en) ->YhsH en bo owner tab gb gn.
Proof.
intros(bs&r&Bs&Slot&BL&BH&BoL& (Low&Width&Wide&Content) &Stride&Outside&GLo&GW&GHi&GOut)
(G&Dom&Byte&Cells)Old Gap Tab(hp&H&Bound&Cap).
pose proof(Ycw s owner(Yx r) (Yau r) (Qas.table_stride r) (table_arrays_at r)Content Low Wide)as Bounds.
assert(R:Ybd en hp r).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(YlA s en owner hp(Yx r) (Yau r) (Qas.table_stride r)3(table_arrays_at r)Content ltac:(lia)Width Stride Dom Byte).
intros b n a Seg[L Hi];destruct(Bounds b n Seg)as(Lb&_&End);apply Cells;lia. }
assert(Loaded:Yan en bs 72(Yx r)).
{ destruct Slot as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Cells;[exact Val|rewrite Yq by(pose proof(w2n_lt owner);lia);lia|rewrite Yq by(pose proof(w2n_lt owner);lia);lia]]. }
exists bs,hp,r;split;[now rewrite G|split;[exact Loaded|split;[exact H|split;[exact Cap|split;[exact R|split;[exact Stride|split;[exact GW|]]]]]]].
intros base bytes Region;destruct Region as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat first[exact Outside|exact GOut|split;[lia|]].
all:unfold YnJ;repeat split;right;apply N.le_trans with(w2n owner);try lia.
all:apply Bounds;unfold YJ8,YtA;auto 8.
Qed.
Lemma YhsO {F}(sys:state 64 F)lower bo gb gn:
(forall owner,Yo sys owner ->YhsM sys owner bo gb gn) ->YhsK sys lower bo gb gn.
Proof.
intros Entry st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
apply(YhsN sys en bo owner tab stop gb gn(Entry owner H));try assumption.
- change(block_prefix_frame sys(Yl en)owner);now rewrite Frame.
- exact(proj1(proj2(proj2 Row))).
- change(YaJ(w2n stop)(globals(Yl en)));now rewrite Frame.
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
Import SourceSemantics Parameters.
Import QG Qai Qag QJ Qaf QT QN Qaj Qav QQ Qaa Qac.
Import Qct.
Import Qam QQ Qab.
Import Qay.
Import QaM.
Import QU.
Import QQ QG Qaf QJ Qac QN QT Qaa.
Import Qag.
Import Qai Qer Qam Qac.
Import QT Qai Qer Qaf QJ Qac QN QG.
Import Qct QdF QQ Qaj Qab.
Import Base.
Import SourceSemantics.
Import QT QU Qan Qaj QQ Qab Qai Qaf QJ Qaa QN QG Qaz Qam.
Import Parameters.
Import extra.
Import Qac.
Import Qer Qct QdF.
Import Qaa Qag Qav.
Import Qej.
Import Qag QJ Qaf Qaa QG Qac QN QT Qai Qct.
Import Qac.
Import QG Qaf QJ Qaa QN QT QQ.
Import QG QJ Qaf QN QT Qaa Qag.
Import list.
Import Qag QG QJ Qaf QN QT Qaa.
Import Qey.
Import QdF.
Import QG QT QN QQ QJ Qaf Qaa Qac QaB Qay Qam QU.
Import Qab.
Import Qai.
Import QdF QkF Qct Qaj Qav QaM.
Import QkF QdF QG Qai Qaj Qav QQ QT QN.
Import QT QN QU QJ Qac.
Import QQ Qag Qaa.
Import Qam Qab Qaf.
Import Qai QG Qaf Qav Qaj.
Import Qct QkF Qch.
Import QaM.
Import QvN Qey QbQ1.
Import QdF Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp Qer Qct Qv5 QkF Qia Qjd Qjj QG QmX Qjv Qet Qb2 Qch Qav Qaj QQ QT QN QJ.
Import Qej Qaa.
Import QdF QG QQ QT QN QJ Qav Qaj QU Qaa Qac Qai Qaf Qag.
Import Qey.
Import Relations.
Import Qai QaM QU Qaa Qab QvN.
Import Qct.
Import panSem.
Import Qac.
Import lemmas.
Import QT QN QU QQ.
Import asm.
Import alignment.
Import QJ Qay.
Import Qac.
Import Qaa Qaf Qab.
Import Qag.
Import Qab.
Import Qag.
Import Qai.
Import QT QN.
Import QU QQ.
Import Qay QJ.
Import Qam.
Import Qaf Qab Qaa Qaj QG QJ.
Import Qag.
Import Qac.
Import QkF.
Import QkF.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QG.
Import Qam.
Import QQ.
Import Qaa.
Import Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG QT QQ QJ.
Import QbW QN.
Import Qam.
Import QJ.
Import Qct.
Import QN QT QJ Qaf QU Qay.
Import Qaa QaM.
Import QN QU.
Import QQ QT.
Import QJ.
Import Qay.
Import alist.
Import panProps.
Import Qan QG Qaj Qav.
Import QaM.
Import Qaa Qag.
Import QaM.
Import Qaf.
Import Qai.
Import QT QN QU Qay.
Import QQ.
Import QN QT QJ Qaf.
Import QG Qdw Qb2.
Import QT QU Qay QN QQ.
Import Qac.
Import QJ Qaa.
Import Qai.
Import QkF.
Import QJ Qaf QN QT QQ Qag Qet Qaa.
Import Qab QN QT Qac Qaa QG QQ QJ.
Import Qab Qaa Qaf.
Import QU QN QT QJ Qaf Qab QQ Qag Qac.
Import Qag QJ.
Import Qaa.
Import QT QN QU QJ Qac.
Import Qag Qam QaB.
Import Qaa.
Import Qag.
Import Qab.
Import QQ QN QT QJ QU Qab Qaa.
Import QQ QN QT QJ QU Qab Qaa Qac Qag Qay.
Import QT QN QU.
Import QJ Qac.
Import QQ Qag Qaa.
Import Qam Qab Qaf.
Import QaB.
Import QG.
Import Qan.
Import Qaj QaM Qa7.
Import Qai.
Import Qay.
Import Qav.
Import Qaz.
Import Qb7.
Import Qda.
Import QbW Qb2.
Import Qdw Qdp Qex.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Qa7.
Import ZArith.
Import Classical.
Import QN QQ QJ QU.
Import Qan.
Import Qay.
Import QN.
Import Qay Qac.
Import Qab.
Import Qac.
Import Qag.
Import Qa7 Qag QQ QaB.
Import QQ.
Import Qaf.
Import Qag.
Import QT QN QU Qay Qam QQ Qag.
Import Qam QaB Qag.
Import QU QJ QQ QT QN Qaa Qab Qag.
Import Qag.
Import Qch Qaj Qav Qai.
Import QG QJ Qaf Qab QQ QN QT QU Qac Qaj Qag Qaa.
Import Qai.
Import Qay Qac QJ QN QG QT Qaf.
Import QT QN Qaa QJ.
Import Qaf.
Import QQ.
Import QaM Qai.
Import Qan QJ.
Import Qag Qac QJ Qaf QG QQ QN QT Qaa Qam QU Qab.
Import QQ QN QT QJ QU Qab Qaa.
Import Qay.
Import Qac.
Import Qaj Qch QkF QG.
Import Qav.
Import Qch.
Import QG Qai QJ Qaf Qaa Qaj Qav Qac QQ Qab QN QT QaM QU Qag.
Import QkF.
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
Import Qag.
Import Qct.
Import Qam.
Import Qav.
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
Import Qfr.
Import Qay.
Import Qag.
Import Qac.
Import Qac.
Import QkF.
Import QaM.
Import QT QQ QN QJ QU.
Import Qay.
Import QaM.
Import QN QT QJ Qag Qaa QQ Qab.
Import QQ.
Import QkF.
Import QQ.
Import QkF.
Import QaB.
Import QkF Qai QG Qaa Qaj QQ.
Import QaM.
Import QkF.
Import Qaz.
Import Qac.
Import Qac.
Import Qag.
Import QaB.
Import QT QQ.
Import QN QJ.
Import QN QT QJ QG QQ Qac QU.
Import QaB.
Import Qag.
Import Qam Qaf Qab.
Import Qaz.
Import Qag Qav Qan Qaj QaM QQ Qai Qaf QJ QN QG.
Import QT Qag Qa7 Qaf QJ QN QG.
Import Qaz.
Import Qai.
Import QN QT QJ Qaf Qag QU.
Import Qa7 QG Qay Qam QQ.
Import Qaa Qda QG.
Import Qab Qaj QG.
Import Qav QU Qan.
Import Qab Qam.
Import Qan.
Import Qan.
Import QaM.
Import QaB.
Import Qay.
Import Qag.
Import QbW.
Import Qb2.
Import Qdw Qdp Qex Qac.
Import Qaz.
Import Qb7.
Import Ast HostMemory.
Import QaB QT QU Qav Qan Qaj QQ Qab Qac QJ Qaa QN QG Qam.
Import QT QU QQ Qac QN.
Import QaB QT QU QQ Qab QJ Qac QN.
Import Qb7.
Import Qaz.
Import QN QT.
Import QN QT QU QQ.
Import QJ Qaf Qai QG.
Import Qaa.
Import Qac.
Import QaB Qag.
Import Qab.
Import Qa7 Qan Qab.
Import QN QT QQ QU Qam.
Import QaB.
Import Qag.
Import Qaf QG Qav QJ QQ Qac.
Import QJ Qac QU.
Import QN QT.
Import QT QQ QN.
Import QN QJ Qaf.
Import Qag.
Import QaM.
Import Qaa.
Import Qan.
Import Qam.
Import Qab Qaa.
Import Qag.
Import Qav Qaj.
Import QN QT QU QQ.
Import QJ Qaf Qab.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QmX.
Import Qjv Qet Qb2.
Import Qaj Qav QQ.
Import QT QN QJ QU QQ.
Import Qaz.
Import QN QT QU.
Import Qay QQ.
Import QT QU QQ Qab Qac QJ QN.
Import QU QN QT.
Import QQ QJ.
Import QQ Qag.
Import QT QU QN QQ.
Import Qay QN QT.
Import Qac.
Import Qaj Qav Qag.
Import QQ QG QN QT Qaj Qav QJ.
Import Qab Qaa Qac Qam QU Qag Qaf.
Import Qab.
Import Qaa Qai Qav Qch.
Import QdF.
Import QkF Qct.
Import Qai QN QT.
Import QJ Qaf Qag.
Import QU Qa7.
Import QG Qay QQ Qam Qaa.
Import Qda.
Import Qab Qaj.
Import Qav Qan.
Import QaM.
Import QaB.
Import QbW Qb2.
Import Qdw Qdp Qex Qac Qaz Qb7.
Import Qaf Qaa.
Import Qav.
Import QkF.
Import Qac.
Import Qaj QG.
Import Qan Qai.
Import QaB.
Import Qaz.
Import Qag.
Import QN.
Import QJ.
Import QJ QN.
Import Qaa.
Import QN QT QQ.
Import Qai Qav.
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
Import Qav Qaj.
Import Qac QN QT QJ Qaf QG Qam.
Import QaM Qaf QJ QN QG.
Import Qi8 QbRV QbRU QtP.
Import QN QT QJ QU.
Import QG QQ.
Import Qab Qaj.
Import Qan.
Import Qch.
Import Qag QaM Qaf.
Import QG Qaj QQ Qab QT QN Qay Qac Qch QJ Qav QaB.
Import Qej QdF.
Import Qaz.
Import QN QT QJ Qaf Qag QU.
Import Qa7 QG Qay Qam QQ.
Import Qaa Qda.
Import Qab Qaj.
Import Qav Qan.
Import QbW.
Import Qca.
Import Qb7.
Import Qab.
Import Qct.
Import QG QQ.
Import QN QT QJ QG.
Import QU.
Import Qaj QQ Qab Qch.
Import QN QJ QG.
Import Qaf.
Import Qaa.
Import QN QT QJ Qaf Qag QU.
Import QG QQ.
Import Qaa.
Import Qab Qaj.
Import Qav Qan QaM.
Import Qb2 Qdw Qdp Qac.
Import Qb7.
Import Qdp QaM.
Import QN QT QJ Qaf Qag QU.
Import Qa7 QG QQ Qab.
Import Qan Qdw Qdp Qex.
Import Qca.
Import QN QT QJ Qaf QG Qam.
Import Qaf QU.
Import QaM.
Import QG.
Import QaM.
Import Qi8.
Import Qag Qai QJ Qaf QG QQ QN QT Qab Qaj QU.
Import Qav.
Import Qaa QaM.
Import QaM.
Import Qaa Qej.
Import Qav.
Import Qwm.
Import Qac Qaa QU Qag QJ Qaf Qab QQ QG QN QT Qam.
Import QU Qag QJ Qaf Qab QQ QG QN QT Qam.
Import Qaj Qav Qaa QaM Qai.
Import QdF QJ Qav.
Import Qaa.
Import Qaj Qav.
Import Qai.
Import QaM QaB Qaa.
Import Qag QN QQ QG Qaa QJ QU.
Import QQ QU Qac QJ QN QT Qay.
Import QQ.
Import Qac.
Import Qay.
Import QN QT Qag.
Import Qav Qaa Qac QJ Qaf QG QQ QN QT Qab QU Qaj Qai Qag.
Import Qan Qaz Qam.
Import Qab QQ QG Qaf QJ Qaa.
Import QN QT Qam.
Import QQ QG QJ Qaf Qaa Qac Qab QU QT QN Qag.
Import Qag Qac.
Import QaB.
Import QQ.
Import Qag.
Import Qab.
Import QG QJ Qaf QQ Qab QT QN Qay Qda.
Import Qaa QU Qam Qag.
Import Qag.
Import Qag.
Import QU QaB QQ QJ QN QT.
Import QN QT QQ Qac QJ QaB QU.
Import Qkg QT Qag QU Qca Qan QaM QQ Qab QJ Qaa QN Qam QiB Qay.
Import Qay Qac.
Import Qag QQ QG QN QT QJ Qaf QU Qab Qaa.
Import QJ Qaa Qac QQ QG QN QT QU.
Import pan_commonProps.
Import Qaz Qca Qan.
Import QU Qaa QQ QN QT Qaf QJ.
Import QU.
Import QG Qag Qam QJ.
Import Qaa Qab Qam Qag.
Import Q0u.
Import Qag.
Import QJ.
Import Qab.
Import Qag QG QU Qac QQ Qaj Qaf.
Import QN QT Qam QaB Qaa QJ.
Import QQ Qay.
Import QaB.
Import QJ Qac.
Import Qaa Qag.
Import Qag.
Import Qan.
Import QG Qaa Qaf QJ QU QQ QN QT Qab Qav Qaj.
Import Qay.
Import Qac.
Import Qag.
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
Import QN QT Qag Qa7 QQ Qaf QJ Qaa QG.
Import Qav Qaj Qaz Qb7 QQ.
Import QU.
Import QaB.
Import QU QJ Qaf.
Import Qam.
Import QT QQ Qab QN Qac.
Import Qaa QG.
Import QT QU QJ QQ QG Qaf Qab.
Import QN QT QJ Qaf QQ Qam Qab Qaa Qac Qag QU Qaj.
Import QG QaB.
Import QJ QQ QU Qab Qaj QN QT.
Import Qac Qag QaM Qam.
Import Qct QJ Qaf QN Qag.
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
Import QT QN QJ Qaf Qa7 QG Qaa QQ QU.
Import Qag Qam.
Import Qay.
Import Qan.
Import QT QN QJ Qaf QG QQ Qaa QU.
Import Qan.
Import Qag.
Import Qam.
Import Qai.
Import Qaj Qav.
Import Qag Qaa Qab.
Import QT QN QJ Qaf QG QQ Qaa QU.
Import QJ.
Import QN QJ Qaf Qaa QaM.
Import Qaf Qag.
Import Qam Qa7 Qab.
Import Qag.
Import QaM Qai Qag QQ QG QJ Qaf QN QT Qab Qaa Qaj Qav Qan.
Import Qag Qav Qaj QQ Qai Qaf QJ Qaa QN QG Qam.
Import Qab QQ QJ Qaf Qaa QU QN QT Qam.
Import QN QU QJ QT.
Import Qac Qaa QJ QQ QG Qaf Qab QU QN QT Qam Qag.
Import QJ Qaa Qag Qam.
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
Import Qag.
Import QU QQ QJ Qac QN.
Import QQ Qaf QT QN QU.
Import QJ QG Qaa Qac Qay.
Import Qda Qam QaB.
Import Qda.
Import Qag Qam QaB.
Import list rich_list.
Import QJ QN QT QU.
Import Qan.
Import QT.
Import Qaa Qam.
Import QU.
Import QT QN QJ Qan QG Qaa QQ.
Import Qav.
Import Qai.
Import QaB QT QU QQ Qab Qac Qaf QJ Qaa Qam Qay QN.
Import FunctionalExtensionality PropExtensionality.
Import Qav.
Import QG QT QN QJ Qaf Qab QQ Qaj Qav Qai QU.
Import Qdw Qb2 Qex Qdp Qac.
Import Qb7 Qaz.
Import QN QT Qaa.
Import QN QT QU QaB QQ.
Import Qay QaB QJ QU.
Import Qam QG QJ Qaf Qay Qda Qab.
Import Qaz Qb7.
Import Qb7 Qa7 Qag QG Qaf QJ QQ QT QN Qaa Qaz Qav Qaj.
Import Qaz.
Import QT Qag Qa7 QQ Qaf QJ Qaa QN QG Qda Qam Qay.
Import Q0u.
Import Q0u.
Import QU Qac.
Import Q0u.
Import QcE3 QZK.
Import Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qaz Qac QU Qab.
Import Qav QT.
Import QaM.
Import Qam.
Import Qkg.
Import QiB QpT.
Import Qet QaB.
Import QXD Qca.
Import Qag Qa7 QiB.
Import Qb7.
Import Qdp Qb2.
Import Qb7.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qaf Qai QaM Qam Qdp QbW Qca.
Import Qac.
Import QiB QaB.
Import Qca Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaB.
Import Qca Qan QG QJ Qaa QaM Qai QU QN QT QQ Qaj Qaf Qab.
Import QiB Qca.
Import QT QN QJ QbW Qab QQ Qai Qam Qaa QG.
Import QaM Qag.
Import Qam.
Import QN QT QU QQ Qab QG QJ Qam Qay.
Import QbW.
Import Qaa Qac QaM.
Import Qai QiB Qca.
Import Q6u QpE.
Import QpE QbW QPI Qay.
Import QpE QPI QbW Qca.
Import Qag Qa7.
Import Qam Qca QaB Qay Qda Qai.
Import QpE QPI QbW.
Import QIL QXD.
Import QcFt.
Import QSM.
Import Qca QG Qdw Qb2 Qdp Qb7 Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz.
Import Qlg.
Import Qag Qqt QbW QG QQ QN QT QJ QaM Qai Qab Qaa.
Import Qdw Qdp Qex Qaf.
Import QaB.
Import Qb2.
Import Qlg Qqt.
Import Q6u.
Import Qdw Q6u QcG3 QcG4 QIL.
Import Qlg QaM QwI.
Import Qca QXD.
Import Qdw Qex Qac.
Import Qdp QaM Qai.
Import Qca QXD QpT QJp Qur QwI.
Import QGe.
Import QJp Qur QwI.
Import Qb7 Qaz.
Import QcFt.
Import QGe.
Import QSM QJp QpE.
Import QpE QGe QSM QpT QJ Qaf QG QU QN QT QQ Qab Qaa Qaj Qav Qkg Qaz Qam Qai Qan QbW Qb7.
Import QaM QPI.
Import List.
Import QpE Qca QJ Qaf QG QQ Qab Qaa Qai Qam QbW Qac QiB.
Import QJp Qdw Qb2 Qaz QwI QN QT.
Import Qqt QwI Qlg Qda QG QaM Qay.
Import Qaz QU Qac QN QT QJ Qaf QQ QG.
Import QaB.
Import QT QU QJ QQ Qaj Qab.
Import Qaz.
Import QSM.
Import QG QJ Qaa QU Qam Qkg Qan QaM Qai QQ QN QT Qav Qaj Qab.
Import QaM QPI QbW.
Import Qaf.
Import QcHC Qb7.
Import QIL Qav Qaj.
Import Qag QaM.
Import Qa7 Qag Qaa Qb7.
Import QSM QGe.
Import QaB QbWe Qag Qav QJi QGe Qan Qaj QaM Qa7 QQ Qab Qai QJ Qqt Qaa QG Qam.
Import QIL.
Import QbW.
Import Q4F.
Import QN QT QJ QQ QG Qab Qaa Qqt QbW.
Import Qlg Qdw Qb2 QpE QiB QwI Qca QaM Qai Qac Qaa Qaf QaB Qay Qda.
Import Qab Qam.
Import Qab.
Import QT QN QJ Qaf Qan QG Qaa QQ QU.
Import Qag.
Import Qam.
Import Qab.
Import Qa7 Qag Qaf.
Import QaB QT QQ Qab Qaf QJ Qac QN Qam.
Import Qa7 Qaa Qag.
Import QSM.
Import Qch Qam.
Import QbW Qab QU.
Import Qay.
Import Qqt Qag.
Import QbW.
Import QaB.
Import QbW QaM.
Import Qch.
Import QN QT Qaf QJ QG Qa7.
Import Qai QQ Qab QaM QU.
Import Qag.
Import Qaa QaB.
Import Qay.
Import Qqt.
Import QN QT QJ Qaf QG QQ Qam Qay Qch.
Import QaB QbW Qaa QU Qaj Qav Qan QT QN.
Import QaB.
Import QT QN QaB QQ.
Import QJ Qag Qam Qay.
Import QG Qam.
Import Qaf.
Import Qa7 Qaa QJ Qaf QG QT QN QU.
Import Qan Qaj.
Import Qb7 Qag Qa7.
Import QcHD Q4F QbWe QJi.
Import QcHI.
Import Qdw Qdp Qex Qch Qai.
Import Qay.
Import Qam QwI Qda Qac.
Import Qdp Qdw Qb2 QU QaB Qac Qai Qaj Qab Qaa QG QQ QN QT Qaf QJ.
Import Qca Qav.
Import Qay.
Import QSM.
Import QJ.
Import Qay.
Import QpE.
Import QMy Qdp Qay Qdw QaM Qb2 QTK.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Lemma YZY {F}(u v:state 64 F)args:panSem.code u=Yh ->evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->exists ls rv z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
v=set_locals(locals u)z/\
reached(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u body(set_locals ls(dec_clock u)) /\
YyB args u(set_locals ls(dec_clock u)).
Proof.
intros Code Run.
assert(Fn:FLOOKUP Yh(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Code Fn Look)as Eq;subst pc.
exists ls,rv,mid;split;[exact Body|split;[reflexivity|split]].
- eapply reached_child;[apply reached_root|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Run)]].
- exists vs,body,ls,rt;split;[exact Args|split;[exact Look|reflexivity]].
Qed.
 
 
 
End QcHL.
Module QcHM.
Import Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qwr Qvb QxH Qcy QdQ Qc2F Q41 QjR Q2X Qgo Qsv QZ Qc2H Qc2G QiQ Qgc Qgn QbIl Qc6 Qgg Qbm Qay Qc1.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yi guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QLV.
Import Qoy QaI Ql7 QvB Qbh Qiv QcHJ Qc2N.
Import QcHK Qc2M Qc2H Qgn Qgc Qc2K Qcz QaYK QAe Qgh Qfp QnK Qc2L.
 
Theorem YhsP input ctxt s0 k sys result fin lower bo off target ret owner tab stop(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals result) ->YsB result owner tab stop ->Yd7d sys result fin target ret ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->w2n x+8<=w2n bo ->exists ready last,reached body sys Yll ready/\evaluate(Yll,ready)=(Some(panSem.Return ret),last) /\
Yl fin=Yl last/\clock fin=clock last/\memory ready(bo+n2w off)%w=memory result(bo+n2w off)%w/\memory ready x=memory result x.
Proof.
intros D start Sys U P Time Run Name Small Old Gap(hp&H&Bound&Cap)Row(lookup&codefin&cv&At&Code&Key&Done&Keep)XBuf XBo.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Sys)as C.
assert(G:FLOOKUP(globals lookup)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yny body=true)At));exact Name).
pose proof(YaO _ _ _ _ At)as End;rewrite Run,Code in End;cbn[snd]in End.
destruct(YhRj _ start sys lookup lower bo(proj2(proj2 lookup_workspace_sites))M(Yae _ _ _ D)U P Sys At ltac:(pose proof(evaluate_clock _ _ _ _ Code);lia)G)as(_&Front&buf&nib&Klo&Nlo&Live).
destruct(Keep hp H Cap)as(next&New&Sizes&Ts&Dom&_&Cells).
pose proof(proj1(proj2(proj2 Row)))as Fit.
assert(Look:YsB lookup owner tab stop).
{ apply(YcaT result lookup owner tab stop Row Ts Dom);unfold Yj.
- apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros n Sm;apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply Yq;pose proof(w2n_lt hp);lia).
pose proof(YhRm lookup codefin next owner tab stop buf cv a(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)New(proj2 Sizes)Look ltac:(lia)Gap ltac:(lia) (proj1(Live _ _(reached_root _ _)))ltac:(lia)ltac:(lia)ltac:(lia)Code)as W.
pose proof(XBuf _ _ _ At(proj1(Live _ _(reached_root _ _))))as XB.
pose proof(YhRm lookup codefin next owner tab stop buf cv x(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)New(proj2 Sizes)Look ltac:(lia)Gap ltac:(lia) (proj1(Live _ _(reached_root _ _)))ltac:(lia)ltac:(lia)ltac:(lia)Code)as WX.
destruct Done as(ready&finish&Visit&Eq&Tail&Frame&Clock);exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- change(memory(Yl ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a);rewrite W;apply Cells;lia.
- change(memory(Yl ready)x=memory result x);rewrite Eq;change(memory codefin x=memory result x);rewrite WX;apply Cells;lia.
Qed.
Theorem YhsQ input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys block_lookup_tail st ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals st) ->YsB st owner tab stop ->Ya st(strlit "addr")target ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->Ya en(strlit "addr")target ->YhsH en bo owner tab gb gn) ->YB gb gn x ->w2n x+8<=w2n bo ->w2n YG<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaH=Some(ValWord nib) ->w2n nib+64<=w2n x) ->memory last x=memory st x.
Proof.
intros D start Sys At U P Time Name Old Gap Credit Row Addr Run Own XGap XBo XSp XNib.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Ms.
destruct(Ypq _ st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&val&MarkAt&Entry&Key&Mark&Next&_&ReadAt&Read&Exit)].
- change(memory(Yl last)x=memory st x);now rewrite Eq.
- pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof(YhsJ en fin bo owner tab gb gn val x Me(Own en MarkAt Entry Key)XGap Mark)as W.
assert(Ce:YaJ(w2n stop)(globals en))by(change(YaJ(w2n stop)(globals(Yl en)));now rewrite Entry).
pose proof(Ycw1(w2n stop)_(proj2 mark_heap_checks)en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:YaJ(w2n stop)(globals before))by(change(YaJ(w2n stop)(globals(Yl before)));now rewrite Next).
destruct Cb as(hp&H&Bound&Cap).
pose proof(Qaa.Yn _ _ _ _ _ _ At ReadAt)as Here.
pose proof(YaO _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")Yny body=true)Here));exact Name).
destruct(YhRj after_block_read start sys before lower bo(proj1(proj2 lookup_workspace_sites))M(Yae _ _ _ D)U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia)G)as(_&Front&buf&nib&Klo&Nlo&Live).
pose proof(XNib _ _ _ Here(proj1(proj2(Live _ _(reached_root _ _)))))as XN.
pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib x lower rv D(Qaa.Yn _ _ _ _ _ _ Sys Here)H Cap ltac:(lia)
(proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)U P Read ltac:(lia))as Witness.
change(memory(Yl last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x).
rewrite(YjW before done_ x rv(YP _ _(proj1 Ms)_ _ ReadAt)Witness Read).
change(memory(Yl before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite W.
change(memory(Yl en)x=memory st x);now rewrite Entry.
Qed.
Theorem YhsR input ctxt s0 k sys fin lower bo off ret gb gn(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->YhsK sys lower bo gb gn ->YB gb gn x ->88<=w2n x ->w2n x+8<=w2n bo ->w2n YG<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaH=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->exists ready last,reached body sys Yll ready/\evaluate(Yll,ready)=(Some(panSem.Return ret),last) /\
Yl fin=Yl last/\clock fin=clock last/\memory ready(bo+n2w off)%w=memory sys(bo+n2w off)%w/\memory ready x=memory sys x.
Proof.
intros D start Sys U P Time Run Name Small OwnG XGap X88 XBo XSp XNib XBuf.
pose proof(YhsL sys lower bo gb gn OwnG)as Own.
destruct(YhRh input ctxt s0 k sys fin lower bo off ret D Sys U P Time Run Name Small)as(st&last&rv&target&At&Read&Cut&Addr&Fresh& (owner&tab&stop&Row&Old&Gap&Credit&Base&Prefix) &result&Exit&Carry).
destruct(YhRr input ctxt s0 k sys st last lower bo off target owner tab stop rv D Sys At U P ltac:(rewrite Run;exact Time)Name Small Old Gap Credit Row Addr Read(Own st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix))as(Rlast&Word).
pose proof(YhsQ input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn x D Sys At U P ltac:(rewrite Run;exact Time)Name Old Gap Credit Row Addr Read(OwnG st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix)XGap XBo XSp XNib)as WordX.
assert(PreX:memory st x=memory sys x)by(apply(proj2(proj2(proj2 Prefix)));lia).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR guestAst _ s0 D)]).
pose proof(Yhw block_lookup_tail st last(w2n stop)rv(YP _ _(YP _ _(proj1 M)_ _ Sys)_ _ At)eq_refl eq_refl eq_refl Credit Read)as Limit.
assert(R:YsB result owner tab stop)by(change(YsB(Yl result)owner tab stop);now rewrite Exit).
assert(Cr:YaJ(w2n stop)(globals result))by(change(YaJ(w2n stop)(globals(Yl result)));now rewrite Exit).
destruct(YhsP input ctxt s0 k sys result fin lower bo off target ret owner tab stop x D Sys U P Time Run Name Small Old Gap Cr R Carry XBuf XBo)as(ready&finish&Visit&Tail&Frame&Clock&End&EndX).
exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- rewrite End;change(memory(Yl result)(bo+n2w off)%w=memory sys(bo+n2w off)%w);rewrite Exit;exact(eq_trans Word Fresh).
- rewrite EndX;change(memory(Yl result)x=memory sys x);rewrite Exit;exact(eq_trans WordX PreX).
Qed.
End QcHM.
Module QcHN.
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
Import QG Qai Qag QJ Qaf QT QN Qaj Qav QQ QaK QaF Qaa Qac.
Import Qct.
Import Qam QQ Qab.
Import QaM.
Import QU.
Import QaF QQ QG Qaf QJ Qac QN QT Qaa.
Import Qag.
Import Qai Qer Qam Qac.
Import QT Qai Qer Qaf QJ Qac QN QG.
Import Qct QdF QQ Qaj Qab.
Import Base.
Import SourceSemantics.
Import QT QU Qan Qaj QQ Qab Qai Qaf QJ Qaa QN QG Qaz Qbv Qam.
Import QaF.
Import Parameters.
Import extra.
Import Qac.
Import Qer Qct QdF.
Import Qaa Qag QaF Qav.
Import Qej.
Import Qag QJ Qaf Qaa QG Qac QN QT Qai Qct.
Import Qac.
Import QG Qaf QJ Qaa QaF QN QT QQ.
Import QG QJ Qaf QN QT Qaa Qag.
Import list.
Import Qag QG QJ Qaf QN QT Qaa.
Import Qey.
Import QdF.
Import QG QT QN QQ QaF QaK QJ Qaf Qaa Qac QaB Qam QU.
Import Qab.
Import QaI.
Import Qai.
Import QdF QkF Qct Qaj Qav QaM.
Import QkF QdF QG Qai Qaj Qav QQ QT QN.
Import QT QN QU QaF QaK QJ Qac.
Import QQ Qag Qae Qaa.
Import Qam Qab Qaf.
Import Qai QG Qaf Qav Qaj.
Import Qct QkF Qch.
Import QaM.
Import QvN Qey QbQ1.
Import QdF Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp Qer Qct Qv5 QkF Qia Qjd Qjj QG QmX Qjv Qet Qb2 Qch Qav Qaj QQ QT QN QJ.
Import Qej Qaa.
Import QdF QG QQ QT QN QJ Qav Qaj QU Qaa Qac Qai QaK Qaf Qag.
Import QaF QaK.
Import Qey.
Import Relations.
Import Qai QaM QU QaF Qaa Qab QaK QvN.
Import Qct.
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
Import Qag.
Import Qab.
Import Qag.
Import Qai.
Import QT QN.
Import QU QQ.
Import QJ.
Import Qam.
Import Qaf Qab Qaa Qaj QG QJ.
Import Qae.
Import Qag Qas.
Import Qac.
Import QkF.
Import QkF.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QG.
Import Qam.
Import QQ.
Import Qaa.
Import Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG QT QQ QJ.
Import QbW QN.
Import Qam.
Import QJ.
Import Qct.
Import QN QT QJ Qaf QU.
Import Qaa QaM.
Import QN QU.
Import QQ QT.
Import QJ.
Import alist.
Import panProps.
Import Qan QG Qaj Qav.
Import QaM.
Import Qaa Qag.
Import QaM.
Import Qaf.
Import Qai.
Import QT QN QU.
Import QQ.
Import QN QT QJ Qaf.
Import QG Qdw Qb2.
Import QaK.
Import QT QU QN QQ.
Import Qac.
Import QJ Qaa.
Import Qai.
Import QkF.
Import Qae.
Import QaF QJ Qaf QN QT QQ Qag Qet Qaa.
Import Qab QN QT Qac Qaa QG QQ QJ.
Import Qab Qaa Qaf.
Import QaF QU QN QT QJ Qaf Qab QQ Qag Qae Qac.
Import Qag QJ.
Import Qaa.
Import QT QN QU QaF QaK QJ Qac.
Import Qag Qam QaB.
Import Qaa.
Import Qag.
Import Qae.
Import Qab.
Import QaF QQ Qae QN QT QJ QU Qab Qaa.
Import QaF QQ Qae QN QT QJ QU Qab Qaa Qac Qag.
Import QT QN QU.
Import QaF QaK QJ Qac.
Import QQ Qag Qae Qaa.
Import Qam Qab Qaf.
Import QaB.
Import QG.
Import Qan.
Import Qaj QaM Qa7.
Import Qcz.
Import Qai.
Import QaI.
Import Qav.
Import Qbs Qaz.
Import Qb7 Qbv.
Import Qbq Qaq.
Import Qbd Qas.
Import QbW Qb2.
Import Qcq Qdw Qdp Qex Qf0.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Qa7.
Import Qjg.
Import ZArith.
Import Qae.
Import Classical.
Import QN QQ QJ QU QaI.
Import Qbd.
Import Qbv Qan.
Import Qbd Qbv.
Import QN Qbv.
Import Qas Qaq Qac.
Import Qab.
Import Qac.
Import Qas Qbs QaI.
Import Qag QaI.
Import Qa7 Qag QQ QaB.
Import Qbq.
Import Qaq.
Import Qbq.
Import QQ.
Import Qae.
Import Qaf.
Import Qag.
Import QT QN QU QaF Qam QQ Qag.
Import Qam QaB Qag.
Import QU QaF QJ QQ QT QN Qaa Qab Qag.
Import Qag.
Import Qch Qaj Qav Qai.
Import Qae.
Import QG QJ Qaf Qab QQ QN QT QU Qac QaF Qaj Qag Qaa QaK.
Import QaF Qai.
Import Qac QJ QN QG QT Qaf.
Import QT QN Qaa QJ.
Import Qaf.
Import QQ.
Import QaM Qai.
Import Qan QJ.
Import Qag Qac QJ Qaf QG QQ QN QT Qaa Qam QU Qab.
Import QaF.
Import QaF QQ Qae QN QT QJ QU Qab Qaa.
Import Qas.
Import Qac.
Import QaK Qaj Qch QkF QG.
Import Qae Qav.
Import Qch.
Import QG Qai QJ Qaf Qaa Qaj Qav Qac QQ Qab QN QT QaK QaM QU QaF Qag.
Import QkF.
Import QQ.
Import QQ.
Import QT QN QU QQ.
Import Qac.
Import QN QT QU Qac.
Import QJ QQ.
Import QJ QQ.
Import QQ.
Import Qac.
Import QaK Qaf QG Qaj Qam.
Import Qag.
Import Qct.
Import Qae.
Import Qam.
Import Qav.
Import QT QN QU Qac.
Import QQ.
Import QJ.
Import Qae QU Qaq QN QT QQ.
Import QQ Qac.
Import Qab.
Import SourceAllocation.
Import Qaq.
Import Qaq Qae.
Import QaF.
Import Qbd QaI.
Import QQ.
Import Qab Qaa.
Import Qac.
Import QaB.
Import QaF.
Import Qam QU QJ QT QN QQ Qac Qaa.
Import Qfr.
Import Qag.
Import Qac.
Import Qac.
Import Qae.
Import QkF.
Import QaM.
Import QT QQ QN QaF QJ QU.
Import QaM.
Import QN QT QJ Qag QaF Qaa QQ Qab.
Import QQ.
Import QkF QaF.
Import Qae.
Import QQ Qaq Qae.
Import QkF.
Import Qaq.
Import QaB.
Import QkF Qai QG Qaa Qaj QQ.
Import QaM.
Import QkF.
Import Qaz.
Import Qac.
Import Qac.
Import Qag.
Import QaB.
Import QT QQ.
Import QN QJ.
Import QN QT QJ QG QQ Qae Qac QU Qaq.
Import QaB.
Import Qag.
Import Qaq.
Import Qam Qaf Qab.
Import Qaz.
Import Qbs.
Import QaI.
Import Qas Qbq.
Import Qbd.
Import Qbd Qbs QaI Qaq Qas Qae Qbq.
Import Qag Qav Qan Qaj QaM QQ Qcz Qai Qaf QJ QaI QN QG Qae Qaq.
Import QT Qag Qa7 Qcz Qaf QJ Qjg QN QG.
Import Qbd.
Import Qbs Qaz.
Import Qai.
Import QN QT QJ Qaf Qag QU Qbv.
Import Qa7 QG Qam QQ.
Import Qaa QG Qae.
Import Qab Qaj Qbd QG.
Import Qav QU Qan.
Import Qab Qam.
Import Qan.
Import Qan.
Import QaM.
Import QaB.
Import Qag.
Import QbW.
Import Qb2.
Import Qcq Qdw Qdp Qex Qac.
Import Qaz.
Import Qas Qb7 Qf0.
Import Qbq.
Import Qaq QaI.
Import Ast HostMemory.
Import QaB QT QU Qav Qan Qaj QQ Qab Qac QJ Qaa QaI QN QG Qae Qam.
Import Qas Qaq QaF.
Import Qbd Qbq QaI.
Import Qbd.
Import Qbd QT QU QQ Qac QaI QN Qaq Qas Qae Qbq.
Import QaB QT QU QQ Qab QJ Qac QaI QN.
Import Qaq.
Import Qbs.
Import Qbq.
Import Qbq.
Import QaI.
Import Qcz.
Import Qb7.
Import QaI Qaz.
Import QN QT Qbd QaI Qas Qaq Qae.
Import QN QT QU QQ Qae.
Import QJ Qaf Qai QG.
Import Qaa Qae.
Import Qac.
Import Qaq.
Import QaB Qag.
Import Qbd.
Import Qab.
Import Qa7 Qan Qab.
Import Qjg Qcz.
Import Qaq.
Import QaI.
Import QN QT Qae QQ QU Qam.
Import QaB.
Import Qag.
Import Qaf QG Qav QJ QQ Qac.
Import QJ Qac QU.
Import QN QT.
Import QaK.
Import QT QQ QN.
Import QN QJ Qaf.
Import Qag.
Import QaM.
Import Qaa Qae.
Import Qan.
Import Qam.
Import Qab Qaa.
Import Qag.
Import Qav Qaj.
Import QN QT QU QQ QaF.
Import QJ Qaf Qab.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QmX.
Import Qjv Qet Qb2.
Import Qaj Qav QQ.
Import QT QN QJ QU QaF QQ.
Import Qaq.
Import Qaq Qbq QaI Qaz.
Import Qaq.
Import Qae.
Import QN QT QU.
Import QQ.
Import Qae QaI Qas.
Import Qaq.
Import QT QU Qcq QQ Qab Qbs Qac QJ QaI QN Qaq Qae.
Import Qbd Qbq.
Import Qaq QaI.
Import Qae.
Import Qae.
Import QU QN QT.
Import QQ QJ.
Import QQ Qag.
Import Qae.
Import QT QU QN QQ.
Import Qae QN QT.
Import Qac.
Import Qaq.
Import Qas QaI.
Import Qaq.
Import Qaj Qav Qag.
Import QQ QG QN QT Qaj Qav QJ Qae.
Import Qab Qaa Qac Qam QU Qag QaF Qaf Qas.
Import Qaq.
Import Qab.
Import Qaa Qai Qav Qch.
Import QdF.
Import QkF Qct.
Import Qbs Qcq Qf0.
Import Qai QN QT.
Import QJ Qaf Qag.
Import QU Qbv Qa7.
Import QG QQ Qam Qaa.
Import Qae.
Import Qab Qaj Qbd.
Import Qav Qan.
Import QaM.
Import QaB.
Import QbW Qb2.
Import Qcq.
Import Qdw Qdp Qex Qac Qaz Qas Qb7.
Import Qf0 Qaq.
Import Qbs Qbq.
Import Qcz.
Import QaI.
Import QaK.
Import Qaf Qaa.
Import Qav.
Import QkF.
Import QaF.
Import Qbd Qac QaI Qaq Qas Qae Qbq.
Import Qaj QG.
Import Qan Qai.
Import Qas Qaq QaF.
Import QaB.
Import Qaz.
Import QaI Qag.
Import QN.
Import QJ.
Import QJ QN.
Import Qaa.
Import QN QT QQ.
Import Qai Qav.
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
Import QN QQ QJ QG Qaa Qae Qaf.
Import QT QU.
Import Qam.
Import QJ.
Import Qac.
Import QN QQ.
Import Qbs.
Import QaI Qae.
Import Qaq.
Import QaF.
Import Qav Qaj.
Import Qac QN QT QJ Qaf QaK QG Qam.
Import QaM QaK Qaf QJ QN QG.
Import Qi8 QbRV QbRU QtP.
Import QaK QN QT QJ QU.
Import QG QQ.
Import Qab Qaj.
Import Qan.
Import Qch.
Import Qag QaM Qaf.
Import Qae.
Import QaF.
Import QG Qaj QQ Qab QaK QT QN Qac Qch QJ Qav QaB.
Import Qej QdF.
Import QaK Qaz.
Import QN QT QJ Qaf Qag QU Qbv.
Import Qa7 QG Qam QQ.
Import Qaa Qae.
Import Qab Qaj Qbd.
Import Qav Qan.
Import QbW.
Import Qaq.
Import QaF.
Import Qca.
Import Qb7.
Import Qab QaF.
Import Qbs.
Import Qbs.
Import Qas Qae.
Import QaI.
Import QaF.
Import Qbs.
Import Qbs Qaq.
Import Qcz.
Import Qas Qbq.
Import QaK.
Import QaF.
Import Qct.
Import QG QQ.
Import QN QT QJ QaK QG.
Import QU.
Import Qaj QQ Qab Qch.
Import QN QJ QaK QG.
Import Qaf.
Import Qaa.
Import QN QT QJ Qaf Qag QU.
Import QG QQ.
Import Qaa Qae.
Import Qab Qaj Qbd.
Import Qav Qan QaM.
Import Qb2 Qdw Qdp Qac.
Import Qas Qb7.
Import Qbs.
Import Qdp QaM.
Import Qbs.
Import Qbs.
Import QN QT QJ Qaf Qag QU.
Import Qa7 QG QQ Qab.
Import Qan Qdw Qdp Qex.
Import Qca.
Import QN QT QJ Qaf QaK QG Qam.
Import Qaf QU.
Import QaM.
Import QG.
Import QaM.
Import Qi8.
Import QaK Qag Qai QJ Qaf QG QQ QN QT Qab Qae Qaj QU.
Import Qav.
Import Qaa QaM.
Import Qas QaI.
Import QaM QaF.
Import Qaa Qej.
Import Qav.
Import QaI.
Import Qwm.
Import QaF Qac Qaa QU Qag QJ Qaf Qab QQ QG QN QT Qam.
Import Qae QfJ Qaq.
Import QaF.
Import QU Qag QJ Qaf Qab QQ QG QN QT Qam.
Import QaF Qaj Qav Qaa QaM Qai.
Import QaK QdF QJ Qav.
Import Qaa.
Import Qbv Qaj Qav.
Import QaF.
Import Qai.
Import QaM QaB Qaa.
Import Qae QaF.
Import Qag QN QQ QG Qaa QJ QU.
Import QaI QQ Qas Qae QU Qac QJ QN QT QaF.
Import QQ.
Import Qac.
Import QN QT Qag.
Import Qav QaI QfJ Qaq Qae QaF Qaa Qac QJ Qaf QG QQ QN QT Qab QaK QU Qaj Qai Qag.
Import Qan Qaz QaF Qam.
Import Qab QQ QG Qaf QJ Qaa.
Import QN QT Qam.
Import Qas Qaq Qae Qbs Qbq Qbd QQ QG QJ Qaf Qaa Qac Qab QU QT QN Qag.
Import QaI.
Import QfJ.
Import Qag Qac.
Import QaB.
Import QQ.
Import Qag.
Import Qab.
Import QG QJ Qaf QQ Qab QT QN.
Import Qaa QU Qam Qag.
Import QaF.
Import Qag.
Import Qag.
Import Qas Qaq.
Import Qae.
Import Qas Qaq QU QaB Qae QQ QJ QN QT.
Import QN QT Qae QQ Qac QJ Qas Qaq QaB QU.
Import QaI.
Import Qaq Qas Qae.
Import Qbq.
Import Qkg QT Qag QU Qca Qan QaM QQ Qab QJ Qaa QN Qaq Qas Qae Qam QiB.
Import QaI Qas Qac Qaq.
Import QaI.
Import Qas Qaq Qag QQ QG QN QT QJ Qaf QU Qae Qab Qaa.
Import QaI.
Import Qas QaI Qaq Qae QJ Qaa Qac QQ QG QN QT QU.
Import pan_commonProps.
Import Qaz Qca Qcq Qan.
Import Qas Qbs QnF Qaq Qae.
Import QaI.
Import Qbq QU Qaa QQ QN QT Qaf QJ.
Import Qbd Qbq.
Import QaI Qbq Qae Qaq Qas QU.
Import Qbs.
Import Qbd.
Import QG Qag Qam QJ Qas.
Import Qbd.
Import Qas.
Import QaI.
Import QaI.
Import Qaa Qab Qam Qag.
Import Q0u.
Import Qag.
Import QfJ Qaq Qae.
Import QJ.
Import Qab.
Import Qag QG QU Qac QQ Qaj Qaf.
Import QN QT Qam QaB Qae Qaa QJ.
Import QQ Qae.
Import QaB.
Import QJ Qac.
Import Qaa Qag.
Import Qaq.
Import Qag.
Import Qbd Qaq Qas QaI Qae Qbq.
Import Qan.
Import Qas.
Import Qas.
Import Qae QG Qaa Qaf QJ QU QQ QN QT Qab Qav Qaj.
Import Qas Qaq.
Import Qac.
Import Qag.
Import Qan.
Import QG QJ Qaf QN QT QU Qab Qam.
Import QQ QG.
Import Qaa.
Import QN QT QJ Qaf Qaa Qab QQ QG Qam Qae QU.
Import QQ.
Import QG Qan Qaj.
Import Qas Qaq QU QaB Qae QQ QJ QN QT.
Import QaI Qac QN QJ Qaf.
Import Qbq.
Import QaM Qab Qaa QJ.
Import QN QT QJ QQ.
Import QN QT Qag Qa7 QQ Qaf QJ Qaa QG Qbv Qae.
Import Qav Qaj Qaz Qb7 QQ Qaq Qas.
Import QU.
Import QaB.
Import QU QJ Qaf.
Import Qam.
Import QT QQ Qab QN Qac Qaq.
Import Qaa QG Qae.
Import QaI Qaq Qas Qbs.
Import Qas Qaq Qae.
Import QT QU QJ QQ QG Qaf Qab.
Import QN QT QJ Qaf QQ Qam Qab Qaa Qac Qae Qag QU Qaj.
Import QG QaB Qaq.
Import QJ QQ QfJ Qaq Qae QU Qab Qaj QN QT.
Import Qac Qag QaM Qam.
Import Qct QJ Qaf QN Qag.
Import QN QU.
Import QT.
Import QaM QG Qaa Qae.
Import HostMemory.
Import Qae Qaf.
Import QT QN QU.
Import QaB QQ.
Import QN.
Import Qam.
Import Qan.
Import Qam.
Import Qab Qaa.
Import QaI.
Import Qaq Qas.
Import QfJ.
Import Qbq.
Import QaI Qas.
Import Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae Qbq Qbs Qbd Qas Qaq Qaz Qac QU Qab.
Import QT.
Import QT QN QJ Qaf Qa7 Qcz Qae QG Qaa QQ QU.
Import Qjg Qag Qam.
Import Qan.
Import QT QN QJ Qaf QG QQ Qaa Qae QU.
Import Qan.
Import Qag.
Import Qcz Qjg.
Import Qcz.
Import Qcz.
Import Qam.
Import Qai.
Import QaK Qaj Qae Qav.
Import Qag Qaa Qab.
Import QT QN QJ Qaf QG QQ Qaa Qae QU.
Import QJ.
Import QN QJ Qaf Qaa QaM.
Import Qaf Qag.
Import Qbd.
Import Qam Qbv QaK Qa7 Qcz Qab.
Import Qag.
Import Qcz QaM Qai Qag QQ QG QJ Qaf QN QT Qab Qaa Qaj Qav Qae Qan.
Import Qcz.
Import Qag Qav Qaj QQ Qcz Qai Qaf QJ Qaa QN Qae QG Qam.
Import Qab QQ Qbd QJ Qaf Qaa QU QN QT Qae Qaq Qam.
Import QN QU QJ QT.
Import Qac Qaa QJ QQ QG Qaf Qab Qae QU QN QT Qam Qag.
Import QJ Qaa Qag Qam.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Qam.
Import Qae QJ Qaa.
Import Qae QJ.
Import Qas.
Import Qac.
Import QG QT QN QJ Qaf Qaa QQ QU.
Import Qac QU Qab Qae.
Import Parameters.
Import QJ.
Import Qab Qac.
Import QaI.
Import Qbq QG Qac Qab.
Import Qag.
Import QU QQ QJ Qac QN Qae.
Import QQ Qaf QT QN QU.
Import QJ QG Qaa Qac.
Import Qam QaB.
Import Qae.
Import Qag Qam QaB.
Import list rich_list.
Import QJ QN QT QU.
Import Qan.
Import QT.
Import Qaa Qam.
Import QU.
Import QT QN QJ Qan QG Qaa QQ.
Import Qav.
Import Qai.
Import QaB QT QU QQ Qab Qac Qaf QJ Qaa Qae Qam QN.
Import FunctionalExtensionality PropExtensionality.
Import Qav.
Import QG QT QN QJ Qaf Qab QQ Qaj Qav Qai QU QaK.
Import Qdw Qb2 Qex Qdp Qac.
Import Qb7 Qaz.
Import Qf0.
Import QN QT Qaa.
Import QN QT QU QaB QQ.
Import Qae.
Import QaB QJ QU.
Import Qam QG QJ Qaf Qab.
Import Qaz Qb7.
Import Qcq Qf0 Qbs.
Import Qb7 Qa7 Qag QG Qaf QJ QQ QT QN Qaa Qaz Qbv Qav Qaj QaI.
Import Qbd Qaz.
Import QT Qag Qa7 QQ Qaf QJ Qaa QN QG Qbv Qae Qam.
Import QaI.
Import Q0u.
Import Q0u.
Import Qbq Qas Qae QU Qac.
Import Q0u.
Import QcE3 QZK.
Import Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae Qbq Qbs Qbd Qas Qaq Qaz Qac QU Qab.
Import Qav QT.
Import QaM.
Import Qam.
Import Qkg.
Import QiB QpT.
Import Qet QaB.
Import QXD Qca.
Import Qag Qa7 QiB.
Import Qb7.
Import Qdp Qb2 Qlo.
Import Qb7.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qaf Qai QaM Qam Qdp QbW Qca Qae.
Import Qac.
Import QiB QaB.
Import Qca Qam QG QN QT QJ Qaf QQ Qab Qaa Qai Qae QaB.
Import Qca Qan Qae QG QJ Qaa QaM Qai QU QN QT QQ Qaj Qaf Qab.
Import QiB Qca Qcq.
Import QT QN QJ QbW Qab QQ Qai Qam Qaa QG.
Import QaM Qag.
Import Qam.
Import Qae QN QT QU QQ Qab QG QJ Qam.
Import QbW.
Import Qaa Qac QaM.
Import Qai Qlo QiB Qca.
Import Q6u QpE.
Import QpE QbW QPI.
Import Qlo.
Import QpE Qlo QPI QbW Qca.
Import Qag Qa7.
Import Qam Qca QaB Qai.
Import QpE QPI QbW.
Import QIL QXD.
Import QcFt.
Import QSM.
Import Qca Qcq QG Qdw Qb2 Qdp Qb7 Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz.
Import Qlg.
Import Qag Qqt QbW QG QQ QN QT QJ QaM Qai Qab Qaa.
Import Qdw Qdp Qex Qaf.
Import QaB.
Import Qb2.
Import Qlg Qqt.
Import Q6u.
Import Qdw Q6u QcG3 QcG4 QIL.
Import Qlg QaM QwI.
Import Qca QXD.
Import Qlo Qas Qbd Qdw Qex Qac.
Import Qdp QaM Qai.
Import Qca Qcq QXD QpT QJp Qur QwI.
Import QGe.
Import QJp Qur QwI.
Import Qb7 Qaz.
Import QcFt.
Import QGe.
Import QSM QJp QpE.
Import QpE QGe QSM QpT QJ Qaf QG QU QN QT QQ Qab Qaa Qaj Qav Qkg Qaz Qaq Qae Qam Qai Qan QaF QbW Qb7.
Import QaM QPI.
Import Qas.
Import List.
Import QpE Qca Qaq Qas Qae QJ Qaf QG QQ Qab Qaa Qai Qam QbW Qac QiB.
Import QJp Qdw Qb2 Qlo Qaz QwI QN QT.
Import Qqt QwI Qlg QG QaM.
Import Qas Qbq Qbs Qbd Qaz QU Qac QN QT QJ Qaf QQ QG Qae Qaq.
Import QaB.
Import Qbs Qbq Qas QaI Qbd Qae Qaq Qf0 Qcq QT QU QJ QQ Qaj Qab.
Import Qbs Qas Qaz QaI Qaq.
Import QaI.
Import QSM Qlo.
Import QG QJ Qaa QU Qam Qkg Qan QaM Qai QQ QN QT Qav Qaj Qab Qae.
Import QaM QPI QbW.
Import Qaf.
Import QcHC Qb7.
Import QIL Qav Qaj.
Import Qag QaM.
Import Qa7 Qag Qaa Qb7.
Import QSM QGe.
Import QaB QbWe Qag Qav QJi QGe Qan Qaj QaM Qa7 QQ Qab Qai QJ Qqt Qaa QG Qbv Qae Qam.
Import QIL.
Import QbW.
Import Q4F.
Import QN QT QJ QQ QG Qab Qaa Qqt QbW.
Import Qlg Qdw Qb2 QpE Qlo QiB QwI Qca QaM Qai Qac Qaa Qaf Qae QaB.
Import Qab Qam.
Import Qbv.
Import Qab.
Import QT QN QJ Qaf Qan Qae QG Qaa QQ QU.
Import Qag.
Import Qam.
Import Qab.
Import Qa7 Qbv Qag Qaf.
Import QaB QT QQ Qab Qaf QJ Qac QN Qae Qam.
Import Qa7 Qaa Qag.
Import QSM.
Import Qch Qam.
Import Qae QbW Qab QU.
Import Qqt Qag.
Import QbW.
Import QaB.
Import QbW QaM.
Import Qch.
Import QN QT Qaf QJ QG Qa7.
Import Qai QQ Qab QaM QU Qae.
Import Qag.
Import Qaa QaB.
Import Qqt.
Import QN QT QJ Qaf QG QQ Qam Qch.
Import QaB QbW Qaa QU Qaj Qav Qan QT QN.
Import QaB.
Import QT QN Qae QaB QQ.
Import QJ Qag Qam.
Import Qjg QG Qam.
Import Qcz Qaf.
Import Qa7 Qaa QJ Qaf QG QT QN QU.
Import Qan Qae Qaj.
Import Qb7 Qag Qbv Qcz Qjg Qa7.
Import QcHD Q4F QbWe QJi.
Import QcHI.
Import Qbs Qcq QaI Qdw Qdp Qex Qch Qai Qaq.
Import QaI.
Import QaI.
Import QaI.
Import Qam QwI Qac.
Import Qdp Qdw Qb2 QaK QU QaB Qac Qai Qaj Qab Qaa QG QQ QN QT Qaf QJ.
Import Qca Qav.
Import QfJ.
Import QaF.
Import QSM Qlo Qas.
Import QJ.
Import QpE.
Import Qdw Qdp QMy.
Import Qdp Qdw QaM Qb2 QTK.
Import QcHK.
Import Qcz.
Import QnF.
Import Qbs.
Import Qaq QcHL QcHM QcHK.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Lemma YhsS(first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws(s:state 64 HostMemory.HostMemory):Yga first bo arr pl rows n bs ws s ->YjT s bs bo ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->forall owner,Yo s owner ->YhsM s owner bo(YE bs)(w2n bo-w2n(YE bs)).
Proof.
intros(Ms& [O C] &Ptr&RowsR)Env K88 KBo owner H.
destruct(C ws eq_refl)as((BsG&_) &_&Ix&_).
destruct Ix as(h&log&buf&items&r&Hh&_&_&_&_&_&Bl&Gr&ND&Bounds&_).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-.
pose proof(Env owner items Bl(fun q In=>proj1(proj1 Gr q In)))as Apart.
destruct(Ybn s bs _ _ YaF Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(pre&r0&post& -> &Slot&Width&Stride).
assert(In0:List.In r0(pre++r0::post))by(apply List.in_or_app;right;left;reflexivity).
destruct(proj1(Y4k _ _ _ _ Gr)r0 In0)as(Ready&Sep).
assert(OwnBs:YDn bs pl rows n log bo arr buf bs 80)by(unfold YDn,Ybq;tauto).
assert(OwnBo:YDn bs pl rows n log bo arr buf bo 72)by(unfold YDn,Ybq,journal_output_regions,YKw;tauto).
destruct(Bounds _ _ OwnBs)as(Lo&_&Hi);destruct(Bounds _ _ OwnBo)as(BLo&_&_).
exists bs,r0;split;[exact BsG|split;[exact Slot|split;[exact Lo|split;[exact Hi|split;[exact BLo|split;[exact Ready|split;[exact Stride|split]]]]]]].
- exact(proj1(Yfk _ _)Sep bo 72 OwnBo).
- split;[exact K88|split;[lia|split;[lia|]]].
exact(proj1(Yfk _ r0)(Apart r0 In0)_ _(conj eq_refl eq_refl)).
Qed.
 
Lemma YhsT(before sys:state 64 HostMemory.HostMemory)(x:word 64):panSem.code before=Yh ->reached Yoc before body sys ->YgQu before x ->w2n YG<=w2n x/\
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaH=Some(ValWord nib) ->w2n nib+64<=w2n x) /\
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x).
Proof.
intros CodeB Rs(Sp&_&Nib&Sk&_).
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
split;[exact Sp|split].
- intros q u nib Ru Hn;pose proof(Yn _ _ _ _ _ _ Rs Ru)as Rq.
rewrite(proj2(Yal _ _ CNib _ _ _ _ CodeB(eq_refl:keeps_key YaH Ys1 Yoc=true)Rq))in Hn.
exact(Nib nib Hn).
- intros q u buf Ru Hb;pose proof(Yn _ _ _ _ _ _ Rs Ru)as Rq.
change(FLOOKUP(globals u)sk_key=Some(ValWord buf))in Hb.
rewrite(proj2(Yal _ _ CSk _ _ _ _ CodeB(eq_refl:keeps_key sk_key Ydm Yoc=true)Rq))in Hb.
pose proof(Sk buf Hb);lia.
Qed.
 
 
 
End QcHN.
Module QcHO.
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
Import Qai QZ QN QT QJ Qaf Qag QU QG QQ Qaj QY Qb2 Qac Qaz Qgo QiH QpE QwI QaK QfJ QaF QSM QsS Qc2y Qc2V.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QND.
Theorem YhsU input ctxt s0 k b sys fin rv(first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->88<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->Yga first bo arr pl rows n bs ws sys ->YjT sys bs bo ->memory sys x=memory first x ->w2n(YE bs)+52<=w2n x ->
(forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,YgR pl bo a ->memory t a=memory s a) ->YPR sys fin rv bs pl rows n bo arr ws ->YP1 start sys lower(bo+n2w 24)%w ->YP1 start sys lower x ->
(exists ready last,reached body sys Yll ready/\evaluate(Yll,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
memory ready(bo+n2w 24)%w=memory sys(bo+n2w 24)%w/\memory ready x=memory sys x) ->Yga first bo arr pl rows n bs ws fin/\YjT fin bs bo/\memory fin x=memory first x.
Proof.
intros D start Pr Sv Rb Pl Sys Run Tfin BoLo KeyBo BoTop XBo WsBs G Gap W XKey Keep Inc CB24 CBx(ready&last&R&Tail&Frame&Clock&Prefix&PreX).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof G as(Ms& [O C] &Ptr&Rows).
destruct(YhWY input ctxt s0 k b sys fin rv lower bs pl rows n bo arr ws D Rb Pl Sys Run Tfin Pr Sv WsBs Keep Inc(C ws eq_refl))as(Cz&Count&RowsF0&IKeep).
pose proof(YhTJ start sys lower _(YP _ _(proj1 M)_ _ Sys)CB24(fun u v Ru Ev=>proj1(IKeep u v Ru Ev)24 ltac:(lia)))as L24.
pose proof(YhTJ start sys lower _(YP _ _(proj1 M)_ _ Sys)CBx(fun u v Ru Ev=>proj2(IKeep u v Ru Ev)x XKey XBo))as Lx.
assert(Bo:FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo)).
{ destruct O as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_);exact N. }
assert(BoArr88:w2n bo+88<=w2n arr)by(destruct O as(h1&buf1&bs1&tab1&_&_&_&BA&_);exact BA).
pose proof(YP _ _(proj1 M)_ _ Sys)as Code.
assert(Name:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")Yny body=true)R));exact Bo).
assert(Tl:lower<=clock last)by lia.
pose proof(YhS0 input ctxt s0 k sys ready last lower bo(bo+n2w 24)%w rv D Pr Sv Sys R Tail Tl Name
ltac:(rewrite Yq by(pose proof(w2n_lt arr);change(dimword 64)with 18446744073709551616 in*;lia);lia)L24)as K24.
pose proof(YhS0 input ctxt s0 k sys ready last lower bo x rv D Pr Sv Sys R Tail Tl Name ltac:(lia)Lx)as Kx.
assert(F24:memory fin(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
{ change(memory(Yl fin)(bo+n2w 24)%w=memory sys(bo+n2w 24)%w);rewrite Frame;change(memory last(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
rewrite K24;exact Prefix. }
assert(Fx:memory fin x=memory sys x).
{ change(memory(Yl fin)x=memory sys x);rewrite Frame;change(memory last x=memory sys x).
rewrite Kx;exact PreX. }
destruct(YeyF sys fin bs bo arr KeyBo BoTop(fun _=>RowsF0)Gap Rows)as(GapF&RowsF).
split;[|split;[exact GapF|rewrite Fx;exact W]].
split;[exact(YQ _ _ _ _ Run Ms)|split;[split|split]].
- exact(YQx fin bo arr pl rows n bs ws _ Cz(eq_trans Count(Yefq sys bo arr _ O))).
- intros c ->;exact Cz.
- unfold Yj;rewrite F24;exact Ptr.
- exact RowsF.
Qed.
End QcHO.
Module QcHP.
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
Import QT Qag QU Qca Qan QaM QQ Qab QJ Qaa QN Qaq Qam QiB.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qaj Qav QQ QaK QaF Qaa Qac Qct Qam Qab QaM QU Qer QdF Qan Qaz Qbv Qej Qey QaB QkF Qch QvN QbQ1 QwX Qvp Qv5 Qia Qjd Qjj QmX Qjv Qet Qb2 QbW Qdw Qa7 Qb7 Qaq Qdp Qex Qfr Qi8 QbRV QbRU QtP Qca Qwm QfJ Q0u QcE3 QZK QiB QpT QXD Q6u QpE QPI QIL QcFt QSM Qlg Qqt QRv QcG3 QcG4 QwI QJp Qur QGe QcHC Q4F QcHD QbWe QJi QcHI QMy QTK QcHK QcHL QcHM QcHN Qc2y.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QND QcHO.
Definition YhsV(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(sys fin:state 64 HostMemory.HostMemory)(rv:panSem.v 64):Prop:=
(forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,YgR pl bo a ->memory t a=memory s a) /\
YPR sys fin rv bs pl rows n bo arr ws/\
YP1 start sys lower(bo+n2w 24)%w/\
YP1 start sys lower x.
Definition YhsW(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(first u:state 64 HostMemory.HostMemory)args:Prop:=forall ls rv z,let sys:=set_locals ls(dec_clock u)in
YyB args u sys ->reached QG.entry_call start body sys ->Yga first bo arr pl rows n bs ws sys ->YjT sys bs bo ->memory sys x=memory first x ->evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->YhsV start lower bo arr pl rows n bs ws x sys z rv.
 
Theorem Y2u input ctxt s0 k b(u v first:state 64 HostMemory.HostMemory)args lower bo arr pl rows n bs ws(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->88<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->reached QG.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->panSem.code u=Yh ->evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->lower<=clock v ->YhsW start lower bo arr pl rows n bs ws x first u args ->forall before:state 64 HostMemory.HostMemory,panSem.code before=Yh ->reached Yoc before(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->YgQu before x ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n(YE bs)+52<=w2n x ->Yga first bo arr pl rows n bs ws u/\YjT u bs bo/\memory u x=memory first x ->Yga first bo arr pl rows n bs ws v/\YjT v bs bo/\memory v x=memory first x.
Proof.
intros D start U P Rb Pl BoLo KeyBo BoTop XBo WsBs Ru Code Run Tv CW before CodeB RuB Loc K88 KBo KX(G&Gap&Wx).
destruct(YZY u v args Code Run)as(ls&rv&z&Body& -> &Rs&Ent).
assert(Tz:lower<=clock z)by exact Tv.
assert(E1:Yl(set_locals ls(dec_clock u))=Yl u)by reflexivity.
pose proof(Yexh first bo arr pl rows n bs ws u _ E1 G)as Gs.
assert(Gaps:YjT(set_locals ls(dec_clock u))bs bo)by(change(YjT(Yl(set_locals ls(dec_clock u)))bs bo);rewrite E1;exact Gap).
assert(Ws:memory(set_locals ls(dec_clock u))x=memory first x)by(change(memory(Yl(set_locals ls(dec_clock u)))x=memory first x);rewrite E1;exact Wx).
destruct(CW ls rv z Ent(Yn _ _ _ _ _ _ Ru Rs)Gs Gaps Ws Body Tz)as(Keep&Inc&CB24&CBx).
destruct(YhsT before _ x CodeB(Yn _ _ _ _ _ _ RuB Rs)Loc)as(XSp&XNib&XBuf).
assert(Bo:FLOOKUP(globals(set_locals ls(dec_clock u)))(strlit "bo")=Some(ValWord bo)).
{ pose proof Gs as(_& [O _] &_);destruct O as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_);exact N. }
pose proof(YhsO _ lower bo _ _(YhsS first bo arr pl rows n bs ws _ Gs Gaps K88 ltac:(lia)))as Own.
assert(XGap:YB(YE bs)(w2n bo-w2n(YE bs))x)by(unfold YB;lia).
pose proof(YhsR input ctxt s0 k _ z lower bo 24 rv _ _ x D(Yn _ _ _ _ _ _ Ru Rs)U P Tz Body Bo ltac:(lia)Own XGap ltac:(lia)XBo XSp XNib XBuf)as Dec.
destruct(YhsU input ctxt s0 k b(set_locals ls(dec_clock u))z rv first lower bo arr pl rows n bs ws x D U P Rb Pl(Yn _ _ _ _ _ _ Ru Rs)Body Tz BoLo KeyBo BoTop XBo WsBs Gs Gaps Ws KX Keep Inc CB24 CBx Dec)as(Gz&Gapz&Wz).
assert(E2:Yl(set_locals(locals u)z)=Yl z)by reflexivity.
split;[exact(Yexh first bo arr pl rows n bs ws z _ E2 Gz)|split].
- change(YjT(Yl(set_locals(locals u)z))bs bo);rewrite E2;exact Gapz.
- change(memory(Yl(set_locals(locals u)z))x=memory first x);rewrite E2;exact Wz.
Qed.
 
Definition YhsX(eligible:word 64->Prop)(start:state 64 HostMemory.HostMemory)(lower:N):=forall b bo arr pl rows n bs ws,reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->YbR b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->eligible ws ->let guard:=Yga b bo arr pl rows n bs ws in
let inv:=YkJ bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->YhsW start lower bo arr pl rows n bs ws(be+n2w 32)%w b b YkW/\
forall h hargs,reached YkM b Yjs h ->Ygx=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->YhsW start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->YjT u bs bo ->(guard v/\YjT v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\iteration_descriptor_ceiling iter).
Theorem YhsY input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YhsX eligible start(lower+1) ->Yhlb start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yhs0 input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YekO input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YekR input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9p input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(YhpB input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yexl input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Yga b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YQx b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh9l start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXx start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXN input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yal _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydm Yoc=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yal _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydm Yoc=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(Yj8,b)=(None,bret) ->lower+1<=clock bret ->
(Yga b bo arr pl rows n bs ws b/\YjT b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws bret/\YjT bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaV b Yj8 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y2u input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(Yn _ _ _ _ _ _ Rb CallAt)(YP _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YP _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkM b Yjs h ->evaluate(Ygx,h)=(None,hret) ->lower+1<=clock hret ->
(Yga b bo arr pl rows n bs ws h/\YjT h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws hret/\YjT hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjs h Ygx h).
{ change(reached(Seq Ygx YhQ)h Ygx h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y2u input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YP _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->lower+1<=clock init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(YhsG input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yexz b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo)by(intros init R;pose proof(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhs1 start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfH start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yai x ->lower+1<=clock x ->Yga b bo arr pl rows n bs ws x/\YjT x bs bo).
{ intros x Rx Tx.
exact(Yexy start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Yga b bo arr pl rows n bs ws u ->Yga b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yey6 start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yai pre ->lower+1+1<=clock pre ->YkJ bo arr pl rows n bs(fun c=>c=ws)pre ->YjT pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhs5 input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc&JB&Lk).
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,ws,bo;split;[exact Wc|split;[lia|exact JB]].
Qed.
End QcHP.
Module QlA.
Import Qc2z.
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
Import QT Qag QU Qca Qan QaM QQ Qab QJ Qaa QN Qaq Qam QiB.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qaj Qav QQ QaK QaF Qaa Qac Qct Qam Qab QaM QU Qer QdF Qan Qaz Qbv Qej Qey QaB QkF Qch QvN QbQ1 QwX Qvp Qv5 Qia Qjd Qjj QmX Qjv Qet Qb2 QbW Qdw Qa7 Qb7 Qaq Qdp Qex Qfr Qi8 QbRV QbRU QtP Qca Qwm QfJ Q0u QcE3 QZK QiB QpT QXD Q6u QpE QPI QIL QcFt QSM Qlg Qqt QRv QcG3 QcG4 QwI QJp Qur QGe QcHC Q4F QcHD QbWe QJi QcHI QMy QTK QcHK QcHL QcHM QcHN Qc2y.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QND QcHO QcHP QcC6.
Definition Yhp(start:state 64 HostMemory.HostMemory)(lower:N):=forall b bo arr pl rows n bs ws,reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->YbR b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->w2n YG<=w2n ws ->let guard:=Yga b bo arr pl rows n bs ws in
let inv:=YkJ bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->forall h hargs,reached YkM b Yjs h ->Ygx=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->YhsW start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->YjT u bs bo ->(guard v/\YjT v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\iteration_descriptor_ceiling iter).
Import QbXK QcBt.
Theorem YhsZ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yhp start(lower+1) ->Yhlb start(lower+1).
Proof.
intros D start U P Res.
refine(YhsY input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws)
(fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhTL input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgQv YkW sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YhiA input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhhq YkW sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QlA.
Module QcHQ.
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
Import QaB QbXK QcC6 QcBt Qc2z Qdw QcHD Qb2 QbWe QbW QT Qag Qdp Qav Q4F QJi QGe QJp QpT Qur Qan QIL QcHG QcHH Qaj QaM QwI Qex Qa7 Qb7 Q6u QcHI QQ QMy QpE Qab Qai Qaf QJ Qqt QXD Qa4 Qaa QN QG Qaz Qbv QcHC QcHP QlA QSM Qam QRv QiB Qlg.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Definition Yhsa(start:state 64 HostMemory.HostMemory)lower:=forall sc,reached QG.entry_call start YcP sc ->lower<=clock sc ->YhsB start sc lower.
Theorem Yhsb input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YhsX eligible start(lower+1) ->Yhsa start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yhs0 input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YekO input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YekR input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9p input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(YhpB input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yexl input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Yga b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YQx b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh9l start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXx start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXN input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yal _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydm Yoc=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yal _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydm Yoc=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(Yj8,b)=(None,bret) ->lower+1<=clock bret ->
(Yga b bo arr pl rows n bs ws b/\YjT b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws bret/\YjT bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaV b Yj8 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y2u input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(Yn _ _ _ _ _ _ Rb CallAt)(YP _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YP _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkM b Yjs h ->evaluate(Ygx,h)=(None,hret) ->lower+1<=clock hret ->
(Yga b bo arr pl rows n bs ws h/\YjT h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws hret/\YjT hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjs h Ygx h).
{ change(reached(Seq Ygx YhQ)h Ygx h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y2u input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YP _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->lower+1<=clock init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(YhsG input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yexz b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo)by(intros init R;pose proof(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhs1 start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfH start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yai x ->lower+1<=clock x ->Yga b bo arr pl rows n bs ws x/\YjT x bs bo).
{ intros x Rx Tx.
exact(Yexy start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Yga b bo arr pl rows n bs ws u ->Yga b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yey6 start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yai pre ->lower+1+1<=clock pre ->YkJ bo arr pl rows n bs(fun c=>c=ws)pre ->YjT pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhs5 input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(YhsE input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem Yhsc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yhp start(lower+1) ->Yhsa start(lower+1).
Proof.
intros D start U P Res.
refine(Yhsb input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws)
(fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhTL input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgQv YkW sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YhiA input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhhq YkW sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QcHQ.
Module QcHR.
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
Import QY QT Qe5 QBF QZ QbD Qap QaMT QaF QdE Qad7 QdV QQ QdG Qce QJ QaV Qac Qah Qq5 QN QxC.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Import Parameters.
Theorem Yhsd {F}(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:let Live:=fun u=>Yg5 u ev rec bs pl rows n bo arr tx log builder msg fence first a b in
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Live s ->
(forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yb68 r ->clock t<=clock z ->Live z) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros Live M Fr Low Gap Init Pro Run.
destruct(YcLS _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Visit&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run in Time.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(Pre:exists u,Live u/\Yy before=Yy u/\memaddrs t=memaddrs u/\be t=be u).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)];rewrite Body in Time;destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
- exists z;refine(conj(Pro en z _ Visit Entry Body Logic.I Time)(conj Eq _)).
rewrite Dt,Bt,Dz,Bz;split;[symmetry;exact(f_equal(@memaddrs _ _)Entry)|symmetry;exact(f_equal(@be _ _)Entry)].
- destruct(Yhz handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(Yik z st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst(Pro en z _ Visit Entry Body eq_refl Time))as((V&R&B&P) &L).
exists u;split.
+exact(conj(YWw st u ev rec err rv Mst B V Fr R Gap P Loc Hand)
(YdDK st u ev rec err rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mst L B V Fr R Low Gap Loc Hand)).
+split;[exact(f_equal(@Yy F)Res)|].
destruct(evaluate_invariants _ _ _ _ Hand)as(Du&_&Bu&_).
assert(Ds:memaddrs st=memaddrs z)by exact(f_equal(@memaddrs _ _)Hst).
assert(Bs:be st=be z)by exact(f_equal(@be _ _)Hst).
rewrite Dt,Bt,Du,Bu,Ds,Bs,Dz,Bz.
split;[symmetry;exact(f_equal(@memaddrs _ _)Entry)|symmetry;exact(f_equal(@be _ _)Entry)]. }
destruct Pre as(u& (Stack&L) &Data&Dom&Byte).
pose proof(Yh7 u before ev rec Data Stack)as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YJV _ _ _ _ R Tail)as(Gl&Keep).
assert(W:forall i,i<=232 ->Yj last ev i=Yj before ev i).
{ intros i Small;unfold Yj;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- apply(Yh7 last t ev rec End).
split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
- injection End as Mt Gt;injection Data as Mu Gu.
apply(YyR u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);try assumption.
+intros;now rewrite Gt,Gl,Gu.
+intros addr H;rewrite Mt,<-Mu;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;subst addr;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros i I;unfold Yj;rewrite Mt,<-Mu;apply W;lia.
Qed.
End QcHR.
Module QcHS.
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
Import QG Qiz Qmh Qai Qag Qcc Qb4 Qcg QJ Qaf QT QN Qaj QbG Qav QQ Qap QdM QaK QaF Qaa Qac Qba FrameIterationWork.
Import Qah QU Qab Qe9 QgE QCb Qfn Qdm Qa4 Qfe QaX Qar Qxy Qak QFu Qay Qh8 QdV QdE Qce QcHR QdG Qq5 Qda.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qas Qao QaU QbAz Q5J QQw.
Section Step.
Context {F:Type} (p:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Local Abbreviation Live:=(fun u:state 64 F=>Yg5 u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
Definition Yhse f:=forall site args x body ls rt r y,YN site f args ->reached prologue p site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->Live x ->Live y.
Theorem Yhsf z outcome:mapped p ->Live p ->evaluate(prologue,p)=(outcome,z) ->Yb68 outcome ->lower<=clock z ->Yhse(strlit "move_ether") ->Yhse(strlit "emit_transfer_log") ->Yhse(strlit "run_precompile") ->Live z.
Proof.
intros M Init Run Exit Time Move Emit Pre.
set(Inv:=fun u:state 64 F=>exists w,Live w/\Yy u=Yy w/\memaddrs w=memaddrs p/\be w=be p).
assert(Get:forall u,memaddrs u=memaddrs p ->be u=be p ->Inv u ->Live u).
{ intros u Dom Byte(w&L&E&D&B).
exact(YdDJ w u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E(eq_trans Dom(eq_sym D))(eq_trans Byte(eq_sym B))L). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Get z D B).
apply(YfGB p z Inv lower outcome(proj1 M)Run Exit Time).
- intros u t E(w&L&A&Rest);exists w;exact(conj L(conj(eq_trans E A)Rest)).
- exists p;auto.
- intros site f args x body ls rt r y Wr Here At En Call Good Low Old.
assert(Dx:memaddrs x=memaddrs p)by exact(eq_trans(proj2(path_mapped _ _ _ _ M At))(eq_sym(proj2 M))).
pose proof(reached_byte_order _ _ _ _ At)as Bx.
destruct(evaluate_invariants _ _ _ _ Call)as(Dy&_&By&_).
exists y;refine(conj _(conj eq_refl(conj(eq_trans Dy Dx)(eq_trans By Bx)))).
pose proof(Get x Dx Bx Old)as L.
destruct(Y3D f Wr)as[->|[->| ->]].
+exact(Move site args x body ls rt r y Here At En Call Good Low L).
+exact(Pre site args x body ls rt r y Here At En Call Good Low L).
+exact(Emit site args x body ls rt r y Here At En Call Good Low L).
Qed.
End Step.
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
Import QG Qiz Qmh Qai Qag Qcc Qb4 Qcg QJ Qaf QT QN Qaj QbG Qav QQ Qap QdM QaK QaF Qaa Qac Qba FrameIterationWork.
Import Qah QU Qab Qe9 QgE QCb Qfn Qdm Qa4 Qfe QaX Qar Qxy Qak QFu Qay Qh8 QdV QdE Qce QcHR QdG Qq5 Qda.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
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
Import QG Qiz Qmh Qai Qag Qcc Qb4 Qcg QJ Qaf QT QN Qaj QbG Qav QQ Qap QdM QaK QaF Qaa Qac Qba FrameIterationWork.
Import Qah QU Qab Qe9 QgE QCb Qfn Qdm Qa4 Qfe QaX Qar QcHS QcHT Qxy Qak QFu Qay Qh8 QdV QdE Qce QcHR QdG Qq5 Qda.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
End QcHU.
Module QcHV.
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
Import QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ QdE QdV Qce Qbh Qrb QbXb QbD QdZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yhsg input ctxt s0 k(x y:S)child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH child ->scratchStart<=w2n floor ->YgX x child floor ->Yg5 x child rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Yg5 y child rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D start M Reach Fr Lo Fresh((Ev&Cur& (w&Empty) &base&sp&cap&fp&top0&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest) &R& (oldhp&Access) &Link)Run.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOd x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 Fr)as Bottom.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall addr,w2n addr+8<=w2n hp \/w2n child<=w2n addr ->memory y addr=memory x addr).
{ intros addr Zone.
refine(YgRb input ctxt s0 k x y child hp rv addr D M Reach Fr Ev Ptr Lim ltac:(lia)_ Run).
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
- unfold YF in Ev;unfold Ya5,YF,Ybh,Ygu.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top0;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(YbI _ _(Ybx key 10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run);assumption end.
- destruct(YdD5 x y _ _ _ _ _ _ _ _ _ _ _ _ child oldhp a b hp R Ptr Access Link Dom Byte(fun addr Bound0 _=>Keep addr(or_introl Bound0)) (fun i I=>Fields i ltac:(lia)))as(A&L).
split;[|split;[exists hp;exact A|exact L]].
refine(YVH x y _ _ _ _ _ _ _ _ _ _ _ _ hp top R Ptr Stop Align Span _ _ Dom Byte(fun addr H=>Keep addr(or_introl H))).
+exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
+exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
Qed.
End QcHV.
Module QcHW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbH QT QU QRg Qdk QQ Qaw QJe QN QaY Qay QiY.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import Ast.
Import Parameters.
Import QbHb QbUC QbUE QJ.
Import ListNotations.
Import Qdu Qag QbU.
Definition Yhsh:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"u256_lt";"acct_copy";"u256_sub";"jset";"set_account";"u256_is_zero";"acct_is_empty";"htab_item";"htab_del";"jdel";"destroy_storage";"destroy_account";"modify_state_commit";"u256_add"].
Definition Yhsi:=Eval vm_compute in fold_left Yqn Yhsh storage_seed.
Lemma YgTu:arena_check Yhsi(Yi guestFn_move_ether)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhsj {F}(s t:state 64 F)sp v:mapped s ->YlP sp(globals s) ->evaluate(Yi guestFn_move_ether,s)=(Some(panSem.Return v),t) ->YlP sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoE Yqn(@YsC(YlP sp)F) (@YCP(YlP sp)(YUm sp)F)Yhsh storage_seed(YfhU sp))as Env.
exact(YpQ _(YUm sp)_ Env _ YgTu s t _ M Sp Run Logic.I).
Qed.
Definition Yhsk:=List.map strlit["ev";"cur_cont";"frame_mem_ptr";"evm_empty"].
Definition move_names:=Eval vm_compute in Ydx(call_closure 5000[](Qdu.callees(Yi guestFn_move_ether))).
Lemma Yhsl:forallb(fun key=>forallb(entry_ok key move_names)(functions guestAst) &&keeps_key key move_names(Yi guestFn_move_ether))Yhsk=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhsm {F}(s t:state 64 F)r:code s=Yh ->evaluate(Yi guestFn_move_ether,s)=(r,t) ->forall key,List.In key Yhsk ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)Yhsl key K)as H;apply andb_true_iff in H as(A&B).
exact(Yar key move_names A(Yi guestFn_move_ether,s)C B r t Run).
Qed.
End QcHW.
Module QcHX.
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
Import QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ QbeF Qe0 Qw2 Q5J Qj8 QYG QkT QjW Qaf QcR QdT Qfb Qci Qbu QcHV QdV QcHS Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcHW Qce QdZ QbD.
Theorem Yhsn {F}(en x t:state 64 F)ev rec site args body ls rt r:mapped en ->YH ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->YwM en cell) ->reached prologue en site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->Ya5 x ev rec ->Ya5 t ev rec.
Proof.
intros M Fr Gap Cells At Here Enter Run Flow(Ev&R& (w&E) &base&sp&cap&fp&top&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x t(strlit "move_ether")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Fn:body=Yi guestFn_move_ether)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)Enter);reflexivity).
subst body.
pose proof(Yhsm(set_locals ls(dec_clock x))t _(proj1 Mx)Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Fields:forall i,i<=232 ->Yj t ev i=Yj x ev i).
{ intros i H;unfold Yj;refine(Cells _ _ site x args _ ls rt At Here Enter _ t Run Flow).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Ev;unfold Ya5,YF,Ybh,Ygu.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
4:exact(Yhsj(set_locals ls(dec_clock x))t top rv Mx Top Run).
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
Import QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ QbeF Qe0 Qw2 Q5J Qj8 QYG QkT QjW Qaf QcR QdT Qfb Qci Qbu QcHV QdV QcHS Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcHW Qce QdZ QbD.
Import QcHX QdE QaI QhF Qb5 Qby Qaq QeQ.
Section Move.
Context {F:Type} (en:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition Yhso:=forall site args x ls rt rv y,YN site(strlit "move_ether")args ->reached prologue en site x ->QJ.entry_call x(strlit "move_ether")args(Yi guestFn_move_ether)ls rt ->evaluate(Yi guestFn_move_ether,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->lower<=clock y ->Yg5 x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yao y bs pl rows n bo arr tx log builder msg fence first/\
(forall i,i=152 \/i=160 ->Yj y msg i=Yj x msg i) /\
forall base len addr,(YZ a base len \/YZ b base len) ->YB base len addr ->memory y addr=memory x addr.
Theorem Yhsp:mapped en ->YH ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->YwM en cell) ->Yhso ->Yhse en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "move_ether").
Proof.
intros M Fr Gap Cells Regions site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x y(strlit "move_ether")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Fn:body=Yi guestFn_move_ether)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)Enter);reflexivity).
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
split;[exact(Yhsn en x y ev rec site args _ ls rt _ M Fr Gap Cells At Here Enter Run Flow Stack)|].
refine(conj Tables(conj _ _)).
- exists floor;unfold YeV;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+exact(Yeq x y floor a Ra Dom Byte(fun p n c S=>Keep p n c(or_introl S))).
+exact(Yeq x y floor b Rb Dom Byte(fun p n c S=>Keep p n c(or_intror S))).
- unfold Ybg;rewrite !C,!H by auto;exact Links.
Qed.
End Move.
End QcHY.
Module QcHZ.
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
Import QG Qiz Qmh Qai Qag Qcc Qb4 Qcg QJ Qaf QT QN Qaj QbG Qav QQ Qap QdM QaK QaF Qaa Qac Qba FrameIterationWork.
Import Qah QU Qab Qe9 QgE QCb Qfn Qdm Qa4 Qfe QaX Qar QcHS QcHT Qxy Qak QFu Qay Qh8 QdV QdE Qce QcHR QdG Qq5 Qda.
Import List.
Import ListNotations.
Import QcHU QdF Qej Qey Qer.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
End QcHZ.
Module QcHa.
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
Import QG Qiz Qmh Qai Qag Qcc Qb4 Qcg QJ Qaf QT QN Qaj QbG Qav QQ Qap QdM QaK QaF Qaa Qac Qba FrameIterationWork.
Import Qah QU Qab Qe9 QgE QCb Qfn Qdm Qa4 Qfe QaX Qar QcHS QcHT Qxy Qak QFu Qay Qh8 QdV QdE Qce QcHR QdG Qq5 Qda.
Import List.
Import ListNotations.
Import QcHU QdF Qej Qey Qer QcHY QcHZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
End QcHa.
Module QcHb.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbd QcK Qa9 Qbh QaI QN Qaq Qas Qae Qbq QaW Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import QaQ QbkA QhF Qb5 Qb9 Qby Qap QZ QY.
Import List.
Import ListNotations.
Lemma Yhsq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yao s bs pl rows n bo arr tx log builder msg fence first ->YeV s floor child a b ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->
(forall hp,Yo s hp ->YguI s t bs tx msg hp owns) ->forall base len addr,(YZ a base len \/YZ b base len) ->YB base len addr ->memory t addr=memory s addr.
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
assert(Aeq:a=account)by(exact(Ya8 s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Ya8 s floor hp b storage(proj1 Rb)Bready Pb)).
rewrite Aeq,Beq;intros base len addr[Seg|Seg]Word.
- exact(Keep account base len addr Ia Seg Word).
- exact(Keep storage base len addr Ib Seg Word).
Qed.
End QcHb.
Module QcHc.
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
Import Qix Qkp QT QxU Qss Qci Qav Qax Qsc Qaj QaM QaU QVD QQ Qai Qcw QfR QRP Qaf Qao QJ QN QG Qj1 Qae Qau Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Definition Yhsr(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")
|_=>false end.
Example pre_watch_checks:forallb(YaG Yhsr Yl4)(functions guestAst)=true/\
forallb(YaG Yhsr Yjn)(functions guestAst)=true/\
excludes_site Yhsr Yjn Yf3=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma Yhss:Yqq(Yi guestFn_run_precompile).
Proof. unfold Yqq,YbL7;intros k I;cbn[YIz map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yhst:complete_pairs(Yi guestFn_run_precompile)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhsu input ctxt s0 k lower site x args body ls rt r y hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->Yo x hp ->w2n hp<=w2n Yz ->exists top,Yo y top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz.
Proof.
intros D start U P At Here Entry Run Flow Time Ptr Lim.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YYn x y _ args body ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Entry(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&Stop&Span).
assert(Fn:body=Yi guestFn_run_precompile)by(rewrite(Qci.entry_body x _ _ _ _ _ C Entry);reflexivity).
subst body.
assert(Edge:child_run site x(Yi guestFn_run_precompile)(set_locals ls(dec_clock x))).
{
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Entry. }
destruct pre_watch_checks as(C1&C2&C3).
assert(Ar:Y8 x).
{ refine(YkO Yhsr start x site lower C1 C2 eq_refl eq_refl C3 _ _ M(Yae _ _ _ D)U P _ At _).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(evaluate_clock _ _ _ _ Run)(YAr _ _ _ _ Edge))). }
destruct(YgBZ input ctxt s0 k lower _ y _ r D U P(reached_child _ _ _ _ _ _ At Edge)Yhss Yhst Run Flow Time
ltac:(destruct Ar as(h&f&sp&T);exists h,f,sp;exact T))as(h&fp&sp& (Hh&_) &_&_&_&_&_&Ah&_).
rewrite Stop in Hh;injection Hh as<-;exists top;auto.
Qed.
End QcHc.
Module QcHd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QY Qag Qci QZ QbD Qap QaF QR7 QaU QnA QdZ QgI Qce Qao QJ QN QG.
Open Scope N_scope.
Local Opaque Yh evaluate.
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
Definition Yhsv:=List.map strlit["add_sat";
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
Fixpoint pre_eq(x y:list ascii):bool:=match x,y with|[],[]=>true|h::xs,k::ys=>if Ascii.eqb h k then pre_eq xs ys else false|_,_=>false end.
Definition pre_names(f:mlstring):=existsb(fun g=>pre_eq(explode f)(explode g))Yhsv.
Lemma Yhsw:forallb(fun key=>forallb(entry_ok key pre_names)(functions guestAst) &&keeps_key key pre_names(Yhh))pre_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhsx {F}(s t:state 64 F)r:code s=Yh ->evaluate(Yhh,s)=(r,t) ->forall key,List.In key pre_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)Yhsw key K)as H;apply andb_true_iff in H as(A&B).
exact(Yar key pre_names A(Yhh,s)C B r t Run).
Qed.
Local Opaque guestAst Yh evaluate.
Theorem Yhsy input ctxt s0 k site x child rec args b ls rt outcome y:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->code x=Yh ->reached QG.entry_call(set_clock k s0)site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->Ya5 x child rec ->YH child ->evaluate(b,set_locals ls(dec_clock x))=(outcome,y) ->Yaf outcome ->Ya5 y child rec.
Proof.
intros D Code At Call Entry(Active&Cur& (w&E) &base&sp&cap&fp&top&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest)Fr Run Flow.
assert(Body:b=Yhh).
{ rewrite(Qci.entry_body x _ _ _ _ _ Code Entry);reflexivity. }
subst b.
pose proof(Yhsx(set_locals ls(dec_clock x))y outcome Code Run)as Keep.
assert(Fields:forall off,off=8 \/off=16 \/off=232 ->Yj y child off=Yj x child off).
{ intros off Off.
assert(Above:scratchStart<=w2n(child+n2w off)%w).
{ destruct Fr as(Bottom&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YfHy input ctxt s0 k site x args ls rt child(child+n2w off)%w
outcome y D At Call Entry Active Fr Above(or_intror(ex_intro _ off(conj(or_intror Off)eq_refl)))
(Y1O _ Above)Run Flow). }
unfold YF in Active;unfold Ya5,YF,Ybh,Ygu.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End QcHd.
Module QcHe.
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
Import QaA Qar QhF Qb5 Qci QZ Qap Qaj QaU QcHS QdV QQ Qai QgI QdG Qaf Qao QJ Qby Qaa QcHb QbkA QN Qaq Qas QG QcHc QbNv QcHd Qae QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Pre.
Context(en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition Yhsz:=forall site args x ls rt r y hp,YN site(strlit "run_precompile")args ->reached prologue en site x ->QJ.entry_call x(strlit "run_precompile")args Yhh ls rt ->evaluate(Yhh,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->Yg5 x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yo x hp ->YguI x y bs tx msg hp(YS bs pl rows n bo arr tx log builder fence first).
Theorem Yht0 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->YH ev ->Yhsz ->Yhse en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "run_precompile").
Proof.
intros D start U P Reach Fr Cells site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(Yn _ _ _ _ _ _ Reach At)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Rx)as Cx.
assert(Fn:body=Yhh)by(rewrite(Qci.entry_body x _ _ _ _ _ Cx Enter);reflexivity).
subst body.
pose proof Live as(Stack&Tables& (floor&Pa&Pb&Wa&Wb&Ra&Rb&Apart) &Links).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(Cells site args x ls rt r y hp Here At Enter Run Flow Time Live Ptr)as Frame.
pose proof(Yhsq x y bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Apart)))))) (proj1 Links)(proj2 Links)
(fun h H=>Cells site args x ls rt r y h Here At Enter Run Flow Time Live H))as Keep.
destruct(Yhsu input ctxt s0 k lower site x args _ ls rt r y hp D U P Rx Here Enter Run Flow Time Ptr Lim)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yhsx(set_locals ls(dec_clock x))y r Cx Run)as Keys.
assert(C:forall i,i=168 \/i=176 ->Yaa(memory y)ev i=Yaa(memory x)ev i).
{ intros i H;unfold Yaa;f_equal;exact(Yg1R input ctxt s0 k site x ev args _ ls rt r y i D Rx Here Enter(proj1 Stack)Fr H Run Flow). }
assert(H:forall i,i=152 \/i=160 ->Yaa(memory y)msg i=Yaa(memory x)msg i).
{ intros i I;unfold Yaa;f_equal;apply(proj1 Frame);right;right;unfold YB.
destruct Tables as(h&_&_&_&_&_&_&_&_&_&Top&First&_).
pose proof(w2n_lt h);rewrite Yq by lia;lia. }
split;[exact(Yhsy input ctxt s0 k site x ev rec args _ ls rt r y D Cx Rx Here Enter Stack Fr Run Flow)|].
refine(conj(YguJ x y _ _ _ _ _ _ _ _ _ _ _ _ hp top Tables Ptr Stop Align Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte Frame)(conj _ _)).
- exists floor;unfold YeV;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+exact(Yeq x y floor a Ra Dom Byte(fun p n c S=>Keep p n c(or_introl S))).
+exact(Yeq x y floor b Rb Dom Byte(fun p n c S=>Keep p n c(or_intror S))).
- unfold Ybg;rewrite !C,!H by auto;exact Links.
Qed.
End Pre.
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
Import Qar QY Qxy QU Qap QcHa QaX QdE Qfn QaK Qdm Qai QdG Qce QJ Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHY QcHe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
End QcHf.
Module QcHg.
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
Import QaA Qar QhF Qb5 Qci QZ Qap Qaj QaU QcHS QdV QQ Qai QgI QdG Qaf Qao QJ Qby Qaa QcHb QbkA QN Qaq Qas QG QcHc QbNv QcHd Qae QeQ QcHe QqS QbeJ QcR Qbh QaI Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Pre.
Context(en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Theorem Yht1 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)prologue en ->YH ev ->Yhsz en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D Root Fr site args x ls rt r y hp Here At Enter Run Flow Time(Stack&Tables&_)Ptr.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Tables as(h&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory y addr=memory x addr).
{ intros addr Above Below.
exact(YghJ input ctxt s0 k en(set_locals ls(dec_clock x))ev bs hp addr r y D Root Visit(proj1 Stack)Fr Bs Ptr Lim Above Below Run Flow). }
split.
- intros addr[[L E]|[[L E]|[L E]]];apply Keep;lia.
- intros old' fresh' warm' _ _ _ Group row base len addr I Seg[Low End].
destruct(proj1 Group row I)as(Ready&Apart).
pose proof(Yki bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yet6 x hp row bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
destruct Ready as(Base&Width&Wide&Rep).
destruct(Ycw x hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Upper).
apply Keep;lia.
Qed.
End Pre.
End QcHg.
Module QcHh.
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
Import Qar QY Qxy QU Qap QcHa QaX QdE Qfn QaK Qdm Qai QdG Qce QJ Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHY QcHe QcHf QcHg.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
End QcHh.
Module QcHi.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qd6 Qac Qae Qad.
Open Scope N_scope.
Import QaR Qae QVK Qn0 Qm3.
Import QKp QbXV QCu.
Lemma Yht2 {F}(x:state 64 F)bs tx msg fence first owns fence' first' hp:Y7 x bs tx msg fence first owns ->Yo x hp ->w2n tx+72<=w2n fence' ->w2n fence'<=w2n msg ->w2n msg+176<=w2n first' ->w2n first'+88<=w2n hp ->Y7 x bs tx msg fence' first' owns.
Proof.
intros(h&os&fs&ws&H&Al&Max&BsTx&_&_&_&_&Rest)Ptr A B C D.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists hp,os,fs,ws;exact(conj Ptr(conj Al(conj Max(conj BsTx(conj A(conj B(conj C(conj D Rest)))))))).
Qed.
End QcHi.
Module QcHj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Import Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
Import Qac QQd Q4w Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(Ydch en caller site args msg(proj1 M)At Here(YW1 en ev msg E(Ycg en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydcc en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(Ydqt caller _ _ from(Ybe _ _ _ _ Msg)A)
|exact(Ydqt caller _ _ to(Ybe _ _ _ _ Msg)B)].
Qed.
Import Qbh QbYl QcHi Qey QaA QaI.
End QcHj.
Module QOF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qax Qak Qde Qbj Qdu Qaw Qj8 QdG Qaf Qao QJ QbE QN.
Import extra.
Import Q9P Qach QGz Qj4.
Open Scope N_scope.
Local Definition move_site(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qdu.callees Ykq).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.
Local Example no_move_away_from_transfer_branch:forallb(YaG move_site dispatch_name)(functions guestAst)=true/\
excludes_site move_site dispatch_name Ykq=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example prologue_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq)).
Proof. reflexivity. Qed.
Local Definition transfer_guard:exp 64:=Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match YuR with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:YuR=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.
Local Opaque evaluate Yh.
Local Lemma zero_test_entry {F}(s:state 64 F)body ls rt:code s=Yh ->QJ.entry_call(set_var(strlit "v")YJi s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->body=Yi guestFn_u256_is_zero/\FLOOKUP ls(strlit "a")=Some YJi.
Proof.
intros C(vs&Args&Lookup&_).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")YJi s))[Var Local(strlit "v")]=Some[YJi]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yi guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _;split;reflexivity|discriminate Lookup].
Qed.
Local Lemma Yht3 {F}(s caller:state 64 F)site:code s=Yh ->eval s Yd9y=Some YJi ->reached guarded_transfer s site caller ->move_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_move_away_from_transfer_branch as(Closed&_).
destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb[One;One;One;One])Yd9y(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s Yd9y=Some _|-_=>rewrite V in Eq;injection Eq as<- end.
destruct(Ya2 _ _ _ _ Rest)as[(<- & <-)|(p&u&Edge&Within)];[discriminate Move|].
cbv beta iota delta[guarded_transfer YuR prologue guestFn_frame_prologue Yi body]in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &_)end.
pose proof(YaU move_site dispatch_name Closed(Yi guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")YJi s)))site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &Arg)end.
match goal with E:evaluate(Yi guestFn_u256_is_zero,?st)=_|-_=>rewrite(Yd9z st Arg)in E;injection E as<- <- end.
destruct(Ya2 _ _ _ _ Within)as[(<- & <-)|(p' &u' &Branch&Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E;destruct(decide(strlit "z"=strlit "z"))in E;[injection E as<-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;pose proof(YaU move_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.
Theorem Yht4 {F}(en caller:state 64 F)site args ev msg:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->memaddrs en(msg+n2w 136)%w ->YiC en msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag&Field& [->|Value]).
{ exact(Yfvw en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:move_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaU move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya2 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YW1 en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ya9 _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YC2 en msg)in*.
destruct(Ya2 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya2 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s Yd9y=Some YJi).
{ unfold Yd9y;cbn[eval];rewrite(Ybe s(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached(if ?test then _ else _)_ _ _=>destruct test in After end.
+exact(Yht3 s caller site Code V After Move).
+pose proof(YaU move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaU move_site dispatch_name Closed Ykq at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End QOF.
Module QcHk.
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
Import Qar QY Qxy QU Qap QcHa QaX QdE Qfn QaK Qdm Qai QdG Qce QJ Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHY QcHe QcHf QcHg Qaf QT QcHh QcHj Qey Qj4 QOF Qao QdV Qaq Qas Qaa QQ QaF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
End QcHk.
Module QcHl.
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
Import Qar QY Qxy QU Qap QcHa QaX QdE Qfn QaK Qdm Qai QdG Qce QJ Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHY QcHe QcHf QcHg Qaf QT QcHh QcHj Qey Qj4 QOF Qao QdV Qaq Qas Qaa QQ QaF QcHk QdF Qej.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
End QcHl.
Module QcHm.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbd QcK Qa9 Qbh QaI QN Qaq Qas Qae Qbq QaW Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import QaQ QbkA QhF Qb5 Qb9 Qby Qap QZ QY.
Import List.
Import ListNotations.
Import Ql7 Qbo QaH Qm3.
Import QbkB QB4 QdE.
Lemma Yht5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YIq s t msg ->forall base len addr,(YZ a base len \/YZ b base len) ->YB base len addr ->memory t addr=memory s addr.
Proof.
intros((hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_) &
(floor&Access) &Links)(_&_&_&Keep).
destruct(YUi s hp floor ev msg old fresh warm a b _ Rows Group Access Links)as(-> &_).
destruct(Keep hp Ptr)as(stop&_&_&W).
specialize(W[a;b]Rows(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))).
intros base len addr[Seg|Seg]Word.
- exact(W a(or_introl eq_refl)base len addr Seg Word).
- exact(W b(or_intror(or_introl eq_refl))base len addr Seg Word).
Qed.
End QcHm.
Module QcHn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbXY QbYb QbXV QbYj QbXU QT QCZ QU QcR Qan Qaj Qvc Qm5 QaD QbLy QQ QbS Qa6 Qfb QbM0 Qab Qai QdT Qaf QJ Qaa QN QdC QG Qaz Qbv Qam Q1Y QKp QCu QbYe QZk QbYf.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import QbkB Qbo Qae.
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
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Import Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
Import Qac QQd Q4w Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(Ydch en caller site args msg(proj1 M)At Here(YW1 en ev msg E(Ycg en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydcc en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(Ydqt caller _ _ from(Ybe _ _ _ _ Msg)A)
|exact(Ydqt caller _ _ to(Ybe _ _ _ _ Msg)B)].
Qed.
Import Qbh QbYl QcHi Qey QaA QaI.
Import QbkB QcHn QmZ.
End QcHo.
Module QcHp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEy Qts Qb7 QxR Qa7 Qbi QeL QaT Qc9 Qag QG Qaf QJ QQ QT QN Qaz Qbv QaD QeH Qav Qaj QaI Qad QdG QmZ QdC Qm5 QY QgK Qa6 QcE.
Open Scope N_scope.
Local Opaque evaluate.
Import Qey Qan.
Import QmR.
Definition Yht6 {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,Ybv en bs pl rows n bo arr tx log builder msg fence first/\
w2n YG<=w2n bs/\Yj en msg 16=panSem.Word sender/\
Yj en msg 32=panSem.Word recipient/\
(YcL bs sender \/YiO en bs tx msg fence first sender) /\(YcL bs recipient \/YiO en bs tx msg fence first recipient) /\
Yak bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)).
Definition Yht7 {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,Ybv en bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
Yj en msg 16=panSem.Word sender/\Yj en msg 32=panSem.Word recipient/\
(YcL bs sender \/YiO en bs tx msg fence first sender) /\(YcL bs recipient \/YiO en bs tx msg fence first recipient).
Theorem Yht8 input ctxt s0 k en msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue en ->Yht7 en msg ->Yht6 en msg.
Proof.
intros D start At(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&recipient&Live&Journal&From&To&Sender&Recipient).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good prologue_requires_initialization At)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Msg&Bound&B&T&_).
destruct(YCy input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(buf&G&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
exists block,pl,rows,n,bo,arr,tx,j,builder,fence,first,sender,recipient.
split;[exact Live|split;[exact Sponge|split;[exact From|split;[exact To|split;[exact Sender|split;[exact Recipient|]]]]]].
split;[split;lia|split;[rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key|]].
split;[lia|split;[exact BeforeTx|split]].
- rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J.
- rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap.
Qed.
End QcHp.
Module QcHq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA QgJ Qbe QY QT QbLe QbLh Qb09 Qax QdI Qair QQ Qa6 Qdu Qfb Qab QdT QHS Qaf Qao QacO QJ QeI Qah QaI QN Qaq QbkB QbkE QbkD QbkC Qaz Qbv QaQ Qae Qea Qam QlH QaW QCI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yus,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Theorem Yht9 {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->YIq en caller msg.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>YIq en s msg).
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Cov;exact(YOg en s t msg Cov(YguK s t msg(f_equal fst Data)(f_equal snd Data)Dom Byte)). }
assert(Seed:P en)by exact(YguN en en msg eq_refl).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\YbZ s bs tx/\Yb1 s tx/\
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) /\
(forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,YB msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(YzR s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yj t tx off=Yj s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(YhK s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YBi s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydci clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydq _(@YbV F 10)p Good s t r(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbV F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YTK en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y07 en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
refine(YOg en z t msg(Same s z eq_refl eq_refl eq_refl Live)_).
refine(YguM z t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)storage_mark_row tab key(n2w 1)ret Tables _(or_introl(conj MemberMark Field))
(path_mapped _ _ _ _ Map Entered)T K V Run).
right;auto.
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yus z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YTK en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym9 en z clear_storage Yus(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YfuV z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(Yjw z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
exact(YOg en z t msg(Same s z eq_refl eq_refl eq_refl Live)
(YguQ z t bs pl rows n bo arr tx log builder msg fence first hp hp(YE bs)64
Tables Ptr Stop(N.le_refl _)Buffer(proj2 Order)Domain Byte Writes)).
Qed.
End QcHq.
Module QcHr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QY QT QU QZ QQ Qn0 Qkt Ql5 QaI QN Qaq Qas Qf6 QbkB QaQ Qae Qbq QaW.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import lemmas.
Local Opaque evaluate Yh.
Theorem YhtA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec dst ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YIq s t msg.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T Run.
destruct(Ybn s tx _ _ spec Tx Member)as(pre&target&post&Fresh& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(U:List.In target(front++target::tail))by apply in_elt.
pose proof(YvN s t target hp ret(proj1(proj1 Gr target U))(proj1 M)T Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(conj Domain(conj Byte(conj _ _))).
{ intros i Off;apply Keep;intros(c&k&Hit& [Lo Hi]).
assert(Owner:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
pose proof(proj2(proj1 Gr target U)_ _ c k Owner Hit)as Sep.
unfold YV in Sep;rewrite Yq in Lo,Hi by(pose proof(w2n_lt hp);lia);lia. }
intros h H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Stop:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact Ptr).
exists hp;split;[exact Stop|split;[apply N.le_refl|]].
intros ws Binding Live r InR b len a Seg Cell.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(Yhx s hp hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R.
assert(Ne:Yx target<>Yx r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yx front)(map Yx tail)(Yx target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }
apply Keep;intros(c&k&Hit& [Lo Hi]).
pose proof(proj2 Gr target r U R Ne b len c k Seg Hit)as Sep.
unfold YV in Sep;unfold YB in Cell;lia.
Qed.
End QcHr.
Module QcHs.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QSL QaD QgU QQ QQ2 Qab Qbs QJ QeI Qb00 QaI QbkB QcHr QbkE QbkD QaQ Qea QlH QaW.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem YhtB {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->YIq s t msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YXD en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yecx clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YguK s t msg(f_equal fst Early)(f_equal snd Early)Domain Byte).
- assert(Frame:Yxo s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
refine(YOg s z t msg _(YOg z last t msg _(YguN last t msg Exit))).
+exact(YguQ s z bs pl rows n bo arr tx log builder msg fence first hp stop log YJ Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia))).
+exact(YhtA z last bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab value
Tables Member Slot(path_mapped _ _ _ _ Map Seen)T Eval).
Qed.
End QcHs.
Module QcHt.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbXY QbYd QbXV QY QT QbLh QaD QQ Qa6 QHS QeI Qac Qah QaI Qaz QbLm Qbv QaQ Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Import QbkB QbkD QcHq QcHs.
Theorem YhtC {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->YIq en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfur en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YguK en t msg(f_equal fst Early)(f_equal snd Early)Domain Byte).
- destruct(YTK en caller(YIr)(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym9 en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(YOg en caller t msg _(YOg caller z t msg(YguN caller z msg Entry)
(YOg z last t msg _(YguN last t msg Exit)))).
+exact(Yht9 en caller YIr(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(YhtB en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval).
Qed.
End QcHt.
Module QcHu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbYg Qhe Qbec Qb6 QKp QT QbKu QU QaD QQ Qa6 Qab QHS QeI Qac Qah Qew QbLo QbLn QaI QN Qaq Qaz Qbv QaQ Qea QlH QaW QCI.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Import QmR QbkF QbkB QbkD QcHt.
Theorem YhtD {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")ca ->YiO en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec) /\
Yb8 en t bs tx msg fence first/\
YIq en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
Yb8 en st bs tx msg fence first/\
YIq en st msg).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Warm);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(YuW u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
exact(YOg en u v msg Warm(YguK u v msg(f_equal fst Data)(f_equal snd Data)Dom Byte)). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Warm).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YguS en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr(Yqv en u _ _ _ _ _ _ Pass CK)Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
exact(YOg en u v msg Warm KeepMessage).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgUZ u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
exact(YOg en u v msg Warm(YhtC u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
exact(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(YguN en en msg eq_refl))))))).
Qed.
End QcHu.
Module QcHv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbYg QbYh QbXV QY QT QbLi QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas Qaz Qbv QaQ Qae Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Import QbkB QbkE QcHt.
Theorem YhtE {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YIq en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
YIq en st msg).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(YOg en u v msg Cov(YguK u v msg(f_equal fst Data)(f_equal snd Data)Dom Byte)))))).
- apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yfuj en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YOg en u v msg Cov _))))).
exact(YguR en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YOg en u v msg Cov _))))).
exact(YhtC u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(YguK en en msg eq_refl eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End QcHv.
Module QcHw.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbYi QbXV QbYX QT QFt QCZ QU QaD QQ Qa6 Qab QJ QeI QaI QdC Qaz Qbv Qea QlH QaW QCI QbLq QKp QCu QbYe QZk QbYf.
Open Scope N_scope.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Import Parameters.
Import QbkB QcHv.
Theorem YhtF {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")address ->YoB tx address ->evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->YIq en t msg.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(YhtE en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx8 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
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
Import Parameters.
Import Qbe QbYg QbYj Qhe QbhQ Qbed Qbec QbYX QKp QT QCZ QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QN QdC Qaz Qbv QaQ Qea QlH QaW QCI QbLq.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Import QbkB QmR QcHu QcHw Qb6.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Import Parameters.
Theorem YhtG {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YoB tx sender \/YiO z bs tx msg fence first sender) ->
(YoB tx recipient \/YiO z bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\Yb8 z t bs tx msg fence first/\YIq z t msg.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym9 en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\
(YoB tx key \/YiO z bs tx msg fence first key)).
{ destruct(YNd en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgUE z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgUc z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))
(conj(fun X V=>proj1(proj2 Step X V))(YhtF z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run))).
- destruct(YhtD z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&Warm).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep Warm)).
Qed.
End QcHx.
Module QcHy.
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
Import Qeb QaB Qcy Qar QY QT QU Qan QZ Qaj QPA QU2 QNG QgT QOL QQ QbS Qs4 Qn5 QML Q5I Qab Qai QiQ QJ Qgl Qac Qn0 Qaa QqS QaI Qm3 QNe QN QG QbkB QbkD Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YhtH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YIq s t msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&Warm&Gr&_)H P Le D B Keep.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(conj D(conj B(conj _ _))).
- intros off[->| ->];unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg[Low End].
assert(Same:ws=warm)by(exact(Yhx s hp hp msg _ _ _ Binding Warm Live(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as(Ready&Apart).
pose proof(Yki bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yet6 s hp r bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
pose proof(YP4 s hp r base len Ready Seg).
apply Keep;lia.
Qed.
Lemma YhtI {F}(origin s t:state 64 F)(bs tx msg:word 64):Yl t=Yl s ->YIq origin s msg ->YIq origin t msg.
Proof. intros E I;exact(YOg _ _ _ _ I(YguN _ _ _ E)). Qed.
Lemma YhtJ {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:let RM:=fun x=>Yao x bs pl rows n bo arr tx log builder msg fence first in
RM s ->account_key_phase phase s tx addr ->mapped s ->Ya s(strlit "addr")addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->YIq origin s msg ->
(RM t/\YIq origin t msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run Init.
assert(Post:RM t/\YZP t tx/\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A&Hi&Fit)|Heap].
- destruct(Ydbt s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt&At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(YdcV phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt&At).
split;[exact Rt|destruct phase].
+split;[|intro E;right;exact At]. destruct At as(h&r&H&S&Tr&W&_);exists h,r;auto.
+split;[exact At|discriminate]. }
destruct Post as(R&PostIndex&Repeat).
refine(conj(conj R _)Repeat).
exact(YOg _ _ _ _ Init(YguO s t bs pl rows n bo arr tx log builder msg fence first addr R0 M K Run)).
Qed.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yao x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>YIq origin x msg).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t/\Pin t.
Lemma YhtK(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Ypq _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(YhtI origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycm s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(Yio s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7B mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcR mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(YhtI origin s mark bs tx msg Entry Init)as Pm.
pose proof(YOg _ _ _ _ Pm(YguP mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Mm Write))as Pz.
destruct(Witness before done_ ret AtWitness(Ycm marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)Read(YhtI origin marked before bs tx msg Next Pz))as(_&End).
exact(YhtI origin done_ t bs tx msg Exit End).
Qed.
Lemma YhtL(s t:state 64 F)key ret:reached root start(Yi guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmT(Yi guestFn_get_account_optional)).
destruct(YaD(YdZ 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YhtJ origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A&PhaseU).
pose proof(proj1 A)as Ru.
pose proof(YZS s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDM s u key Addr Mark)as Au.
destruct(Yya _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(YhtI origin u t bs tx msg Same(proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycm u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(YhtJ origin mark marked bs pl rows n bo arr tx log builder msg fence first key false
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM(YhtI origin u mark bs tx msg Entry(proj2 A)))as(C&_).
pose proof(YZS mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yio u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YhtK marked last key value AtBlock(proj1 C)BlockZ(YDM mark marked key AddrM MarkM)Read(proj2 C))as D.
exact(YhtI origin last t bs tx msg Exit D).
Qed.
End Account.
Theorem YhtM origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->YIq origin s msg ->YIq origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YhtL bs pl rows n bo arr tx log builder msg fence first origin(Yi guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(YOg _ _ _ _ I(YhtH x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn(proj1 Span)Dom Be Keep)).
Qed.
End QcHy.
Module QcHz.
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
Import Qjh QbYb QbqP QbYf QT QU Qan Qm5 QgB QbS Qn5 Q5I Qai QJ Qaa Qbh QaI QN QdC QG QbkB QbkD QcHy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation account:=(Yi guestFn_get_account).
Theorem YhtN input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start account s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->YcL bs key ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->YIq s t msg.
Proof.
intros D start At U P Run Time Floor Addr Range(R&Ix&_&Links).
assert(Mode:Yd6 s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(Yf5 s bs tx key Ix Mode)as(Tx&Bl).
set(Tables:=fun u:S=>Yao u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u/\YIq s u msg).
refine(proj2(YMa input ctxt initial k account s s t ret Q D At(reached_root _ _)(conj R(YguN s s msg eq_refl))_ _ _ _ Run)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh6D bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(YhtI s u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YIn u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(YOg _ _ _ _ Read(YhtH u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After(proj1 Span)Dom Byte(fun a _=>Keep a))).
- intros en last rv Here Fr Ad(L&Read)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ At Here)as Visit.
pose proof(account_key_phase_frame true s en tx key Fr Tx)as Te.
pose proof(Yio s en bs key Fr Bl)as Be.
split.
+exact(proj1(YgUW input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L _ L)).
+exact(YhtM s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L Read).
Qed.
End QcHz.
Module QcI0.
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
Import Qeb QbXs Qbbb QT QU Qan Qaj QOL QQ QbS Qab Qai QJ QnS Qaa QaI QNe QN Qas QG QaQ Qbq QaW QY Qae QbqO QbqP Qbqh QbqR Qbqk Qgl Qac Qbh QGl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QbkB QbkD QcHy.
Theorem YhtO origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->YIq origin s msg ->YIq origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(Y8w bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account_optional)s Ms(fun x=>YIq origin x msg)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init)).
- intros x y R E I;exact(YhtI origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
exact(YOg _ _ _ _ I(YguO x y bs pl rows n bo arr tx log builder msg fence first addr R Mx A Mark)).
- intros x y addr v R T Mx Kx A Mark I.
exact(YOg _ _ _ _ I(YguP x y bs pl rows n bo arr tx log builder msg fence first v R Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(YOg _ _ _ _ I(YhtH x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn(proj1 Span)Dom Be Keep)).
Qed.
End QcI0.
Module QcI1.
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
Import Qjh QbYb QbqP QbYf QT QU Qan Qm5 QgB QbS Qn5 Q5I Qai QJ Qaa Qbh QaI QN QdC QG QbkB QbkD QcHy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation account:=(Yi guestFn_get_account).
Import QcI0 QbhO QnS.
Theorem YhtP input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start account s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->YIq s t msg.
Proof.
intros D start At U P Run Time Floor Addr Tx Bl(R&Ix&_&Links).
set(Tables:=fun u:S=>Yao u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u/\YIq s u msg).
refine(proj2(YMa input ctxt initial k account s s t ret Q D At(reached_root _ _)(conj R(YguN s s msg eq_refl))_ _ _ _ Run)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh6D bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(YhtI s u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YIn u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(YOg _ _ _ _ Read(YhtH u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After(proj1 Span)Dom Byte(fun a _=>Keep a))).
- intros en last rv Here Fr Ad(L&Read)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ At Here)as Visit.
pose proof(YnK s en tx 8 20 key Fr Tx)as Te.
pose proof(YnK s en bs 72 20 key Fr Bl)as Be.
split.
+exact(proj1(YgpR input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L _ L)).
+exact(YhtO s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L Read).
Qed.
End QcI1.
Module QcI2.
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
Import Qjh QbXY QbXV Qhe Qbef QbXU QCu QbhO QKp QT QU Qax Qan Qco QbL Qvc QbS Qfl Qai QfE Qaf QJ Qah Qcn Qaa QN QdC QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QmR.
Theorem YhtQ input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yi guestFn_get_account in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->YiO s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\YrT s t bs tx msg fence first/\YgRG s t tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\YrT s u bs tx msg fence first/\YgRG s u tx msg).
refine(YMa input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I(conj(YvM s s bs tx msg fence first eq_refl)(YgRI s s tx msg eq_refl)))_ _ _ _ Call).
- intros u w Frame(L&Own&Msg).
split;[exact(Yel u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
exact(conj(Yqg s u w bs tx msg fence first Own(YvM u w bs tx msg fence first Frame))
(YgRH s u w tx msg Msg(YgRI u w tx msg Frame))).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Own&Msg)F.
pose proof(Yse u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)as Post.
split;[exact Post|split;[exact(Yqg s u w bs tx msg fence first Own(Yxy u w bs tx msg fence first hp next F))|]].
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
exact(YgRH s u w tx msg Msg(YgRK u w bs pl rows n bo arr tx log builder msg fence first hp Live(proj1 Post)Before Dom Byte(fun a _=>Keep a))).
- intros en last rv At Fr Ad(L&Own&Msg)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YguE en bs tx msg fence first ca(Yqv s en _ _ _ _ _ _(fun X V=>proj1(Own X V))Key)
(proj1(proj2 L)))as(Tx&Bl).
destruct(Ygi9 input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New&Words).
split;[exact New|split].
+exact(Yqg s en last bs tx msg fence first Own(YgpR input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L))).
+exact(YgRH s en last tx msg Msg(proj2(YgpQ input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)))).
Qed.
End QcI2.
Module QcI3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbXY QbYb QbXV QbhP Qhe QbhR Qbf3 QbXU QbYf QCu Qb6 QKp QT QCZ QU QcR Qan Qaj Qvc Qm5 QaD QQ QbS Qa6 Qfb QbM0 Qab Qai QdT Qaf QJ Qaa QN QdC QG Qaz Qbv Qam Q1Y.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import Qbo Qae QbkB QbkD QmR QcHx QcHz QcI1 QcI2.
Theorem YhtR input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiO en bs tx msg fence first sender) ->
(YcL bs recipient \/YiO en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->R fin/\Yb8 en fin bs tx msg fence first/\YIq en fin msg.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ Yb8 en x bs tx msg fence first/\YIq en x msg).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(Yfvf en fin P value M(conj Live(conj(fun X V=>V) (YguN en en msg eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Pass&Word).
refine(conj(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)(conj _ _)).
+intros X V;exact(proj1(YgRS x y bs tx msg fence first Same Domain Byte X(Pass X V))).
+exact(YOg en x y msg Word(YguK x y msg(f_equal fst Same) (f_equal snd Same)Domain Byte)).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Pass&Word)Frame Upper _ _.
refine(conj(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)(conj _ _)).
+intros X V;exact(proj1(Yxy x y bs tx msg fence first hp top Frame X(Pass X V))).
+refine(YOg en x y msg Word(YguL x y msg hp top Frame _)).
destruct Tables as(h&_&_&_&Ptr&_&_&_&_&_&End&Limit&_).
unfold Yo in Ptr;rewrite(table_heap_before _ _ _ _ Frame)in Ptr;injection Ptr as<-;lia.
- intros site args Here x body ls rt r y At(Tables&Pass&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb8 en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(Pass X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/YiO z bs tx msg fence first key)).
{ destruct(YRG en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yqv en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yqv en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Yb8 z y bs tx msg fence first/\YIq z y msg).
{ destruct Safe as[K|K].
- destruct(Y0x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
exact(conj Post(conj Own(YhtN input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz))).
- destruct(YhtQ input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
destruct(YguE z bs tx msg fence first key K(proj1(proj2 Tz)))as(Tx&Bl).
exact(conj Post(conj(fun X V=>proj1(Own X V))(YhtP input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr Tx Bl Tz))). }
destruct Out as(Post&Own&Warm).
exact(conj Post(conj(fun X V=>Own X(Oz X V))(YOg en x y msg Word(YOg x z y msg(YguN x z msg eq_refl)Warm)))).
- intros u last rv Seen(Ready&Pass&Word)Run.
assert(Lift:forall key,YcL bs key \/YiO en bs tx msg fence first key ->YoB tx key \/YiO u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yqv en u _ _ _ _ _ _ Pass K)]. }
destruct(YhtG en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Own&Upper).
exact(conj New(conj(fun X V=>Own X(Pass X V))(YOg en u last msg Word Upper))).
Qed.
End QcI3.
Module QcI4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Import Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
Import Qac QQd Q4w Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(Ydch en caller site args msg(proj1 M)At Here(YW1 en ev msg E(Ycg en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydcc en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(Ydqt caller _ _ from(Ybe _ _ _ _ Msg)A)
|exact(Ydqt caller _ _ to(Ybe _ _ _ _ Msg)B)].
Qed.
Import QbYl Qey QaA.
Import QbkB QcHn QmZ.
Import QmR QcI3 QcHp QcHi Qb6 QEG QaI Qbh QaR Qae.
Lemma YhtS {F}(x y:state 64 F)bs tx msg fence first owns fence' first' other:YIq x y msg ->Yb8 x y bs tx msg fence first ->Y7 x bs tx msg fence first owns ->Y7 x bs tx msg fence' first' other ->Y7 y bs tx msg fence' first' other.
Proof.
intros(_&_&_&Cov)Rel(hp&_&_&_&Ptr&_&_&_&T&Fm&M&B&_)X.
pose proof X as(h&_&_&_&H&_&_&_&T' &Fm' &M' &B' &_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(Cov hp Ptr)as(stop&Stop&Span&_).
pose proof(Yht2 x bs tx msg fence' first' other fence first hp X Ptr T Fm M B)as Y.
exact(Yht2 y bs tx msg fence first other fence' first' stop(Rel other Y)Stop T' Fm' M' ltac:(lia)).
Qed.
Theorem YhtT input ctxt s0 k lower en ev msg site args x ls rt rv y
bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Yht7 en msg ->YN site(strlit "move_ether")args ->reached prologue en site x ->QJ.entry_call x(strlit "move_ether")args move ls rt ->evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->lower<=clock y ->Yao x bs pl rows n bo arr tx log builder msg fence first ->Yao y bs pl rows n bo arr tx log builder msg fence first/\
YIq x y msg.
Proof.
intros D start U P Pro Ev Fr Msg Index Here Visit Enter Run T Original.
destruct(Yht8 input ctxt s0 k en msg D Pro Index)as(block&pl' &rows' &n' &bo' &arr' &transaction&journal&builder' &fence' &first' &sender&recipient&Live&Sponge&From&To&SR&RR&Order&Buffer&Before&After&Journal&Cap).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en x site args move ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8j en x site args move ls rt ev msg sender recipient Me Visit Here Ev(Ycg en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(_&Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock x))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs x=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(J:FLOOKUP(globals m)(strlit "journal")=Some(ValWord journal))by(now rewrite G).
assert(Buf:FLOOKUP(globals m)sk_key=Some(ValWord(YE block)))by(now rewrite G).
assert(Cap':FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(now rewrite G).
assert(Lift:forall key,YcL block key \/YiO en block transaction msg fence' first' key ->YcL block key \/YiO m block transaction msg fence' first' key).
{ intros key[K|K];[now left|right;refine(Yqv en m _ _ _ _ _ _ _ K)].
intros X H;exact(YSB en m _ _ _ _ _ X H Same Dom(reached_byte_order _ _ _ _ Visit)). }
destruct(YhtR input ctxt s0 k m y rv lower block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' sender recipient D At Initial U P Run T Sponge Sender Recipient(Lift _ SR)(Lift _ RR)Order Buf Before After J Cap')as(_&Pass&Warm).
pose proof(proj1 Initial)as(_&_&_&_&_&_&_&_&_&_&_&_&B&Tx&_).
pose proof Original as(hp&_&_&_&H&A&L&_&_&_&_&_&B0&Tx0&_).
change(globals m)with(globals x)in B,Tx;rewrite B0 in B;rewrite Tx0 in Tx;injection B as<-;injection Tx as<-.
split.
- refine(YhtS m y bs tx msg fence' first'
(YS bs pl' rows' n' bo' arr' tx journal builder' fence' first')fence first(YS bs pl rows n bo arr tx log builder fence first)Warm Pass(proj1 Initial)_).
exact(YVH x m _ _ _ _ _ _ _ _ _ _ _ _ hp hp Original H H A(conj(N.le_refl _)L)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
- exact(YOg x m y msg(YguK x m msg eq_refl eq_refl eq_refl eq_refl)Warm).
Qed.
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
Import Qar QY Qxy QU Qap QcHa QaX QdE Qfn QaK Qdm Qai QdG Qce QJ Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHY QcHe QcHf QcHg Qaf QT QcHh QcHj Qey Qj4 QOF Qao QdV Qaq Qas Qaa QQ QaF QcHk QdF Qej QcHl QcHm QcHo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcHp QcI4 QbkB.
End QcI5.
Module QcI6.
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
Import QG QT QN QJ Qaf Qab QQ Qaj Qav QbG Qfe Qw3 Q2q QvS Qai QbE Qau QjL QAl QdL Qe9 QV1 QiW QbD QY QbC QcH QCb QU QZ QaK QbB QlW QdG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qap Qgp.
Definition opened_child_layout {F}(t:state 64 F)child:=YH child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Import QacL QY QaF.
Theorem YhtU input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls rt ->evaluate(Yfv,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall m,Ya x(strlit "msg")m ->Yj t child 112=panSem.Word m/\w2n m+176<=scratchStart/\
YF t child/\exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yfv en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWU en t _ Run)as Strict.
pose proof(Y3I start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ Site),Ybpv in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Yfh v(eq_sym Shape))as[msg ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&msg&Arg&Msg).
destruct(YbdY start x msg C Site Arg)as(proc&Clock&At&Ptr&_).
assert(Ord:clock en<=clock x)by(unfold en;cbn[clock set_locals dec_clock set_clock];lia).
pose proof(YcST start proc msg(lower+1)M(YL3 start(lower+1)M B U P)ltac:(lia)At Ptr)as Extent.
pose proof(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
intros m Mx;unfold Ya in Mx,Arg;rewrite Mx in Arg;injection Arg as<-.
destruct(Yd9J en t parent(n2w 0)m _ Me Arena Extent Ev Cur Kind Msg Run)as(ev&rec&E&Active&Current&Gap&Cells&Value&_).
injection E as<-;exact(conj Value(conj Extent(conj Active(ex_intro _ rec(conj Current Gap))))).
Qed.
End QcI6.
Module QcI7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yh guestAst.
Import QaqV QaF Qacn QdH QaA5 Qbl Qaj Qaa QaM Qai Qau QbS.
Import QaK Qga Q0c QNz Qk1 QmL QbAM QX5 Qak7 Qe2 QdF QZp Qi0 QqG QKd QtK QaEr QaF3 QbY QPW QJ Qao Qn3 QZ Qav Qacm Qbn Qah.
 
Import Qej QoH Qn4.
Import QazO Qfe QCb QcI6 Qe9 QgE Qce QaE Qat QcZ.
Import Qad QmR QcHp Qvc Qbo Qae QCu Qbg QdC Qm5 Qac.
Lemma YhtV {F}(s en:state 64 F)msg:globals en=globals s ->memaddrs en=memaddrs s ->be en=be s ->
(forall a,w2n a+8<=scratchStart ->memory en a=memory s a) ->Yht7 s msg ->Yht7 en msg.
Proof.
intros G D B Keep(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&recipient&
(R&Ix&Fl&Links) &J&From&To&SR&RR).
pose proof R as(hp&old&fresh&warm&Ptr&A&Limit&_&_&_&Mf&Fh&_).
assert(Frame:table_heap_frame s en hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite G|exact A|split;[apply N.le_refl|exact Limit]|now rewrite G|now rewrite G|exact D|exact B|].
intros q Low;apply Keep;change(w2n Yz)with scratchStart in Limit;lia. }
assert(Lift:forall key,YcL bs key \/YiO s bs tx msg fence first key ->YcL bs key \/YiO en bs tx msg fence first key).
{ intros key[K|K];[now left|right;refine(Yqv s en _ _ _ _ _ _ _ K)].
intros X H;exact(proj1(Yxy s en bs tx msg fence first hp hp Frame X H)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,recipient.
refine(conj(Yse s en bs pl rows n bo arr tx log builder msg fence first hp hp R Ix Fl Links Frame)
(conj _(conj _(conj _(conj(Lift _ SR)(Lift _ RR)))))).
- now rewrite G.
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact From|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact To|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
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
Import Qar QY Qxy QU Qap QcHa QaX QdE Qfn QaK Qdm Qai QdG Qce QJ Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHY QcHe QcHf QcHg Qaf QT QcHh QcHj Qey Qj4 QOF Qao QdV Qaq Qas Qaa QQ QaF QcHk QdF Qej QcHl QcHm QcHo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcHp QcI4 QbkB QcI5 QcI7 Qbf Qbg.
End QcI8.
Module QcI9.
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
Import Qar QY Qxy QU Qap QcHa QaX QdE Qfn QaK Qdm Qai QdG Qce QJ Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHY QcHe QcHf QcHg Qaf QT QcHh QcHj Qey Qj4 QOF Qao QdV Qaq Qas Qaa QQ QaF QcHk QdF Qej QcHl QcHm QcHo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcHp QcI4 QbkB QcI5 QcI7 Qbf Qbg QQB QaU Q9h QgI Qbe QcD Qdj QdN Qbu QQ7 Qap Qd5 QaG QaL Qak QY QU Qcc Qag Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Import QaqV QaF Qacn QdH QaA5 Qbl Qaj Qaa QaM Qai Qau QbS.
Import QaK Qga Q0c QNz Qk1 QmL QbAM QX5 Qak7 Qe2 QdF QZp Qi0 QqG QKd QtK QaEr QaF3 QbY QPW QJ Qao Qn3 QZ Qav Qacm Qbn Qah.
 
Import Qej QoH Qn4.
Import QazO Qfe QCb QcI6 Qe9 QgE Qce QaE Qat QcZ.
Import QcI8.
End QcI9.
Module QcIA.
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
Import Qar QY Qxy QU Qap QcHa QaX QdE Qfn QaK Qdm Qai QdG Qce QJ Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHY QcHe QcHf QcHg Qaf QT QcHh QcHj Qey Qj4 QOF Qao QdV Qaq Qas Qaa QQ QaF QcHk QdF Qej QcHl QcHm QcHo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcHp QcI4 QbkB QcI5 QcI7 Qbf Qbg QQB QaU Q9h QgI Qbe QcD Qdj QdN Qbu QQ7 Qap Qd5 QaG QaL Qak QY QU Qcc Qag Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Import QaqV QaF Qacn QdH QaA5 Qbl Qaj Qaa QaM Qai Qau QbS.
Import QaK Qga Q0c QNz Qk1 QmL QbAM QX5 Qak7 Qe2 QdF QZp Qi0 QqG QKd QtK QaEr QaF3 QbY QPW QJ Qao Qn3 QZ Qav Qacm Qbn Qah.
 
Import Qej QoH Qn4.
Import QazO Qfe QCb QcI6 Qe9 QgE Qce QaE Qat QcZ.
Import QcI8 QcI9 QZK Quk.
End QcIA.
Module QcIB.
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
Import Qar QY Qxy QU Qap QcHa QaX QdE Qfn QaK Qdm Qai QdG Qce QJ Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHY QcHe QcHf QcHg Qaf QT QcHh QcHj Qey Qj4 QOF Qao QdV Qaq Qas Qaa QQ QaF QcHk QdF Qej QcHl QcHm QcHo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcHp QcI4 QbkB QcI5 QcI7 Qbf Qbg QQB QaU Q9h QgI Qbe QcD Qdj QdN Qbu QQ7 Qap Qd5 QaG QaL Qak QY QU Qcc Qag Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Import QaqV QaF Qacn QdH QaA5 Qbl Qaj Qaa QaM Qai Qau QbS.
Import QaK Qga Q0c QNz Qk1 QmL QbAM QX5 Qak7 Qe2 QdF QZp Qi0 QqG QKd QtK QaEr QaF3 QbY QPW QJ Qao Qn3 QZ Qav Qacm Qbn Qah.
 
Import Qej QoH Qn4.
Import QazO Qfe QCb QcI6 Qe9 QgE Qce QaE Qat QcZ.
Import QcI8 QcI9 QZK Quk QcIA.
End QcIB.
Module QcIC.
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
Import QkL QbZc Qb6 QY Qsq Qm5 Q2A QeI Qb9 QWp QnS QaI QaR Qas QaQ Qae Qbq QaW.
Open Scope N_scope.
Import Qbh Qa3 QmR Qb3 QdB Qaq QM4.
Lemma YhtW {F}(s:state 64 F)bs tx msg fence first addr owns:aligned 3 addr ->Yb6 20 owns addr ->Y7 s bs tx msg fence first owns ->YiO s bs tx msg fence first addr.
Proof.
intros Al(Size&Cover)(hp&old&fresh&warm&Ptr&A&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tx&W&Gr&ND&Bounds).
split;[exact Al|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
assert(Lane:forall j,j<20 ->j mod 8=0 ->exists b len,owns b len/\w2n b<=w2n addr+j/\w2n addr+j+8<=w2n b+len).
{ intros j J Mod.
destruct(Cover _(ex_intro _ j(conj J eq_refl)))as(b&len&O&L&H).
exists b,len;split;[exact O|].
rewrite(YnA addr 20 j Size J)in L,H.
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
destruct(Ycw s hp _ _ _ _ Rep Base Wide c k Seg)as(_&SizeK&_).
unfold YV in*;lia.
- intros b len[-> ->];pose proof(Bounds _ _ O0);pose proof(Bounds _ _ O2);lia.
Qed.
End QcIC.
Module QcID.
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
Import Qar QY Qxy QU Qap QcHa QaX QdE Qfn QaK Qdm Qai QdG Qce QJ Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHY QcHe QcHf QcHg Qaf QT QcHh QcHj Qey Qj4 QOF Qao QdV Qaq Qas Qaa QQ QaF QcHk QdF Qej QcHl QcHm QcHo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcHp QcI4 QbkB QcI5 QcI7 Qbf Qbg QQB QaU Q9h QgI Qbe QcD Qdj QdN Qbu QQ7 Qap Qd5 QaG QaL Qak QY QU Qcc Qag Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Import QaqV QaF Qacn QdH QaA5 Qbl Qaj Qaa QaM Qai Qau QbS.
Import QaK Qga Q0c QNz Qk1 QmL QbAM QX5 Qak7 Qe2 QdF QZp Qi0 QqG QKd QtK QaEr QaF3 QbY QPW QJ Qao Qn3 QZ Qav Qacm Qbn Qah.
 
Import Qej QoH Qn4.
Import QazO Qfe QCb QcI6 Qe9 QgE Qce QaE Qat QcZ.
Import QcI8 QcI9 QZK Quk QcIA.
Import alignment.
Import QcIB QcIC QcHi QHr QaW Qea QlH QgT Qae.
End QcID.
Module QcIE.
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
Import Qar QY QT Qxy QU Qn3 Qap QaM QgT QcHQ QcID QaX QdE QdV Quk Qfn QaK Qdm Qdj QdG Qce Qj4 Qao QJ Qbu Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHp Qea QlH QaW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcu.
End QcIE.
Module Qzu.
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
Import Qar QY QT Qxy QU Qn3 Qap QaM QgT QcHQ QcID QaX QdE QdV Quk Qfn QaK Qdm Qdj QdG Qce Qj4 Qao QJ Qbu Qac Qah QCb Qb4 Qa4 Qfe Qe9 QgE Qq5 QN QG QcHp Qea QlH QaW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcu.
Import QcIE QFg QcHG.
Import QQ Qaj QcHF Qav Qai.
Definition YhtX(start:state 64 HostMemory.HostMemory)lower:=forall pre m env first bs pl rows n bo arr ws cells,Y4R start pre m env first lower bs pl rows n bo arr ws cells ->YcG pre bs/\(Yax m ->Yax env).
End Qzu.
Module QcIF.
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
Import QG Qai Qcg QJ QN Qaj QbG Qap QaK QaF Qaa Qba Qa1 Qbx QcM QaM Qer QdF Qej QgC Qey QcJ Qbf QbE QkA Qh8 QbRW Qi8 Qzu Qwm QlA Qlp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YhtY(start:state 64 HostMemory.HostMemory)cut:Ymg start(cut+1) ->forall head pre child,reached QG.entry_call start driver head ->Qbx.driver_prefix head pre ->Yam Yap pre=true ->cut+1<=clock pre ->YF(dec_clock pre)child ->YCY(dec_clock pre)child.
Proof.
intros Warm head pre child At Past On Time Ev.
pose proof(YaE _ _ _ _(Yck head pre Past))as Ck.
destruct(Warm head At ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
exact(Yf88 bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)child Ev(YHY bs pl rows n bo arr tx log builder msg fence first head(cut+1)Mh Seed Fin Oth pre Past On Time)).
Qed.
 
End QcIF.
Module QOf.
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
Import QY Qba Qa1 Qac QG QN QQ Qap QZ QaF QaK QJ Qaf Qaa Qcg QbE Qcv Qbz Qiq QkA Qns Qbf QlL Qc8 Qch Qaj Qav Qai Qad QbG QAP QL5 Qja Qkr QaM Qby QDn Qrk Qa0 QcJ QCr QgC Qxc QoN Qil Qec Qpq Qmu Qi8 QcIF Qlp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Lemma YhtZ {F}p(s:state 64 F)q u:child_run p s q u ->forall kind f args,p=panLang.Call kind f args ->clock u+1<=clock s.
Proof.
intros R kind0 f0 args0 E.
destruct R as[| | | |kind f args s body ls rt Ent| | | |dst tag key h f args s body ls rt exn u sh Ent Run Shape Eq Valid| ];try discriminate E.
- pose proof Ent as(vs&Get&Look&Tick);change(clock s-1+1<=clock s);lia.
- pose proof Ent as(vs&Get&Look&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock u<=clock s-1)in Le;change(clock u+1<=clock s);lia.
Qed.
 
Theorem Yhta input ctxt s0 k lower fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(lower+1) ->Ye0j start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Qcv.finish_body fin ->lower<=clock fin ->exists ev rec,YF fin ev/\FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\
YYL(Yaa(memory fin)rec 48)(Yaa(memory fin)rec 56)=true.
Proof.
intros D start Layout Records U P Site T.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdEW start fin C Site)as(head&pre&call&AtHead&Prefix&On&Route&Edge&Fin).
assert(Loop:reached driver head Yb7 pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply YaxJ|].
destruct(YeL a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(YeL pre On)as(w&G&Nz&Tick).
pose proof(Yn _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(YdJ _ _ _ _ _ Route)Edge)as Inside.
pose proof(YaE _ _ _ _ Inside)as Clock;pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Route))as Site0;change(clock call<=clock pre-1)in Site0.
pose proof(YhtZ _ _ _ _ Edge _ _ _ eq_refl)as Two.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev&rec&Ev&Cur&Fr&Lo&Gap&Valid).
pose proof(YP _ _ C _ _ Iter)as Ci.
assert(EvFin:YF fin ev)by exact(eq_trans(Ye0B _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(Ye0C _ _ Ci Inside)Cur).
assert(Keep:forall off,off<104 ->Yj fin rec off=Yj pre rec off).
{ intros off Small;destruct(classic(YYY(dec_clock pre)))as[Clean|Dirty].
- pose proof(YdEp(dec_clock pre)call fin Ci Route Fin Clean)as E.
change(Yj(Yl fin)rec off=Yj(Yl(dec_clock pre))rec off);now rewrite E.
- apply(YgOr input ctxt s0 k(lower+1)head pre call fin rec off D Layout AtHead Prefix On ltac:(lia)Iter Route Edge Cur Dirty).
intros _;change(w2n Yz)with scratchStart;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;split;[exact EvFin|split;[exact CurFin|split;[exact Fr|]]].
destruct Valid as[Root|Safe].
- destruct(YYr _ _ _ C Site CurFin)as(kind&Kind&NZ);rewrite(Keep 16 ltac:(lia)),Root in Kind;congruence.
- unfold Yaa in*;change(YYL(theWord(Yj fin rec 48))(theWord(Yj fin rec 56))=true).
now rewrite(Keep 48 ltac:(lia)),(Keep 56 ltac:(lia)).
Qed.
 
Theorem Yhtb input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YcMI start ->(forall lower,YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Ygo start(lower+1)) ->Ye0j start ->YgJ start.
Proof.
intros D start Out Layout Records tag s Live Site U P;destruct tag.
- exact(Out _ _(or_introl eq_refl)Site U P).
- exact(Out _ _(or_intror eq_refl)Site U P).
- apply YcLL;intros sp fp S Fm.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yb5s start s sp fp C Site(Yb5X _ _ _ _ S Fm))as(fin&r&At&T&Rc&M48&M56).
destruct(Yhta input ctxt s0 k(clock s)fin D(Layout(clock s)U P)Records U P At T)as(ev&rec&_&Cur&_&Valid).
rewrite Cur in Rc;injection Rc as<-.
change(YYL(theWord(Yj fin rec 48))(theWord(Yj fin rec 56))=true)in Valid.
rewrite M48,M56 in Valid;exact(Ye0k sp fp Valid).
- contradiction Live;reflexivity.
Qed.
 
Definition YVG(start:T)(cut:N):Prop:=Ymg start(cut+1) /\Ygo start(cut+1) /\Yf4A start cut.
 
Theorem Yhtc(start:T):code start=Yh ->YVG start 0 ->Ygo start 0.
Proof.
intros C(Warm& (_&Replay&_) &Made);split;[exact(YhtY start 0 Warm)|split;[|exact Made]].
intros head pre site fin child H P On Time Route Fs Fin Ev Need.
destruct(N.le_gt_cases(0+1+1)(clock pre))as[Late|Low];[exact(Replay head pre site fin child H P On Late Route Fs Fin Ev Need)|exfalso].
assert(Loop:reached driver head Yb7 pre).
{ clear - P;induction P as[|a b P IH E S];[apply YaxJ|].
destruct(YeL a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
pose proof(YP _ _ C _ _(Yn _ _ _ _ _ _ H Loop))as Cp.
destruct(YdEo(dec_clock pre)site Cp Route)as(mid&ep&Step&_&Run&_).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock mid<=clock pre-1)in Le.
apply(YetC _ _ _ _ _ Run);lia.
Qed.
 
Theorem Yhtd input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YcMI start ->
(forall lower,YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YVG start lower) ->Ye0j start ->YgJ start/\Ygo start 0.
Proof.
intros D start Out Timed Records.
pose proof(Yhtb input ctxt s0 k D Out(fun lower U P=>proj1(proj2(Timed lower U P)))Records)as Pairs;split;[exact Pairs|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YgD start M(Yae _ _ _ D)(YgE _(proj1 M)Pairs))as[U P].
destruct(YcCs QG.entry_call start 0 1 ltac:(lia)U P)as(U1&P1).
exact(Yhtc start(proj1 M) (Timed 0 U1 P1)).
Qed.
End QOf.
Module QcIG.
Import QarI QOf QAP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Open Scope N_scope.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai Qaa QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q9I Qjv QrW Qet Qb2.
Local Opaque Yc9j baselineSubmission YV2.
Import Qw7 Qrk QAF QMR Qju Qagy.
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
Import QG QN Qap QaF QaK QJ Qaf Qaa Qba Qcg Qa1 QbE Qcv Qbz Qiq QkA Qai QbG QaM QDn Qrk QgC Qxc Qlp QoN.
Open Scope N_scope.
Open Scope N_scope.
Import Qba Qa1 QaF Qcv Qiq Qap Qbx Qcc QaX QJ Qaa QoN Qlp.
Lemma Yhte input ctxt s0 k lower fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ye0j start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Qcv.finish_body fin ->lower<=clock fin ->exists rec,FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start Records U P Site T.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdEW start fin C Site)as(head&pre&call&AtHead&Prefix&On&Route&Edge&Fin).
assert(Loop:reached driver head Yb7 pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply YaxJ|].
destruct(YeL a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(YeL pre On)as(w&G&Nz&Tick).
pose proof(Yn _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(YdJ _ _ _ _ _ Route)Edge)as Inside.
pose proof(YaE _ _ _ _ Inside)as Clock;change(clock fin<=clock pre-1)in Clock.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev&rec&Ev&Cur&Fr&Lo&Gap&Valid).
pose proof(YP _ _ C _ _ Iter)as Ci.
assert(EvFin:YF fin ev)by exact(eq_trans(Ye0B _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(Ye0C _ _ Ci Inside)Cur).
exists rec;exact(conj CurFin Lo).
Qed.
End QcIG.
Module Qek.
Import QarI QOf QAP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Open Scope N_scope.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai Qaa QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q9I Qjv QrW Qet Qb2.
Local Opaque Yc9j baselineSubmission YV2.
Import Qw7 Qrk QAF QMR Qju Qagy.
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
Import QG QN Qap QaF QaK QJ Qaf Qaa Qba Qcg Qa1 QbE Qcv Qbz Qiq QkA Qai QbG QaM QDn Qrk QgC Qxc Qlp QoN.
Open Scope N_scope.
Open Scope N_scope.
Import Qba Qa1 QaF Qcv Qiq Qap Qbx Qcc QaX QJ Qaa QoN Qlp QcIG Qv5 Qct.
 
Definition covered_starts(P:_ ->_ ->_ ->_ ->Prop):Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Y35 input=18 ->YSG input=62 ->le64 input 474<=200000000 ->YzF input<=134217712 ->forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YUr res out ->P input ctxt s0 k.
 
Definition Yhtf credit(_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory)k:Prop:=let start:=set_clock k s0 in let root:=QG.entry_call in
Ye0U start credit/\YcMI start/\
(forall lower,YD root start(lower+1) ->YC root start(lower+1) ->Ye0o start(lower+1)) /\
(YgJ start ->Ye4c root start credit) /\
(forall b,reached root start YaV b ->YlF YaV b(YiX start)Yduf) /\
Ye4f start/\(YgJ start ->YdY8 start) /\
(forall lower,YD root start(lower+1) ->YC root start(lower+1) ->YVG start lower).
 
Definition Indexed(_:N):Prop:=covered_starts(Yhtf YUF).
Theorem Yhtg credit score:YdhU credit=Some score ->
(forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Y35 input=18 ->YSG input=62 ->le64 input 474<=200000000 ->YzF input<=134217712 ->forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YUr res out ->let start:=set_clock k s0 in let root:=QG.entry_call in
Ye0U start credit/\YcMI start/\
(forall lower,YD root start(lower+1) ->YC root start(lower+1) ->Ye0o start(lower+1)) /\
(YgJ start ->Ye4c root start credit) /\
(forall b,reached root start YaV b ->YlF YaV b(YiX start)Yduf) /\
Ye4f start/\(YgJ start ->YdY8 start) /\
(forall lower,YD root start(lower+1) ->YC root start(lower+1) ->YVG start lower)) ->covered_starts(Yhtf credit).
Proof. intros _ Producer;exact Producer. Qed.
End Qek.
Module Qel.
Import QarI QOf QAP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Open Scope N_scope.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai Qaa QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q9I Qjv QrW Qet Qb2.
Local Opaque Yc9j baselineSubmission YV2.
Import Qw7 Qrk QAF QMR Qju Qagy.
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
Import QG QN Qap QaF QaK QJ Qaf Qaa Qba Qcg Qa1 QbE Qcv Qbz Qiq QkA Qai QbG QaM QDn Qrk QgC Qxc Qlp QoN.
Open Scope N_scope.
Open Scope N_scope.
Import Qba Qa1 QaF Qcv Qiq Qap Qbx Qcc QaX QJ Qaa QoN Qlp QcIG Qv5 Qct Qek Qr5.
 
Lemma YbT(P Q:_ ->_ ->_ ->_ ->Prop):(forall input ctxt s0 k,P input ctxt s0 k ->Q input ctxt s0 k) ->covered_starts P ->covered_starts Q.
Proof. intros Step H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact(Step _ _ _ _(H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)). Qed.
Lemma Yav(P Q:_ ->_ ->_ ->_ ->Prop):covered_starts P ->covered_starts Q ->covered_starts(fun input ctxt s0 k=>P input ctxt s0 k/\Q input ctxt s0 k).
Proof. intros A B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;split;[exact(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)|exact(B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)]. Qed.
Definition start_setup(input:InputBlob)ctxt(s0:state 64 HostMemory.HostMemory) (k:N):Prop:=evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Lemma YgS:covered_starts start_setup.
Proof. intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact D. Qed.
 
Definition YfC(_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory)k:Prop:=let start:=set_clock k s0 in let root:=QG.entry_call in
mapped start/\YgJ start/\YcHr start/\YdRn start/\
YYR root start/\
(forall h,reached root start(Yi guestFn_run_frames)h ->mapped h ->exists n,YeP h n/\n<=YUF) /\
Yb2 root start(Yi guestFn_mpt_set)YcCc/\
Yb2 root start(Yi guestFn_mpt_root)Y81/\
Yb2 root start(Yi guestFn_htab_truncate) (8+Yaa7(2^64)) /\
(forall u,reached root start(Yi guestFn_decode_witness_to_mpt)u ->mapped u ->Y8 u).
End Qel.
Module QcIH.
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
Definition escape(r:option(wordSem.result a)) :N:=match r with Some(wordSem.Exception _ _) =>1|_=>0 end.
Definition charged R b p s:=budget R b p s+escape(fst(wordSem.evaluate(p,s))).
Lemma Yhth ac s:Yub 0 ac(wordLang.Tick,s).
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
Lemma raised ac n s R:Yub(charged R 0(wordLang.Raise n)s)ac(wordLang.Raise n,s).
Proof.
destruct(wordSem.evaluate(wordLang.Raise n,s))as[z u]eqn:E.
destruct(decide(z=Some wordSem.Error))as[err|ok].
{ intros k f fs r' u' t bs i bs' i' sp ls[run[good _]]. congruence. }
eapply widen with(b:=1); [|apply Yal8;reflexivity].
unfold charged. rewrite E. wev E.
destruct(wordSem.get_var n s); [|injection E as<- _;contradiction].
destruct(wordSem.jump_exc s)as[[v[x y]]|];injection E as<- _; [cbn[fst escape];lia|contradiction].
Qed.
Lemma Yhti R b d ac p q s:Yub(charged R b p s)ac(p,s) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->Yub(charged R d q u)ac(q,u)) ->Yub(charged R(b+d) (wordLang.Seq p q)s)ac(wordLang.Seq p q,s).
Proof.
intros first next. eapply widen; [|exact(sequence_simulation ac p q s _(charged R d q)first next)].
unfold Yal9,charged,budget. rewrite wev_seq. destruct(wordSem.evaluate(p,s))as[r u]eqn:E.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as le1.
destruct r as[r|];cbn[fst snd escape].
- rewrite bool_decide_eq_false_2 by discriminate;cbn[fst snd escape];lia.
- rewrite bool_decide_eq_true_2 by reflexivity.
destruct(wordSem.evaluate(q,u))as[z v]eqn:D. cbn[fst snd escape].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D))as le2.
replace(wordSem.clock s-wordSem.clock v)with((wordSem.clock s-wordSem.clock u)+(wordSem.clock u-wordSem.clock v))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma Yhtj R b d ac cmp r ri p q s:Yub(charged R b p s)ac(p,s) ->Yub(charged R d q s)ac(q,s) ->Yub(charged R(N.max b d) (wordLang.If cmp r ri p q)s)ac(wordLang.If cmp r ri p q,s).
Proof.
intros P Q. eapply widen; [|exact(branch_simulation ac cmp r ri p q s _ _ P Q)].
unfold YalA,charged,budget. rewrite(wordSem.evaluate_eqn(wordLang.If cmp r ri p q)s).
cbn[wordSem.evaluate_body]. destruct(wordSem.get_var r s)as[x|]; [|apply N.le_0_l].
destruct(wordSem.get_var_imm ri s)as[y|]; [|apply N.le_0_l].
destruct(wordSem.word_cmp cmp x y)as[[|]|]; [lia|lia|apply N.le_0_l].
Qed.
Lemma Yhtk R b ac names p en s:b<=R ->
(forall x,wordSem.cut_state(names,LN)s=Some x ->Yub(charged R b p x)ac(p,x)) ->
(forall x r u,wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->wordSem.cont_loop r=true ->wordSem.clock u<>0 ->Yub(charged R b(wordLang.Loop names p en) (wordSem.dec_clock u))ac(wordLang.Loop names p en,wordSem.dec_clock u)) ->Yub(charged R b(wordLang.Loop names p en)s)ac(wordLang.Loop names p en,s).
Proof.
intros cap body again.
eapply widen; [|exact(loop_step ac names p en s(charged R b p) (charged R b(wordLang.Loop names p en))body again)].
unfold YalB,charged,budget. rewrite(wev_loop names p en s).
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
replace(wordSem.clock s-wordSem.clock v)with((wordSem.clock s-wordSem.clock u)+1+((wordSem.clock u-1)-wordSem.clock v))by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r;lia.
- rewrite N.add_0_r. destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:Br; [apply bool_decide_spec in Br;subst r|destruct r as[[| | | | | | |]|];reflexivity].
destruct(wordSem.cut_state(en,LN)u)as[v|]eqn:V; [|reflexivity].
cbn[fst snd escape]. rewrite(proj1(wcut_state_fields _ _ _ V));reflexivity.
Qed.
End Cost.
End QcIH.
Module QcII.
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
Import QcIH.
Import code.
 
Section Segments.
Context {a:N}.
 
Definition premium(dest:option N) :=match dest with|Some n=>if n=?66 then 2 else 0|None=>2 end.
Definition Yhtl(p:wordLang.prog a) :=match p with wordLang.Tick=>true|_=>false end.
Fixpoint Ymm(p:wordLang.prog a) :=match p with|wordLang.Seq l r=>combine(fun b d=>if Yhtl l then b+d-2 else b+d) (Ymm l) (Ymm r)
|wordLang.If _ _ _ l r=>combine N.max(Ymm l) (Ymm r)
|wordLang.Loop _ body _=>match Ymm body with Some b=>if b<=?1 then Some b else None|None=>None end|wordLang.Call None d _ None=>Some(premium d)
|wordLang.Call None _ _(Some _)=>None|wordLang.Call(Some(_,(_, (ret,_))))d _ h=>combine(fun x y=>premium d+N.max x y) (Ymm ret)
(match h with Some(_, (q,_))=>Ymm q|None=>Some 0 end)
|wordLang.Tick|wordLang.Raise _=>Some 0|_=>Yal6 p end.
Definition program_rate(ds:list(N*(N*wordLang.prog a))) :=List.fold_right(fun f acc=>combine(fun b=>N.max(b-premium(Some(fst f)))) (Ymm(snd(snd f)))acc) (Some 1)ds.
Definition priced_code(code0:num_map(N*wordLang.prog a))rate:=forall idx ns p,lookup idx code0=Some(ns,p) ->exists b,Ymm p=Some b/\ b<=rate+premium(Some idx).
Lemma program_rate_sound ds rate:program_rate ds=Some rate ->priced_code(fromAList ds)rate.
Proof.
intros computed idx ns p L. rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
induction ds as[|[i[m q]]ds IH]in rate,computed,L|-*; [contradiction|].
change(combine(fun b=>N.max(b-premium(Some i))) (Ymm q) (program_rate ds)=Some rate)in computed.
destruct(Ymm q)as[x|]eqn:X,(program_rate ds)as[y|]eqn:Y;try discriminate computed.
injection computed as<-. destruct L as[E|L].
- injection E as<- _<-;eexists;split; [exact X|]. unfold premium;lia.
- destruct(IH _ eq_refl L)as[b[B le]];exists b;split; [exact B|lia].
Qed.
Lemma priced_no_install p:forall b,Ymm p=Some b ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p b B;destruct p;cbn[Ymm Yal6]in B;unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate B;try exact Logic.I;try discriminate.
- destruct o as[[vs[live[ret labels]]]|],o1 as[[v[handler[l1 l2]]]|];cbn[combine]in B;try discriminate.
all:try unfold combine in B;repeat match type of B with context[match Ymm ?q with _=>_ end]=>destruct(Ymm q)eqn:? end;try discriminate.
all:repeat split;try discriminate;first[eapply IH;eassumption|exact Logic.I].
- unfold combine in B;destruct(Ymm p1)eqn:X,(Ymm p2)eqn:Y;try discriminate.
split; [eapply IH;exact X|eapply IH;exact Y].
- unfold combine in B;destruct(Ymm p1)eqn:X,(Ymm p2)eqn:Y;try discriminate.
split; [eapply IH;exact X|eapply IH;exact Y].
- destruct(Ymm p)eqn:X;try discriminate. eapply IH;exact X.
Qed.
End Segments.
Section Soundness.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F).
Lemma continuation_price ret dest args h b r u q y:Ymm(wordLang.Call ret dest args h)=Some b ->YH2 ret h r u=Some(q,y) ->exists d,Ymm q=Some d/\ premium dest+d<=b.
Proof.
destruct ret as[[vs[live[p labels]]]|]; [|destruct h;simpl;discriminate].
destruct h as[[v[handler labels']]|];cbn[Ymm YH2];unfold combine;destruct(Ymm p)eqn:P;try discriminate.
all:repeat match goal with|- context[match Ymm ?t with _=>_ end] =>destruct(Ymm t)eqn:? end;try discriminate.
all:intros E;injection E as<-;destruct r as[[| | | | | | |]|];try discriminate;repeat match goal with|- context[match wordSem.pop_env ?st with _=>_ end]=>destruct(wordSem.pop_env st)end;try discriminate;intros E;injection E as<- <-;eexists;split;first[eassumption|lia].
Qed.
Lemma cut_code names s x:wordSem.cut_state names s=Some x ->wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as<-;reflexivity. Qed.
Lemma priced_code_preserved R b(p:wordLang.prog a)s r u:priced_code(wordSem.code s)R ->Ymm p=Some b ->wordSem.evaluate(p,s)=(r,u) ->wordSem.code u=wordSem.code s.
Proof.
intros table price run. symmetry. eapply no_install_evaluate_const_code;split; [exact run|].
split; [eapply priced_no_install;exact price|]. intros i n q found.
destruct(table i n q found)as[d[D _]];eapply priced_no_install;exact D.
Qed.
Lemma child_credit ret dest args h s p x:call_child ret dest args h s=Some(p,x) ->exists idx n,lookup idx(wordSem.code s)=Some(n,p) /\ premium(Some idx)<=premium dest.
Proof.
intros C. destruct(YalE _ _ _ _ _ _ _ C)as(_&_&i&n&L).
destruct dest as[d|].
- unfold call_child in C. destruct(wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct(lookup d(wordSem.code s))as[[m q]|]eqn:E; [|discriminate].
destruct(LENGTH _=? m); [|discriminate].
destruct ret as[[vs[live rest]]|];cbn in C.
+destruct(wordSem.cut_envs _ _); [|discriminate]. injection C as<- _. exists d,m;split; [exact E|lia].
+injection C as<- _. exists d,m;split; [exact E|lia].
- exists i,n. split; [exact L|]. unfold premium. destruct(_=?_);lia.
Qed.
Lemma Yhtm ret dest args h b:Ymm(wordLang.Call ret dest args h:wordLang.prog a)=Some b ->premium dest<=b.
Proof.
destruct ret as[[vs[live[p labels]]]|],h as[[v[handler labs]]|];cbn[Ymm combine];try unfold combine;repeat match goal with|- context[match Ymm ?p with _=>_ end]=>destruct(Ymm p)end;try discriminate;intros E;injection E as<-;lia.
Qed.
Lemma Yhtn ac R b ret dest args h s:
(forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->Yub(budget R(R+premium dest)p x)ac(p,x)) ->
(forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->wordSem.evaluate(p,x)=(r,u) ->YH2 ret h r u=Some(q,y) ->Yub(budget R b q y)ac(q,y)) ->Yub(budget R(premium dest+b) (wordLang.Call ret dest args h)s)ac(wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct(wordSem.clock s=?0)eqn:zero.
{ apply N.eqb_eq in zero. eapply widen; [apply(N.le_0_l)|].
change(Yub(0+0)ac(wordLang.Call ret dest args h,s)).
apply YalH;intros;contradiction. }
apply N.eqb_neq in zero. destruct(call_child ret dest args h s)as[[p x]|]eqn:C.
2:{ eapply widen; [apply N.le_0_l|]. change(Yub(0+0)ac(wordLang.Call ret dest args h,s)).
apply YalH;intros;congruence. }
destruct(wordSem.evaluate(p,x))as[r u]eqn:E.
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[err|ok].
{ intros k f fs r' u' t bs n bs' n' sp ls[run[good _]]. congruence. }
pose proof(YalG _ _ _ _ _ _ _ _ _ _ _ C zero E D ok)as path.
pose proof(proj1(proj2(YalE _ _ _ _ _ _ _ C)))as Xc.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Uc.
assert(B:forall q y,call_child ret dest args h s=Some(q,y) ->wordSem.clock s<>0 ->Yub(budget R(R+premium dest)p x)ac(q,y)).
{ intros q y found nz. rewrite C in found;injection found as<- <-. exact(body p x eq_refl nz). }
destruct(YH2 ret h r u)as[[q y]|]eqn:K.
- pose proof(proj2(YalF _ _ _ _ _ _ K))as Yc.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ path))as Vc.
eapply widen with(b:=budget R(R+premium dest)p x+budget R b q y).
+unfold budget. rewrite E,D,path;cbn[snd]. rewrite Xc,Yc.
replace(wordSem.clock s-wordSem.clock v)with(1+((wordSem.clock s-1)-wordSem.clock u)+(wordSem.clock u-wordSem.clock v))by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r;lia.
+apply YalH; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found;injection found as<- <-. rewrite E in run;injection run as<- <-.
rewrite K in next;injection next as<- <-. exact(cont _ _ _ _ _ _ eq_refl nz E K).
- subst v. eapply widen with(b:=budget R(R+premium dest)p x+0).
+unfold budget. rewrite E,D;cbn[snd]. rewrite Xc.
replace(wordSem.clock s-wordSem.clock u)with(1+((wordSem.clock s-1)-wordSem.clock u))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia.
+apply YalH; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found;injection found as<- <-. rewrite E in run;injection run as<- <-. congruence.
Qed.
Lemma charged_call ac R b ret dest args h s:
(forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->Yub(budget R(R+premium dest)p x)ac(p,x)) ->
(forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->wordSem.evaluate(p,x)=(r,u) ->YH2 ret h r u=Some(q,y) ->Yub(charged R b q y)ac(q,y)) ->Yub(charged R(premium dest+b) (wordLang.Call ret dest args h)s)ac(wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[err|ok].
{ intros k f fs r' u' t bs i bs' i' sp ls[run[good _]]. congruence. }
eapply widen with(b:=budget R(premium dest+ (b+escape z)) (wordLang.Call ret dest args h)s).
- unfold charged,budget. rewrite D;cbn[fst];lia.
- apply Yhtn; [exact body|]. intros p x r u q y C nz E K.
pose proof(YalG _ _ _ _ _ _ _ _ _ _ _ C nz E D ok)as path. rewrite K in path.
eapply widen; [|exact(cont p x r u q y C nz E K)].
unfold charged,budget. rewrite path;cbn[fst];lia.
Qed.
Lemma reserve R b cap ac p s:b<cap ->Yub(charged R b p s)ac(p,s) ->Yub(budget R cap p s)ac(p,s).
Proof.
intros lt. apply widen. unfold charged,budget.
destruct(fst(wordSem.evaluate(p,s)))as[[| | | | | | |]|];cbn[escape];lia.
Qed.
 
Lemma Yhto R d ac q s:2<=R ->
(forall u,wordSem.evaluate(wordLang.Tick,s)=(None,u) ->Yub(charged R d q u)ac(q,u)) ->Yub(charged R(d-2) (wordLang.Seq wordLang.Tick q)s)ac(wordLang.Seq wordLang.Tick q,s).
Proof.
intros pos next. eapply widen; [|exact(sequence_simulation ac wordLang.Tick q s _(charged R d q) (Yhth ac s)next)].
unfold Yal9,charged,budget. rewrite wev_seq.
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
Lemma Yhtp ds n: @program_rate a ds=Some n ->1<=n.
Proof.
induction ds as[|[i[m p]]ds IH]in n|-*.
- cbn;intros[= <-];lia.
- cbn[program_rate List.fold_right snd fst];fold(program_rate ds). unfold combine.
destruct(Ymm p), (program_rate ds);try discriminate. intros[= <-]. specialize(IH _ eq_refl);lia.
Qed.
Theorem segment_simulation ac rate cap(positive:2<=rate) :forall p s b,wordSem.clock s<=cap ->priced_code(wordSem.code s) (rate-1) ->Ymm p=Some b ->Yub(charged rate b p s)ac(p,s).
Proof.
induction cap as[cap lower]using(well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind;intros st0 base S table price;try solve[eapply widen with(b:=base); [unfold charged,budget;etransitivity; [apply N.le_add_r|apply N.le_add_r]|apply Yal8;exact price]
|injection price as<-;apply raised|eapply widen; [apply N.le_0_l|apply Yhth]].
- pose proof(Yhtm _ _ _ _ _ price)as cover.
match type of cover with premium ?dest<=_=>replace base with(premium dest+ (base-premium dest))by lia end.
apply charged_call.
+intros q x C nz. destruct(YalE _ _ _ _ _ _ _ C)as(code&clk&idx&n&found).
destruct(child_credit _ _ _ _ _ _ _ C)as(j&m&L&P).
destruct(table _ _ _ L)as(d&D&le).
eapply reserve with(b:=d).
*lia.
*eapply(lower(wordSem.clock x)); [lia|apply N.le_refl|now rewrite code|exact D].
+intros p x r u q y C nz E K. destruct(YalE _ _ _ _ _ _ _ C)as(code&clk&idx&n&found).
destruct(table _ _ _ found)as(d&D&le). destruct(continuation_price _ _ _ _ _ _ _ _ _ price K)as(e&Q&bound).
destruct(YalF _ _ _ _ _ _ K)as[Yc Yk]. pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Uc.
assert(T:priced_code(wordSem.code x) (rate-1))by now rewrite code.
pose proof(priced_code_preserved _ _ _ _ _ _ T D E)as Ucode.
eapply widen with(b:=charged rate e q y); [unfold charged,budget;lia|].
eapply(lower(wordSem.clock y)); [lia|apply N.le_refl|now rewrite Yc,Ucode|exact Q].
- cbn[Ymm]in price. unfold combine in price.
destruct(Ymm p1)as[b|]eqn:B,(Ymm p2)as[d|]eqn:D;try discriminate.
injection price as<-. destruct(Yhtl p1)eqn:T.
{ assert(Eq:p1=wordLang.Tick)by(destruct p1;try discriminate;reflexivity).
subst p1. injection B as<-. apply Yhto;[exact positive|].
intros u E. pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;[lia|now rewrite(priced_code_preserved _ 0 wordLang.Tick _ _ _ table eq_refl E)|reflexivity]. }
apply Yhti.
+apply IHp1;try assumption;auto;lia.
+intros u E. pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)). apply IHp2;try exact eq_refl;try lia.
now rewrite(priced_code_preserved _ _ _ _ _ _ table B E).
- cbn[Ymm]in price. unfold combine in price.
destruct(Ymm p1)as[b|]eqn:B,(Ymm p2)as[d|]eqn:D;try discriminate.
injection price as<-. apply Yhtj; [apply IHp1|apply IHp2];try assumption;try reflexivity;lia.
- assert(L:Ymm p=Some base/\ base<=1).
{ cbn[Ymm]in price. destruct(Ymm p);try discriminate.
destruct(_<=?_)eqn:Z;try discriminate. injection price as<-;split;[reflexivity|now apply N.leb_le]. }
destruct L as[P L]. apply Yhtk; [lia| |].
+intros x C. apply IHp; [rewrite(proj1(wcut_state_fields _ _ _ C));exact S|now rewrite(cut_code _ _ _ C)|exact P].
+intros x r u C E again nz. pose proof(proj1(wcut_state_fields _ _ _ C))as clk.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Uc.
assert(T:priced_code(wordSem.code x) (rate-1))by now rewrite(cut_code _ _ _ C).
pose proof(priced_code_preserved _ base p _ _ _ T P E)as Ucode.
apply(lower(wordSem.clock(wordSem.dec_clock u))); [unfold wordSem.dec_clock;ws_fields;lia|apply N.le_refl|change(priced_code(wordSem.code u) (rate-1));now rewrite Ucode|exact price].
Qed.
Corollary entry_simulation ac ds rate dest args s:program_rate ds=Some rate ->premium dest=0 ->wordSem.code s=fromAList ds ->Yub((rate+1)*wordSem.clock s)ac(wordLang.Call None dest args None,s).
Proof.
intros score zero table. pose proof(Yhtp _ _ score). eapply widen with(b:=budget(rate+1)0(wordLang.Call None dest args None)s).
- unfold budget;rewrite N.add_0_l;apply N.mul_le_mono_l;lia.
- apply YalI.
+intros q x C nz. destruct(YalE _ _ _ _ _ _ _ C)as(code0&clk&idx&n&found).
destruct(child_credit _ _ _ _ _ _ _ C)as(j&m&L&P). rewrite table in L. destruct(program_rate_sound ds rate score _ _ _ L)as(d&D&le).
apply(reserve _ d); [lia|].
apply(segment_simulation ac(rate+1) (wordSem.clock x)ltac:(lia)); [lia| |exact D].
rewrite code0,table,N.add_sub. exact(program_rate_sound ds rate score).
+intros p x r u q y C nz E K. discriminate K.
Qed.
End Soundness.
Example optimized_rate:program_rate WordPipeline.optimized=Some 1.
Proof. vm_compute. reflexivity. Qed.
End QcII.
Module QcIJ.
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
Import QcII.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry:forall ds rate ac start(s:wordSem.state a(N*c)ffi_t)k res s1(t:stackSem.state a c ffi_t)lens,program_rate ds=Some rate ->premium(Some start)=0 ->wordSem.code s=fromAList ds ->wordSem.evaluate(wordLang.Call NONE(SOME start) [0]NONE,s) = (res,s1) /\
res<>SOME wordSem.Error/\ state_rel ac k 0 0 s t lens 0 ->exists ck(t1:stackSem.state a c ffi_t)res1,ck<=(rate+1)*wordSem.clock s/\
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
destruct(entry_simulation ac ds rate(SOME start) [0]s price zero code k 0 0 res s1 t Nil(LENGTH(bitmaps t))Nil(LENGTH(bitmaps t)) (Seq Skip(Call NONE(inl start)NONE))lens)as(ck&t1&res1&bound&Ev&HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn;reflexivity|]. split; [cbn;lia|]. split; [cbn;lia|]. split; [cbn;reflexivity|].
split; [intros z Hz;cbn in Hz;cbv[pred_set.IN pred_set.UNION pred_set.EMPTY]in Hz;tauto|]. cbn[wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck,t1,res1. split; [exact bound|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct(decide(OPTION_MAP compile_result res=res1))as[E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by(intros C;exact(C E)).
destruct res as[[x ys|x y|bn|cn| | |fe|]|];first[exact HR|exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
|exact(state_rel_ffi_clock _ _ _ _ _ _ _ _(proj1 HR))
|destruct HR as(l0&l&HR0&_);exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.
End Run.
End QcIJ.
Module QcIK.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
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
 
 
Definition Yhtq {c} (allocated:wordSem.state 64 c HostMemory)out events n:=exists k r u,k<=n/\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u) /\
YUE r out/\ events=io_events(wordSem.ffi u).
Theorem stack_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Yhtq allocated out events n ->exists fuel wr v,fuel<=3*n/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
YUE wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost
as(k&r&u&bound&run&answer&obs).
change(wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u))in run.
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(safe _ _ _ run)as(mx&depth&fits).
destruct(QcIJ.priced_entry WordPipeline.optimized 1 ac first_name(wordSem.set_clock k allocated)regs r u(stackSem.set_clock k t)lens
QcII.optimized_rate eq_refl eq_refl(conj run(conj ok(comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))as(extra&v&z&cost&exec&nz1&nz2&post).
change(extra<=2*k)in cost. change(stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock(k+extra)t)=(z,v))in exec.
destruct(decide(OPTION_MAP gc.compile_result r=z))as[<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists(k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite<- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as(_&_&over). rewrite depth in over;cbn in over;lia.
Qed.
Theorem raw_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Yhtq allocated out events n ->exists fuel wr v,fuel<=6*n/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(OPTION_MAP gc.compile_result wr,v) /\
YUE wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT rel safe cost.
destruct(stack_run_word ac regs lens w t out events n rel safe cost)as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(YalJ t k _ u codeT run ok)as(fuel&v&Z&exec&trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.
Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->let raw:=stackSem.set_code(fromAList RawCalls.rawCalls)t in
stack_allocProof.CI rest conf raw -> (forall i,fst(snd(stackSem.compile_oracle raw i))=[]) ->state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Yhtq allocated out events n ->exists fuel wr v,fuel<=6*n/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stack_allocProof.tr rest gcfn conf(stackSem.regs raw)raw))=(OPTION_MAP gc.compile_result wr,v) /\
YUE wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct(raw_run_word ac regs lens w t out events n codeT rel safe cost)as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(YalO rest gcfn conf raw first_name k _ u invariant(allocation_guest_table raw eq_refl oracle)run ok)as(v&exec&trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.
Theorem renamed_run_word {c} co rename_oracle bm space nregs lens(w:wordSem.state 64(N*c)HostMemory) (s:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
let oracle:= (I ## (MAP(@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed:=stack_namesProof.make_init YOK(fromAList StackRemoval.removed)rename_oracle s in
let before:=stack_removeProof.make_init_any YHz YCQ bm space oracle false(asm.addr_offset ac)YyN(fromAList StackAllocation.allocated)removed in
let t:=guest_raw_input co before in
stack_removeProof.discharge_these false(asm.addr_offset ac)YHz YCQ YyN bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->code s=fromAList StackNames.renamed ->compile_oracle s=(I ## (stack_names.compile YOK ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->state_rel.state_rel ac nregs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Yhtq allocated out events n ->exists fuel wr v,fuel<=6*n+1/\
stackSem.evaluate(stackLang.Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
YUE wr out/\ events=io_events(ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set(raw:=stack_allocProof.make_init YTG(fromAList RawCalls.rawCalls)co before).
assert(CI:stack_allocProof.CI(stackSem.compile before)YTG raw).
{ apply YalS;[apply YalQ,guest_allocation_entries|exact empty|apply stack_removeProof.make_init_any_stack_limit|eapply YalT;[exact D|exact P]]. }
assert(restore:stack_allocProof.tr(stackSem.compile before) (gc_fun before)YTG(regs raw)raw=before).
{ apply YalR; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|unfold YTG;rewrite StackAllocation.allocated_eq;apply stack_removeProof.make_init_any_code|apply stack_removeProof.make_init_any_compile_oracle]. }
assert(raw_eq:set_code(fromAList RawCalls.rawCalls)t=raw).
{ unfold t,raw,guest_raw_input,stack_allocProof.make_init. reflexivity. }
destruct(allocated_stack_run_word YTG(stackSem.compile before) (gc_fun before)ac nregs lens w t out events n
eq_refl ltac:(rewrite raw_eq;exact CI)empty related safe cost)as(k&wr&u&bound&exec&ans&obs).
rewrite raw_eq,restore in exec.
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ ans). }
assert(empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change(FST(SND((I ## (MAP(@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct(co i)as[cf[ds bits]]eqn:E;specialize(empty i);rewrite E in empty;cbn in empty;subst ds;reflexivity. }
destruct(renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)as(v&run&trace).
exists(k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
Import Qa4N.
Import Qa4q Qa4r.
 
 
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j.
Import ZArith.
 
Record price:=mk_price {
p_next:option Z;p_return:option Z;p_raise:option Z;p_halt:option Z;p_break:list(option Z);p_continue:list(option Z) }.
Definition level(l:list(option Z)) (k:N) :option Z:=List.nth(N.to_nat k)l None.
Definition charge {a} (P:price) (r:option(result a)) :option Z:=match r with|None=>p_next P|Some(Result _)=>p_return P|Some(Exception _)=>p_raise P|Some(stackSem.Halt _) |Some(FinalFFI _)=>p_halt P|Some(stackSem.Break k)=>level(p_break P)k|Some(stackSem.Continue k)=>level(p_continue P)k|Some TimeOut|Some Error=>None end.
Definition nothing:=mk_price None None None None[] [].
Definition Yhtr z:=mk_price(Some z)None None None[] [].
Definition zmax(x y:option Z) :=match x,y with|Some a,Some b=>Some(Z.max a b) |Some a,None|None,Some a=>Some a|None,None=>None end.
Fixpoint lmax(x y:list(option Z)) :=match x,y with|a::x,b::y=>zmax a b::lmax x y| [],l|l,[]=>l end.
Definition pmax P Q:=mk_price(zmax(p_next P) (p_next Q)) (zmax(p_return P) (p_return Q))
(zmax(p_raise P) (p_raise Q)) (zmax(p_halt P) (p_halt Q))
(lmax(p_break P) (p_break Q)) (lmax(p_continue P) (p_continue Q)).
Definition zshift(d:Z) :=option_map(Z.add d).
Definition pshift d P:=mk_price(zshift d(p_next P)) (zshift d(p_return P)) (zshift d(p_raise P))
(zshift d(p_halt P)) (List.map(zshift d) (p_break P)) (List.map(zshift d) (p_continue P)).
Definition Yhts P:=mk_price None(p_return P) (p_raise P) (p_halt P) (p_break P) (p_continue P).
 
Definition pthen P Q:=match p_next P with|Some d=>pmax(Yhts P) (pshift d Q) |None=>P end.
Section Credit.
Context {a:N} {c ffi_t:Type}.
Definition spent(s u:stackSem.state a c ffi_t) :Z:=Z.of_N(clock s)-Z.of_N(clock u).
 
Definition credited(R:Z) (P:price) (x:prog a*stackSem.state a c ffi_t) :Prop:=forall(t:bool)r s2 n l cs bs t1,evaluate x=(r,s2) ->r<>SOME Error ->r<>SOME TimeOut ->state_rel(snd x)t1 ->call_args(fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->code_installed(pc t1) (append(FST(flatten t(fst x)n l cs bs))) (labSem.code t1) ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++[0]) ->exists b ck t2,charge P r=Some b/\ (Z.of_N ck<=b+R*spent(snd x)s2)%Z/\
(halt_view r<>None ->clock s2<=labSem.clock t2) /\
fc_post r s2 t1 t2 ck(append(FST(flatten t(fst x)n l cs bs)))n cs bs.
 
Definition signature:=N ->option price.
Definition body_ok R(sig:signature) (s:stackSem.state a c ffi_t)p:=forall i,lookup i(code s)=Some p ->exists P,sig i=Some P/\ credited R P(p,s).
End Credit.
 
Definition zle(x y:option Z) :=match x,y with|None,_=>True|Some a,Some b=>(a<=b)%Z|Some _,None=>False end.
Definition ple(P Q:price) :=zle(p_next P) (p_next Q) /\ zle(p_return P) (p_return Q) /\
zle(p_raise P) (p_raise Q) /\ zle(p_halt P) (p_halt Q) /\
(forall k,zle(level(p_break P)k) (level(p_break Q)k)) /\
(forall k,zle(level(p_continue P)k) (level(p_continue Q)k)).
Lemma Yhtt {a} P Q(r:option(result a))b:ple P Q ->charge P r=Some b ->exists d,charge Q r=Some d/\ (b<=d)%Z.
Proof.
intros(N1&T&S1&H&B&K)E.
assert(go:forall x y,zle x y ->x=Some b ->exists d,y=Some d/\ (b<=d)%Z)by(intros x y L ->;destruct y as[d|]; [exists d;auto|contradiction]).
destruct r as[[]|];cbn[charge]in E|-*;try discriminate E;eauto.
Qed.
Lemma Yhtu {a c F} R P Q(x:prog a*stackSem.state a c F) :ple P Q ->credited R P x ->credited R Q x.
Proof.
intros L H t r s2 n l cs bs t1 A B C D E G I.
destruct(H t r s2 n l cs bs t1 A B C D E G I)as(b&ck&t2&X&Y&Z0).
destruct(Yhtt _ _ _ _ L X)as(d&X' &le). exists d,ck,t2.
split;[exact X'|split;[lia|exact Z0]].
Qed.
 
Lemma Yhtv {a c F} R(P:price)d(x:prog a*stackSem.state a c F) : (0<=R)%Z ->YajH d x -> (forall r s2,evaluate x=(r,s2) ->r<>Some Error ->r<>Some TimeOut ->exists b,charge P r=Some b/\ (Z.of_N d<=b)%Z) ->credited R P x.
Proof.
intros pos H cover t r s2 n l cs bs t1 A B C D E G I.
destruct(H t r s2 n l cs bs t1 A B D E G I)as(ck&t2&le&rest).
destruct(cover r s2 A B C)as(b&Eb&big). exists b,ck,t2.
split;[exact Eb|split;[|exact rest]].
pose proof(evaluate_clock _ _ _ _(eq_trans(f_equal evaluate(eq_sym(surjective_pairing x)))A))as M.
unfold spent. nia.
Qed.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j.
Import ZArith.
Import QcIM.
 
Definition Yhtw z:=mk_price None(Some z)None None[] [].
Definition Yhtx z:=mk_price None None(Some z)None[] [].
Definition Yhty z:=mk_price None None None(Some z) [] [].
Definition Yhtz(k:N)z:=List.repeat(@None Z) (N.to_nat k) ++ [Some z].
Definition Yhu0 k z:=mk_price None None None None(Yhtz k z) [].
Definition Yhu1 k z:=mk_price None None None None[] (Yhtz k z).
Definition Yhu2 d P:=mk_price(zshift d(p_next P)) (p_return P) (p_raise P) (p_halt P)
(p_break P) (p_continue P).
 
Fixpoint noret {a} (p:prog a) :bool:=match p with|stackLang.Halt _|Raise _|Return _|stackLang.Break _|stackLang.Continue _|RawCall _|Call None _ _=>true|Seq x y=>noret x||noret y|If _ _ _ x y=>noret x&&noret y|Call(Some(q,_))_ None=>noret q|Call(Some(q,_))_(Some(h,_))=>noret q&&noret h|_=>false end%bool.
 
Definition Yhu3 {a} (x y:prog a)P Q:=if(is_Skip x&&is_Skip y)%bool then pmax P Q else
pmax(pshift 1 P) (pshift 1(if(is_Skip x||is_Skip y||noret x||noret y)%bool then Q else Yhu2 1 Q)).
 
Definition Yhu4(R:Z)B:option price:=let ok:=match zmax(p_next B) (level(p_continue B)0)with Some d=>(d<=?R)%Z|None=>true end in
if ok then Some(mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B)
(List.tl(p_break B)) (List.tl(p_continue B)))else None.
 
Definition Yhu5(R:Z)F:=mk_price None(zshift(-R) (p_return F)) (zshift(-R) (p_raise F))
(zshift(-R) (p_halt F)) [] [].
Definition Yhu6 R F:=pmax(Yhtr 1) (Yhu5 R F).
Definition after(d:option Z)Q:=match d with Some z=>pshift z Q|None=>nothing end.
Definition Yhu7(R:Z)F Q(H:option price) :=let E:=zshift(1-R)in
let ends:=mk_price None None(match H with None=>E(p_raise F) |Some _=>None end) (E(p_halt F)) [] []in
pmax ends(match H with|None=>after(E(p_return F))Q|Some K=>pmax(after(E(p_return F)) (Yhu2 1 Q)) (after(E(p_raise F))K)end).
 
Record table:=mk_table { whole:N ->option price;raw:N ->option price;any:option price }.
Definition target(T:table) (d:(N+N)%type) :=match d with inl i=>whole T i|inr _=>any T end.
Definition bind {A B} (x:option A) (f:A->option B) :=match x with Some a=>f a|None=>None end.
Fixpoint cost {a} (R:Z) (T:table) (p:prog a) :option price:=match p with|Skip=>Some(Yhtr 0)
|stackLang.Inst _|stackLang.LocValue _ _ _|CodeBufferWrite _ _=>Some(Yhtr 1)
|Tick=>Some(Yhtr(-R))
|ShMemOp _ _ _=>Some(mk_price(Some(-R)%Z)None None(Some 0%Z) [] [])
|FFI _ _ _ _ _ _=>Some(mk_price(Some 2%Z)None None(Some 2%Z) [] [])
|stackLang.Halt _=>Some(Yhty 1)
|Return _=>Some(Yhtw 1)
|Raise _=>Some(Yhtx 1)
|stackLang.Break k=>Some(Yhu0 k 1)
|stackLang.Continue k=>Some(Yhu1 k 0)
|Seq x y=>bind(cost R T x) (fun P=>bind(cost R T y) (fun Q=>Some(pthen P Q)))
|If _ _ _ x y=>bind(cost R T x) (fun P=>bind(cost R T y) (fun Q=>Some(Yhu3 x y P Q)))
|Loop x=>bind(cost R T x) (Yhu4 R)
|Call None d None=>bind(target T d) (fun F=>Some(Yhu5 R F))
|Call None _(Some _)=>None|RawCall i=>bind(raw T i) (fun F=>Some(Yhu5 R F))
|JumpLower _ _ i=>bind(whole T i) (fun F=>Some(Yhu6 R F))
|Call(Some(q,_))d h=>bind(target T d) (fun F=>bind(cost R T q) (fun Q=>match h with None=>Some(Yhu7 R F Q None)
|Some(k,_)=>bind(cost R T k) (fun K=>Some(Yhu7 R F Q(Some K)))end))
|_=>None end.
 
Definition covers {a} R T i(p:prog a) :=
(exists C P,cost R T p=Some C/\ whole T i=Some P/\ ple C P/\ (forall A,any T=Some A ->ple P A)) /\
(forall x y F,p=Seq x y ->raw T i=Some F ->exists C,cost R T y=Some C/\ ple C F).
Definition credited_state {a c F} R T(s:stackSem.state a c F) :=
(forall i p,lookup i(code s)=Some p ->covers R T i p) /\
(forall n,FST(SND(compile_oracle s n))=[]).
End QcIN.
Module QcIO.
Import ZArith NArith List Bool Lia.
Import Base.
Import stackLang stack_to_lab.
Import QcIM QcIN.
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
 
 
Definition ole(x y:option price) :=match x,y with|None,None=>True|Some P,Some Q=>ple P Q|_,_=>False end.
 
Lemma bind_some {A B} (x:option A) (f:A->option B)b:bind x f=Some b ->exists a,x=Some a/\ f a=Some b.
Proof. destruct x as[a|];cbn; [exists a;auto|discriminate]. Qed.
Ltac exact_cost:=intros D E;exists D;split; [exact E|apply ple_refl].
End QcIO.
Module QcIP.
Import ZArith NArith List Bool Lia FMapPositive.
Import Base.
Import alist sptree.
Import stackLang.
Import QcIM QcIN QcIO.
Import ListNotations.
Open Scope Z_scope.
 
Definition zleb(x y:option Z) :=match x,y with|None,_=>true|Some a,Some b=>a<=?b|Some _,None=>false end.
Fixpoint lleb(x y:list(option Z)) :=match x,y with| [],_=>true|a::x,[]=>zleb a None&&lleb x[] |a::x,b::y=>zleb a b&&lleb x y end%bool.
Definition pleb P Q:= (zleb(p_next P) (p_next Q) &&zleb(p_return P) (p_return Q) &&zleb(p_raise P) (p_raise Q) &&zleb(p_halt P) (p_halt Q) &&lleb(p_break P) (p_break Q) &&lleb(p_continue P) (p_continue Q))%bool.
Lemma Yhu8 x y:zleb x y=true<->zle x y.
Proof.
destruct x,y;cbn;try(split; [intros _;exact I|reflexivity]); [apply Z.leb_le|].
split; [discriminate|contradiction].
Qed.
Lemma Yhu9 x y:lleb x y=true<->forall k,zle(level x k) (level y k).
Proof.
assert(nat_form:lleb x y=true<->forall n,zle(List.nth n x None) (List.nth n y None)).
{ induction x as[|a x IH]in y|-*.
- split; [|reflexivity];intros _ n;destruct n;exact I.
- destruct y as[|b y];cbn[lleb];rewrite andb_true_iff,Yhu8,IH;split.
+intros(A&B)n;destruct n as[|n]; [exact A|].
specialize(B n);destruct n;exact B.
+intros H;split; [exact(H 0%nat)|];intros n;specialize(H(S n));destruct n;exact H.
+intros(A&B)n;destruct n as[|n]; [exact A|exact(B n)].
+intros H;split; [exact(H 0%nat)|];intros n;exact(H(S n)). }
rewrite nat_form;unfold level;split;intros H n; [apply H|].
specialize(H(N.of_nat n));rewrite Nat2N.id in H;exact H.
Qed.
Lemma YhuA P Q:pleb P Q=true<->ple P Q.
Proof. unfold pleb,ple;rewrite !andb_true_iff, !Yhu8, !Yhu9;tauto. Qed.
Lemma YhuB P Q:pleb P Q=true ->ple P Q.
Proof. apply YhuA. Qed.
 
Definition row:= (N*price*option price)%type.
Record table_data:=mk_data { rows:list row;any_price:option price }.
 
Definition body r x h:=mk_price None r x h[] [].
Definition index:=PositiveMap.t(price*option price).
Definition YhuC(l:list row) :index:=List.fold_right(fun '(i,P,F)m=>PositiveMap.add(N.succ_pos i) (P,F)m) (PositiveMap.empty _)l.
Definition YhuD(d:table_data) :table:=let m:=YhuC(rows d)in
mk_table(fun i=>match PositiveMap.find(N.succ_pos i)m with Some(P,_)=>Some P|None=>None end)
(fun i=>match PositiveMap.find(N.succ_pos i)m with Some(_,F)=>F|None=>None end) (any_price d).
 
Definition below(x y:option price) :=match x,y with Some C,Some P=>pleb C P|_,_=>false end.
Definition YhuE(x y:option price) :=match x,y with|Some P,Some A=>pleb P A|Some _,None=>true|None,_=>false end.
Definition YhuF {a} R T(F:option price) (p:prog a) :=match F,p with|Some F,Seq _ y=>below(cost R T y) (Some F) |_,_=>true end.
Definition check_one {a} R T(f:N*prog a) :bool:=let '(i,p) :=f in(below(cost R T p) (whole T i) &&YhuE(whole T i) (any T) &&YhuF R T(raw T i)p)%bool.
Definition check_table {a} R(d:table_data) (ds:list(N*prog a)) :bool:=let T:=YhuD d in List.forallb(check_one R T)ds.
Lemma YhuG x y:below x y=true ->exists C P,x=Some C/\ y=Some P/\ ple C P.
Proof.
destruct x as[C|],y as[P|];cbn;try discriminate.
intros H;exists C,P;auto using YhuB.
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
Example loops:cost 5(YhuD good)loop=Some nothing/\ cost(-6) (YhuD good)loop=None/\
cost 5(YhuD good)far=Some(Yhtr 1).
Proof. vm_compute;repeat split;reflexivity. Qed.
End Tests.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j QcIM QcIN.
Import ZArith.
Open Scope N_scope.
 
Lemma level_lmax x y k:level(lmax x y)k=zmax(level x k) (level y k).
Proof.
unfold level. generalize(N.to_nat k);clear k;intros k. revert y k.
induction x as[|u x IH];intros[|v y] [|k];cbn;try reflexivity;try(destruct u;reflexivity);try(destruct v;reflexivity);try apply IH.
all:match goal with|- context[List.nth ?i ?m None]=>destruct(List.nth i m None);reflexivity end.
Qed.
Lemma YhuH d x k:level(List.map(zshift d)x)k=zshift d(level x k).
Proof.
unfold level. generalize(N.to_nat k);clear k;intros k. revert k.
induction x as[|u x IH];intros[|k];cbn;try reflexivity. apply IH.
Qed.
Lemma YhuI k z:level(Yhtz k z)k=Some z.
Proof. unfold level,Yhtz. induction(N.to_nat k); [reflexivity|exact IHn]. Qed.
Lemma charge_pmax {a} P Q(r:option(result a)) :charge(pmax P Q)r=zmax(charge P r) (charge Q r).
Proof. destruct r as[[]|];try reflexivity;apply level_lmax. Qed.
Lemma charge_pshift {a} d P(r:option(result a)) :charge(pshift d P)r=zshift d(charge P r).
Proof. destruct r as[[]|];try reflexivity;apply YhuH. Qed.
Lemma zmax_left x y b:x=Some b ->exists d,zmax x y=Some d/\ (b<=d)%Z.
Proof. intros ->. destruct y as[e|];eexists; (split; [reflexivity|lia]). Qed.
Lemma zmax_right x y b:y=Some b ->exists d,zmax x y=Some d/\ (b<=d)%Z.
Proof. intros ->. destruct x as[e|];eexists; (split; [reflexivity|lia]). Qed.
Lemma YhuJ {a} P Q(r:option(result a))b:charge P r=Some b ->exists d,charge(pmax P Q)r=Some d/\ (b<=d)%Z.
Proof. rewrite charge_pmax. apply zmax_left. Qed.
Lemma YhuK {a} P Q(r:option(result a))b:charge Q r=Some b ->exists d,charge(pmax P Q)r=Some d/\ (b<=d)%Z.
Proof. rewrite charge_pmax. apply zmax_right. Qed.
Lemma YhuL {a} P(x:result a) :charge(Yhts P) (Some x)=charge P(Some x).
Proof. destruct x;reflexivity. Qed.
Lemma YhuM {a} z P(r:option(result a))b:charge P r=Some b ->charge(Yhu2 z P)r=Some(match r with None=>z+b|Some _=>b end)%Z.
Proof. destruct r as[[]|];cbn;intros E;rewrite ?E;try reflexivity;exact E. Qed.
Lemma YhuN {a} P Q(x:result a)b:charge P(Some x)=Some b ->exists d,charge(pthen P Q) (Some x)=Some d/\ (b<=d)%Z.
Proof.
intros E. unfold pthen. destruct(p_next P); [|exists b;split; [exact E|lia]].
apply YhuJ. rewrite YhuL. exact E.
Qed.
Lemma YhuO {a} P Q(r:option(result a))b e:p_next P=Some b ->charge Q r=Some e ->exists d,charge(pthen P Q)r=Some d/\ (b+e<=d)%Z.
Proof.
intros E F. unfold pthen. rewrite E. apply YhuK. rewrite charge_pshift,F. reflexivity.
Qed.
Lemma YhuP {a} (x y:prog a)P Q(r:option(result a))b: (is_Skip x&&is_Skip y)%bool=false ->charge P r=Some b ->exists d,charge(Yhu3 x y P Q)r=Some d/\ (1+b<=d)%Z.
Proof. intros S E. unfold Yhu3. rewrite S. apply YhuJ. rewrite charge_pshift,E. reflexivity. Qed.
Lemma YhuQ {a} (x y:prog a)P Q(r:option(result a))b: (is_Skip x&&is_Skip y)%bool=false ->charge Q r=Some b ->exists d,charge(Yhu3 x y P Q)r=Some d/\ (1+b<=d)%Z/\
((is_Skip x||is_Skip y||noret x||noret y)%bool=false ->r=None -> (2+b<=d)%Z).
Proof.
intros S E. unfold Yhu3. rewrite S.
destruct(is_Skip x||is_Skip y||noret x||noret y)%bool.
- destruct(YhuK(pshift 1 P) (pshift 1 Q)r(1+b))as(d&D&le);
[rewrite charge_pshift,E;reflexivity|]. exists d. split; [exact D|split; [exact le|discriminate]].
- destruct(YhuK(pshift 1 P) (pshift 1(Yhu2 1 Q))r(1+match r with None=>1+b|Some _=>b end))as(d&D&le);
[rewrite charge_pshift,(YhuM _ _ _ _ E);reflexivity|].
exists d. split; [exact D|]. split; [destruct r;lia|intros _ ->;lia].
Qed.
 
Theorem YhuR {a} (p:prog a) :forall t n l cs bs,FST(SND(flatten t p n l cs bs))=noret p.
Proof.
induction p as[ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|p IH|p Hp]using prog_nested_ind;intros t n l cs bs;cbn[flatten noret].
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j QcIM QcIN QcIQ.
Import ZArith.
Open Scope N_scope.
Section Blocks.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
 
Ltac outcomes:=let r:=fresh "r" in let u:=fresh "u" in let E:=fresh "E" in
intros r u E ? ?;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- <-;try congruence.
Lemma credited_Skip R s: (0<=R)%Z ->credited R(Yhtr 0) (Skip,s).
Proof.
intros pos. apply(Yhtv R _ 0); [exact pos|apply flat_Skip|]. outcomes.
all:exists 0%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Inst R i s: (0<=R)%Z ->credited R(Yhtr 1) (stackLang.Inst i,s).
Proof.
intros pos. apply(Yhtv R _ 1); [exact pos|apply flat_Inst|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_LocValue R r l1 l2 s: (0<=R)%Z ->credited R(Yhtr 1) (stackLang.LocValue r l1 l2,s).
Proof.
intros pos. apply(Yhtv R _ 1); [exact pos|apply flat_LocValue|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_CodeBufferWrite R r1 r2 s: (0<=R)%Z ->credited R(Yhtr 1) (CodeBufferWrite r1 r2,s).
Proof.
intros pos. apply(Yhtv R _ 1); [exact pos|apply flat_CodeBufferWrite|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_FFI R i p1 l1 p2 l2 ret s: (0<=R)%Z ->credited R(mk_price(Some 2%Z)None None(Some 2%Z) [] []) (FFI i p1 l1 p2 l2 ret,s).
Proof.
intros pos. apply(Yhtv R _ 2); [exact pos|apply flat_FFI|]. outcomes.
all:exists 2%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Halt R v s: (0<=R)%Z ->credited R(Yhty 1) (stackLang.Halt v,s).
Proof.
intros pos. apply(Yhtv R _ 1); [exact pos|apply flat_Halt|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Return R v s: (0<=R)%Z ->credited R(Yhtw 1) (Return v,s).
Proof.
intros pos. apply(Yhtv R _ 1); [exact pos|apply flat_Return|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Raise R v s: (0<=R)%Z ->credited R(Yhtx 1) (Raise v,s).
Proof.
intros pos. apply(Yhtv R _ 1); [exact pos|apply flat_Raise|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Break R k s: (0<=R)%Z ->credited R(Yhu0 k 1) (stackLang.Break k,s).
Proof.
intros pos. apply(Yhtv R _ 1); [exact pos|apply flat_Break|]. outcomes.
all:exists 1%Z; (split; [apply YhuI|lia]).
Qed.
Lemma credited_Continue R k s: (0<=R)%Z ->credited R(Yhu1 k 0) (stackLang.Continue k,s).
Proof.
intros pos. apply(Yhtv R _ 0); [exact pos|apply flat_Continue|]. outcomes.
all:exists 0%Z; (split; [apply YhuI|lia]).
Qed.
 
Lemma credited_Tick R s:credited R(Yhtr(-R)) (Tick,s).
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
change(labSem.set_clock(labSem.clock(inc_pc(labSem.dec_clock t1)) +ck1) (inc_pc(labSem.dec_clock t1)))with(labSem.set_clock(labSem.clock t1 - 1+ck1) (inc_pc t1)).
f_equal. f_equal. lia.
- split; [cbn;lia|]. apply(state_rel_with_pc(pc t1+1)),state_rel_dec_clock,Hs.
Qed.
 
Lemma credited_ShMemOp R op r0 ad0 s: (0<=R)%Z ->credited R(mk_price(Some(-R)%Z)None None(Some 0%Z) [] []) (ShMemOp op r0 ad0,s).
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
change(labSem.clock(set_io_fp_regs(shift_seq 1(io_fp_regs t')) (set_io_regs(shift_seq 1(io_regs t'))t')))with(labSem.clock t').
f_equal. f_equal. lia.
+cbn. rewrite Hcd. apply isPREFIX_REFL.
+split; [|exact Hsr]. cbn[pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.
Definition leaf(p:prog a) :bool:=match p with|Skip|stackLang.Inst _|stackLang.LocValue _ _ _|CodeBufferWrite _ _|Tick|ShMemOp _ _ _|FFI _ _ _ _ _ _|stackLang.Halt _|Return _|Raise _|stackLang.Break _|stackLang.Continue _=>true|_=>false end.
Theorem YhuS R T p P s: (0<=R)%Z ->leaf p=true ->cost R T p=Some P ->credited R P(p,s).
Proof.
intros pos L E. destruct p;cbn[leaf]in L;try discriminate L;cbn[cost]in E;injection E as<-;first[apply credited_Skip|apply credited_Inst|apply credited_LocValue|apply credited_CodeBufferWrite|apply credited_Tick|apply credited_ShMemOp|apply credited_FFI|apply credited_Halt|apply credited_Return|apply credited_Raise|apply credited_Break|apply credited_Continue];exact pos.
Qed.
End Blocks.
End QcIR.
Module QcIS.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j QcIM QcIN QcIQ.
Import ZArith.
Open Scope N_scope.
Section Sequence.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
Theorem YhuT R P Q c1 c2 s:credited R P(c1,s) ->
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
LENGTH(FILTER(negb ∘ is_Label) (append(FST(if t then(Append(Append xs(List[Label n 1 0]))ys, (nr1||nr2,m2))else(Append xs ys, (nr1||nr2,m2)))))) =LENGTH(FILTER(negb ∘ is_Label) (append xs)) +LENGTH(FILTER(negb ∘ is_Label) (append ys))).
{ destruct t;cbn[FST fst]in Hci|- *;rewrite ?append_Append, ?append_List in Hci|- *;rewrite<- ?app_assoc in Hci|- *;cbn[app]in Hci|- *;apply code_installed_append_imp in Hci as[Hx Hy]; (split; [exact Hx|]);
[cbn[code_installed is_Label]in Hy;destruct Hy as[_ Hy]|];
(split; [exact Hy|]);rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|];reflexivity. }
destruct Hci1 as(Hx&Hy&Hlen).
destruct res1 as[x|].
- injection He as<- <-.
destruct(first false(SOME x)s1 n l cs bs t1 E1 Hr Hto Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)as(b1&ck&t2&price1&B&remain&Hp).
destruct(YhuN P Q x b1 price1)as(d&price&le).
exists d,ck,t2. split; [exact price|]. split; [cbn[snd]in B;lia|]. split; [exact remain|]. cbn[fst snd]in Hp. rewrite F1 in Hp. eapply post_lines; [discriminate|exact Hp].
- destruct(first false NONE s1 n l cs bs t1 E1 ltac:(discriminate)ltac:(discriminate)Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)as(b1&ck&t2&price1&B&remain&Hp1).
cbn[fst snd]in Hp1. rewrite F1 in Hp1. cbn[FST fst]in Hp1. pose proof Hp1 as Hp1'.
cbn[fc_post halt_view OPTION_MAP]in Hp1'.
destruct Hp1' as(_&F1' &F2' &F3' &F4' &F5' &Hpre&Hpc&Hs1).
assert(Hci2:code_installed(pc t2) (append ys) (labSem.code t2)).
{ rewrite Hpc. exact(code_installed_isPREFIX _ _ _ _(conj Hy Hpre)). }
assert(Hev2:EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t2))) (cs++bs++ [0])).
{ exact(every_is_some_loc_to_pc_prefix n _ _ _(conj Hev Hpre)). }
rewrite<- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
destruct(second s1 eq_refl false r s2 n m1 cs bs t2 He Hr Hto Hs1 Hca2 ltac:(cbn[fst snd];rewrite F2;exact Hci2)Hev2)as(b2&ck' &t3&price2&B2&remain2&Hp2).
cbn[fst snd]in Hp2. rewrite F2 in Hp2. cbn[FST fst]in Hp2.
destruct(YhuO P Q r b1 b2 price1 price2)as(d&price&le).
exists d, (ck+ck'),t3. split; [exact price|]. split; [cbn[snd]in B,B2;unfold spent in*;lia|]. split; [exact remain2|]. eapply post_trans; [exact Hp1|exact Hp2|]. cbn[fst flatten]. rewrite F1,F2. exact Hlen.
Qed.
End Sequence.
End QcIS.
Module QcIT.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j QcIM QcIN QcIQ.
Import ZArith.
Open Scope N_scope.
Section Conditional.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
Lemma skip_price R P p s t1 n cs bs:credited R P(p,s) ->state_rel s t1 ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++ [0]) ->is_Skip p=true ->exists e,p_next P=Some e/\ (0<=e)%Z.
Proof.
intros H Hs Hev S. apply is_Skip_true in S. subst p.
destruct(H false None s n 0 cs bs t1(evaluate_Skip s)ltac:(discriminate)ltac:(discriminate)Hs eq_refl Logic.I Hev)as(e&ck&t2&E&le&_). exists e. split; [exact E|]. unfold spent in le. cbn[snd]in le. lia.
Qed.
Theorem YhuU R P Q cmp r1 ri c1 c2 s:credited R P(c1,s) ->credited R Q(c2,s) ->credited R(Yhu3 c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var r1 s)as[x|]eqn:Ex; [|injection He as<- <-;congruence].
destruct(get_var_imm ri s)as[y|]eqn:Ey; [|injection He as<- <-;congruence].
destruct(wordSem.word_cmp cmp x y)as[b|]eqn:Eb; [|injection He as<- <-;congruence].
assert(Rx:read_reg r1 t1=x)by(unfold get_var in Ex;exact(sr_regs _ _ _ _ Hs Ex)).
assert(Ry:reg_imm ri t1=y)by exact(state_rel_get_var_imm _ _ _ _(conj Hs Ey)).
assert(Ecmp:wordSem.word_cmp cmp(read_reg r1 t1) (reg_imm ri t1) =SOME b)by(rewrite Rx,Ry;exact Eb).
assert(Encmp:wordSem.word_cmp(negate cmp) (read_reg r1 t1) (reg_imm ri t1) =SOME(negb b))by(rewrite word_cmp_negate,Ecmp;reflexivity).
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca1 Hca2].
cbn[fst flatten]in Hci|- *.
destruct(flatten false c1 n l cs bs)as[xs[nr1 m1]]eqn:F1.
destruct(flatten false c2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
pose proof(YhuR c1 false n l cs bs)as flag1. rewrite F1 in flag1. cbn[FST SND fst snd]in flag1.
pose proof(YhuR c2 false n m1 cs bs)as flag2. rewrite F2 in flag2. cbn[FST SND fst snd]in flag2.
pose proof(skip_price R P c1 s t1 n cs bs first Hs Hev)as skip1.
pose proof(skip_price R Q c2 s t1 n cs bs second Hs Hev)as skip2.
assert(IH1:forall t1',state_rel s t1' ->link_reg t1' =link_reg t1 ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->code_installed(pc t1') (append xs) (labSem.code t1') ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs++bs++ [0]) ->evaluate(c1,s) = (r,s2) ->exists d ck t2, ((is_Skip c1&&is_Skip c2)%bool=false ->charge(Yhu3 c1 c2 P Q)r=Some d) /\ (1+Z.of_N ck<=d+R*spent s s2)%Z/\ (halt_view r<>None ->clock s2<=labSem.clock t2) /\ fc_post r s2 t1' t2 ck(append xs)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(first false r s2 n l cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca1)ltac:(cbn[fst];rewrite F1;exact Hc')Hv')as(e&ck&t2&price&bound&remaining&Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F1 in Hp.
destruct(is_Skip c1&&is_Skip c2)%bool eqn:both.
{ exists(1+e)%Z,ck,t2. split; [discriminate|]. split; [lia|]. auto. }
destruct(YhuP c1 c2 P Q r e both price)as(d&D&le).
exists d,ck,t2. split; [auto|]. split; [lia|]. auto. }
assert(IH2:forall t1',state_rel s t1' ->link_reg t1' =link_reg t1 ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->code_installed(pc t1') (append ys) (labSem.code t1') ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs++bs++ [0]) ->evaluate(c2,s) = (r,s2) ->exists d ck t2, ((is_Skip c1&&is_Skip c2)%bool=false ->charge(Yhu3 c1 c2 P Q)r=Some d) /\ (1+Z.of_N ck<=d+R*spent s s2)%Z/\
((is_Skip c1||is_Skip c2||noret c1||noret c2)%bool=false ->r=None -> (2+Z.of_N ck<=d+R*spent s s2)%Z) /\ (halt_view r<>None ->clock s2<=labSem.clock t2) /\ fc_post r s2 t1' t2 ck(append ys)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(second false r s2 n m1 cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca2)ltac:(cbn[fst];rewrite F2;exact Hc')Hv')as(e&ck&t2&price&bound&remaining&Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F2 in Hp.
destruct(is_Skip c1&&is_Skip c2)%bool eqn:both.
{ exists(1+e)%Z,ck,t2. split; [discriminate|]. split; [lia|].
split; [apply Bool.andb_true_iff in both as[->_];discriminate|]. auto. }
destruct(YhuQ c1 c2 P Q r e both price)as(d&D&le&more).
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
destruct(YhuP(a:=a)Skip c2 P Q None e S2 X)as(d&D&le).
exists d, (1+0), (upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1). split; [exact D|]. split; [unfold spent;lia|]. split; [intros bad;contradiction bad;reflexivity|].
eapply post_jump_sub.
*eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
*apply post_refl,state_rel_with_pc,Hs.
*len_tac.
+destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
*eapply jc_not_taken; [eassumption|exact Ecmp].
*exact Hp.
*cbn[pc upd_pc set_pc]. len_tac.
-  
apply is_Skip_true in S2;subst c2.
rewrite ?append_Append, ?append_List in Hci|- *. rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
ci_split. destruct b.
+destruct(IH1(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
*eapply jc_not_taken; [eassumption|exact Encmp].
*exact Hp.
*cbn[pc upd_pc set_pc]. len_tac.
+rewrite evaluate_Skip in He;injection He as<- <-.
destruct(skip2 eq_refl)as(e&X&Y).
destruct(YhuQ(a:=a)c1 Skip P Q None e ltac:(rewrite S1;reflexivity)X)as(d&D&le&_).
exists d, (1+0), (upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1). split; [exact D|]. split; [unfold spent;lia|]. split; [intros bad;contradiction bad;reflexivity|].
eapply post_jump_sub.
*eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
*apply post_refl,state_rel_with_pc,Hs.
*len_tac.
-  
pose proof(@no_ret_correct a c ffi_t false c1 n l cs bs)as NR1. rewrite F1 in NR1. cbn[FST SND fst snd]in NR1.
pose proof(@no_ret_correct a c ffi_t false c2 n m1 cs bs)as NR2. rewrite F2 in NR2. cbn[FST SND fst snd]in NR2.
destruct nr1; [|destruct nr2];cbn[FST fst]in Hci|- *;rewrite ?append_Append, ?append_List in Hci|- *;rewrite<- ?app_assoc in Hci|- *;cbn[app]in Hci|- *;ci_split.
+destruct b.
*assert(Hrn:r<>NONE)by(intros ->;specialize(NR1 eq_refl s);rewrite He in NR1;discriminate).
destruct(IH1(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Encmp].
-- apply(post_lines _ _ _ _ _(append xs) (append xs++Label n m2 0::append ys)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
*destruct(IH2(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1)
(state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+destruct b.
*destruct(IH1(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1)
(state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
*assert(Hrn:r<>NONE)by(intros ->;specialize(NR2 eq_refl s);rewrite He in NR2;discriminate).
destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Ecmp].
-- apply(post_lines _ _ _ _ _(append ys) (append ys++Label n m2 0::append xs)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
+destruct b.
*destruct(IH1(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)) +1)t1)
(state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
*destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
destruct r as[r'|].
-- exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
++eapply jc_not_taken; [eassumption|exact Ecmp].
++apply(post_lines _ _ _ _ _(append ys) (append ys++LabAsm(Jump(Lab n(m2+1))) (n2w 0) []0::Label n m2 0::append xs++ [Label n(m2+1)0])); [discriminate|exact Hp].
++cbn[pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn[fc_post halt_view OPTION_MAP]in Hp'.
destruct Hp' as(_&_&_&_&_&_&Hpre&Hpc&Hs2).
cbn[pc upd_pc set_pc]in Hpc. cbn[labSem.code upd_pc set_pc]in Hpre.
match goal with|Hj:asm_fetch_aux _ _=SOME(LabAsm(Jump(Lab n(m2+1)))_ _ _),Hl:loc_to_pc n(m2+1)_=SOME ?E|- _=>pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre))as Hj';pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hl Hpre))as Hl';exists d, (1+ (ck+ (1+0))), (upd_pc E t2)end.
split; [apply price;reflexivity|]. split; [specialize(more ltac:(rewrite<- flag1, <- flag2;reflexivity)eq_refl);lia|]. split; [intros bad;contradiction bad;reflexivity|].
set(JT:=LabAsm(Jump(Lab n(m2+1))) (n2w 0) []0::Label n m2 0::append xs++ [Label n(m2+1)0]).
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
End QcIT.
Module QcIU.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j.
Import ZArith.
Import QcIN QcIM.
Section CreditedLoop.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
 
Lemma loop_round R B P(res:option(result a))d:Yhu4 R B=Some P ->cont_loop res=true ->charge B res=Some d -> (d<=R)%Z.
Proof.
unfold Yhu4. intros rule more E. apply cont_loop_IMP in more.
destruct(p_next B)as[x|]eqn:X, (level(p_continue B)0)as[y|]eqn:Y;cbn[zmax]in rule;match type of rule with| (if(?q<=?R)%Z then _ else _)=_=>destruct(Z.leb_spec q R); [clear rule|discriminate rule]
|_=>idtac end;destruct more as[->| ->];cbn[charge]in E;rewrite ?X, ?Y in E;try discriminate E;injection E as<-;lia.
Qed.
Lemma level_tl l k:k<>0 ->level(List.tl l) (k-1)=level l k.
Proof.
intros nz. unfold level. replace(N.to_nat k)with(Datatypes.S(N.to_nat(k-1)))by lia.
destruct l; [destruct(N.to_nat(k-1));reflexivity|reflexivity].
Qed.
 
Lemma loop_exit R B P(res:option(result a)) :Yhu4 R B=Some P ->cont_loop res=false ->charge P(exit_loop res)=charge B res.
Proof.
intros rule stop.
assert(E:P=mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B)
(List.tl(p_break B)) (List.tl(p_continue B)))by(unfold Yhu4 in rule;cbv zeta in rule;match type of rule with(if ?q then _ else _)=_=>destruct q end;congruence).
subst P. clear rule. destruct res as[x|]; [|discriminate stop].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in stop|-*;try reflexivity.
- destruct(N.eqb_spec k 0)as[->|nz]; [reflexivity|]. exact(level_tl _ _ nz).
- apply N.eqb_neq in stop. exact(level_tl _ _ stop).
Qed.
 
Lemma YhuV R B P c1 s:Yhu4 R B=Some P ->credited R B(c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) ->cont_loop res=true ->clock u<>0 ->credited R P(Loop c1,dec_clock u)) ->credited R P(Loop c1,s).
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
match goal with|H1:loc_to_pc n l _=SOME ?P1,H2:loc_to_pc n(l+1)_=SOME ?P2|- _=>rename H1 into Ll;rename H2 into Ll1
end.
assert(Hev1:EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) ((l::cs) ++ ((l+1) ::bs) ++ [0])).
{ unfold is_true in*. rewrite EVERY_Forall in Hev|- *. cbn[app]. constructor; [rewrite Ll;reflexivity|].
apply Forall_app in Hev as[Hc Hbs]. apply Forall_app;split; [exact Hc|].
constructor; [rewrite Ll1;reflexivity|exact Hbs]. }
destruct(body_price false res s1 n(l+2) (l::cs) ((l+1) ::bs)t1 E1
ltac:(intros ->;destruct(cont_loop(SOME Error))eqn:X; [discriminate X|];injection He as<- <-;exact(Hr eq_refl))ltac:(intros ->;cbn[cont_loop exit_loop]in He;injection He as<- <-;exact(Ht eq_refl))Hs Hca ltac:(cbn[fst];rewrite F1;ci_at)Hev1)as(d&ck&t2&paid&bound&remain&Hp). cbn[snd]in bound.
cbn[fst]in Hp. rewrite F1 in Hp. cbn[FST fst]in Hp.
match goal with|H:asm_fetch_aux _ _=SOME(LabAsm(Jump(Lab n l))_ _ _) |- _=>rename H into Hjmp
end.
destruct(cont_loop res)eqn:Ecl.
-  
assert(J: (forall ck1,labSem.evaluate(labSem.set_clock(labSem.clock t1+ck+ck1)t1) =labSem.evaluate(labSem.set_clock(labSem.clock t2+ck1)t2)) /\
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
ptr_reg len_reg ptr2_reg len2_reg link_reg];rewrite R1,R2,R3,R4,R5;exact Hca)ltac:(cbn[fst flatten];rewrite F1;cbn[FST fst];rewrite ?append_Append, ?append_List;rewrite<- ?app_assoc;cbn[app];subst t1';cbn[pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];exact(code_installed_isPREFIX _ _ _ _(conj(Hci_all Logic.I)Hpre)))ltac:(subst t1';exact(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev Hpre))))as(e&ck3&t3&paid3&bound3&remain3&Hp3).
cbn[fst flatten]in Hp3. rewrite F1 in Hp3. cbn[FST fst]in Hp3.
rewrite ?append_Append, ?append_List in Hp3. rewrite<- ?app_assoc in Hp3. cbn[app]in Hp3.
exists e, (ck+ck3),t3. split; [exact paid3|]. split;
[clear - cheap bound bound3 Ec0;cbn[fst snd]in bound3;unfold spent in*;change(clock(dec_clock s1))with(clock s1-1)in bound3;rewrite N2Z.inj_sub in bound3 by lia;rewrite N2Z.inj_add;change(Z.of_N 1)with 1%Z in bound3;lia|]. split; [exact remain3|].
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
End QcIU.
