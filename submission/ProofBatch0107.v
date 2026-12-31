From Candidate Require Import ProofBatch0073 ProofBatch0072 ProofBatch0066 ProofBatch0064 ProofBatch0007 ProofBatch0045 ProofBatch0037 ProofBatch0039 ProofBatch0046 ProofBatch0025 ProofBatch0012 ProofBatch0000 ProofBatch0059 ProofBatch0106 ProofBatch0024 ProofBatch0082 ProofBatch0036 ProofBatch0026 ProofBatch0023 ProofBatch0013 ProofBatch0028 ProofBatch0035 ProofBatch0002 ProofBatch0099 ProofBatch0100 ProofBatch0006 ProofBatch0054 ProofBatch0001 ProofBatch0084 ProofBatch0022 ProofBatch0021 ProofBatch0091 ProofBatch0081 ProofBatch0057 ProofBatch0097 ProofBatch0095 ProofBatch0096 ProofBatch0055 ProofBatch0062 ProofBatch0011 ProofBatch0014 ProofBatch0003 ProofBatch0005 ProofBatch0010 ProofBatch0058 ProofBatch0056 ProofBatch0078 ProofBatch0098 ProofBatch0090 ProofBatch0067 ProofBatch0034 ProofBatch0047 ProofBatch0018 ProofBatch0075 ProofBatch0085 ProofBatch0070 ProofBatch0089 ProofBatch0083 ProofBatch0063 ProofBatch0086 ProofBatch0080 ProofBatch0087 ProofBatch0009 ProofBatch0008 ProofBatch0004 ProofBatch0076 ProofBatch0043 ProofBatch0052 ProofBatch0092 ProofBatch0077 ProofBatch0032 ProofBatch0040 ProofBatch0093 ProofBatch0071 ProofBatch0103 ProofBatch0105 ProofBatch0044 ProofBatch0051 ProofBatch0088 ProofBatch0061 ProofBatch0065 ProofBatch0101 ProofBatch0094 ProofBatch0074 ProofBatch0068 ProofBatch0060 ProofBatch0102 ProofBatch0038 ProofBatch0041.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Stdlib Require ZArith.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.coretypes Require option.
Module QbtW.
Import QQa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QEw QIB Qf2 Qko QHc LinRel QEW QJy QKG QLd QqD Qys Qao QFT QdK QfO QuE QLR QyT QDK QJ Qaq Qaf QN QT QG QpC SiteEm QrX QU Qvk.
Import QbtR QbtQ QbtN Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import QAT QbBj QbBk QbBl QbBm QbBn.
Local Definition modular_helpers_lh f:=YeQs f||memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:YTS isWR(Qf2.bodyof mR)rS modular_helpers_lh=true.
Proof. vm_compute;reflexivity. Qed.
Local Example modular_portable_lh:YpT mR=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example memcpy_decl_lh:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_lh:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_lh:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One); (strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_lh:YeY(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_lh:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"], (Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rS].
Local Opaque Yi.
Local Lemma evaluated_nth_lh {A B}(f:A->option B)xs ys i x y:extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.
Local Lemma relative_argument_room_lh {F}(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YUy scratchStart(i,(0%Z,[(j,1%Z)]))vs ->w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQW vs j 1%Z[]len AtL),YeQV in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma mapped_argument_length_lh {A B}(f:A->option B)xs ys:extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.
Local Lemma entered_values_length_lh {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YQ2 _ _ Shape).
Qed.
Local Lemma entered_arguments_length_lh {F}(s:state 64 F)f args body ls rt params rt0:code s=Yi ->QJ.entry_call s f args body ls rt -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.
Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_lh))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydv s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_lh eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_lh eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(relative_argument_room_lh s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(Ybet(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof scratch_word_lh;lia)ltac:(lia)).
Qed.
Local Lemma modular_zero_frame_lh {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_lh))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_lh eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_lh eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(relative_argument_room_lh s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
refine(YcOO(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_lh;lia.
- lia.
Qed.
Local Lemma modular_buffer_frame_lh {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_lh))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_lh eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_lh eq_refl eq_refl)as(n&_&EvalL&Size).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_lh eq_refl eq_refl)as(total&_&_&Length).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_lh eq_refl eq_refl)as(off&_&_&Offset).
pose proof(relative_argument_room_lh s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")_ _ ls rt r Code buffer_quiet_lh Enter Run Flow)as(ret& ->).
pose proof scratch_word_lh as Narrow.
destruct(YbVm(set_locals ls(dec_clock s))t dst n total off ret Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.
Import QbBo.
Theorem Yh9V input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site mR args ->QJ.entry_call caller mR args(Qf2.bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yh9N ev a -> @YfGL HostMemory.HostMemory a ->Yh9C a caller(Qf2.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller mR args _ ls rt Decls Visit modular_portable_lh Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_lh;lia).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(Yh9L isWR caller mR args _ ls rt ev off Code modular_portable_lh Entry Active Record Which eq_refl Above _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart(Qf2.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok) (b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeQS)retsR_sound rrelR_sound).
- exact(YeQT scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ en Code _ _ AtSite)as Cs.
pose proof(YU4 isWR(Qf2.bodyof mR)en rS modular_helpers_lh b be p s f actual Code modular_helpers_checked_lh At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeQU scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold modular_helpers_lh in Checked;apply orb_true_iff in Checked as[Heap|Other].
+apply Yh9O;intros r out Run _;exact(YeQv s out f actual bd als art r Cs Heap Enter Run a).
+apply Yso in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YDE caller mR args _ ls rt ev Code modular_portable_lh Entry Active _ _ AtSite)as Current.
exact(Yh9P s(strlit "charge_gas")actual bd als art ev a[]Cs eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)(path_mapped _ _ _ _ Map AtSite)).
*apply Yh9O;exact(modular_buffer_frame_lh s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply Yh9O;exact(modular_copy_frame_lh s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply Yh9O;exact(modular_zero_frame_lh s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply Yh9O;apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_lh s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_lh))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YeQX scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbtW.
Module QbtX.
Import Ql2 QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8B QfZ Qf2 QCy Qym QZj Q8p QbBU QbBV QbBX Q93 QbBh QAT QrX Qck Qag Qao QG QJ Qaq Qaf QN QT QY Qko Qcf QaP QaU QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QU1 QbBj QbBk QbBl QbBm QbBn QbBo QbtN QbtR QbtS QbtT QbtU QbtV QbtW.
Import QfZ QrX QaP QbD QDJ Qbc QcZ Qaj QpC SiteEm QaU QJ Qaf QN QT Qcf Qaq.
Local Opaque evaluate.
Local Example dispatch_routes_portable:forallb(fun p=>forallb YpT(callees p)) (invariant_sites Yme YhR)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh9W {F}(en t:state 64 F)r(a:word 64):code en=Yi -> (forall site s f args body ls rt,In site(invariant_sites Yme YhR) ->reached YhR en site s ->YN site f args ->YpT f=true ->QJ.entry_call s f args body ls rt ->Yh9C a s body ls) ->evaluate(YhR,en)=(r,t) ->Yah r ->YCM t a<=YCM en a.
Proof.
intros Code Calls Run Flow.
set(P:=fun s:state 64 F=>YCM s a<=YCM en a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P,YCM;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:Yej YhR en P YhR).
{ refine(YbQM YhR en P Same Yme YbQR YhR complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(YdD _(@YhH F)p Pure s u o(YJ _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:YpT f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[callees];left;reflexivity. }
refine(N.le_trans _ _ _ _ Prior).
exact(Calls site s f args body ls rt Member At Here Portable Entry o u Eval Out). }
exact(Keep en r t(reached_root _ _) (N.le_refl _)Run ltac:(destruct r;[exact Flow|contradiction])).
Qed.
Local Definition dispatch_cases_lh:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_lh:forallb(fun f=>memb f dispatch_cases_lh)YeOd=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma portable_cases_lh f:YpT f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YpT;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yso _ _(proj1(forallb_forall _ _)portable_cases_checked_lh f In))as Cases.
unfold dispatch_cases_lh in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev_lh:Ynj(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma declared_code_lh input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.
Theorem Yh9X input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args YhR ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yh9N ev a ->let en:=set_locals ls(dec_clock caller)in evaluate(YhR,en)=(r,t) ->Yah r ->YCM t a<=YCM caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Run Flow.
pose proof(declared_code_lh input ctxt initial k Decls)as C0.
pose proof(YJ _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YhR en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YBv _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)as Preserve.
pose proof(Yh9W en t r a Code)as Frame.
refine(Frame _ Run Flow).
intros p s f actual bd als art _ At Called Name Enter.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yai _ _(proj1 active_writer_table)YhR en p s Code Preserve At));exact Active. }
pose proof(YJ YhR en Code p s At)as Cs.
pose proof(Qcf.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_lh f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(Yh9Q input ctxt initial k p s f actual als art ev a Decls Actual B1 Called Enter Current Record Above Outside).
- exact(Yh9T input ctxt initial k p s f actual als art ev a Decls Actual B2 Called Enter Current Record Above Outside).
- exact(Yh9S input ctxt initial k p s f actual als art ev a Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yh9R input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside).
- refine(Yh9U input ctxt initial k p s f actual als art ev a Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfG2 input ctxt initial k q u inverse_args inv ils irt a Decls InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yh9V input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside(Y33 _ Above)).
Qed.
End QbtX.
Module QbtY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbtX Qbem Qbg7 Qbg6 QbtN QZ QT Qag Qcf QiS Qaa Qao Qje QaG Qah QaU QQ QbM Qac Qai QfZ QbBT QdC QbBu Qaf Qaq QJ Qab Q1c QY QN QG Qa3 Qf3 QjX.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import lemmas.
Local Opaque evaluate Yi guestAst.
Theorem Yh9Y input ctxt s0 k p z outcome child floor a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->Yhw p child floor ->scratchStart<=w2n floor ->w2n floor<w2n child ->scratchStart<=w2n a -> (w2n a<=w2n floor \/w2n child<=w2n a) ->evaluate(prologue,p) = (outcome,z) ->Yah outcome ->lower<=clock z -> (forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yah r ->lower<=clock y ->forall w, (w=a \/w2n floor<w2n w) ->memory y w=memory x w) -> (forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yah r ->lower<=clock y ->YCM y a<=YCM x a) ->YCM z a<=YCM p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter:forall site x args,reached prologue p site x ->YN site(strlit "emit_transfer_log")args ->Yhw x child floor).
{ intros site x args At Call.
apply(Yuy p x child floor Record Fresh).
intros w Later.
refine(YYW input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;try eassumption;now right. }
apply(YfEG p z(fun t=>YCM t a<=YCM p a)lower outcome(YJ _ _ Code _ _ Root)Run Flow Clock).
- intros u t E Prior;unfold YCM;rewrite(f_equal fst E:memory t=memory u);exact Prior.
- reflexivity.
- intros site f args x b ls rt r y Writer Call At Entry Eval Good Time Prior.
refine(N.le_trans _ _ _ _ Prior).
destruct(Y50 f Writer)as[->|[->| ->]].
+apply Yh9A;exact(Move site x args b ls rt r y At Call Entry Eval Good Time a(or_introl eq_refl)).
+exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
+apply Yh9A;exact(YgfM input ctxt s0 k p site x args b ls rt child floor a D Code Root Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yh9Z input ctxt s0 k lower(s t:S)child cr msg out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->YF s child ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl s child 112=panSem.Word msg ->YzG s child cr msg ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->spendable z child<=spendable en child.
Proof.
intros D U Pairs Time R Ev Fr Lo Gap Ptr Q Run en z r Rp Frame Body Flow.
assert(M:mapped s).
{ refine(path_mapped _ _ _ _ _ R).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)). }
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(B:forall i,i=64 \/i=192 ->Ybn z child i<=Ybn en child i).
{ intros i Which.
set(a:=(child+n2w i)%w).
assert(Band:w2n child<=w2n a)by(unfold a;rewrite Yo by lia;lia).
pose proof(Ya8 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=reached_trans _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YJ _ _(proj1 M)_ _ Rp).
assert(Even:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yo by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(Yh9Y input ctxt s0 k en z r child(cr+n2w 103)%w a lower D Site Even Fr _ ltac:(lia)ltac:(lia)Above(or_intror Band)Body Flow ltac:(lia)_ _).
- change(Yhw(Yj en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(Y2n input ctxt s0 k lower s en cr child msg D U Pairs R ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YJ _ _ Ce _ _ AtY).
assert(Target:b=YhR)by(rewrite(Qcf.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(Yh9X input ctxt s0 k site y args ls rt child a o v D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above(ex_intro _ i(conj Which eq_refl))Eval Good). }
exact(N.add_le_mono _ _ _ _(B 64(or_introl eq_refl))(B 192(or_intror eq_refl))).
Qed.
End QbtY.
Module QbtZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbrp Qbem QbtY Qbg7 Qbg6 QZ QT Qag Qcf Qf6 QdZ Qhy Qck QiS Qaa QbK Qao QaG Qn3 QbJ QaU QQ QbM Ql2 Qac Qai QfZ Qm3 QdC Qaf QJ Qab QY QN QG Qa3 Qf3 QjX QbAj Qk2 QAb QfN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh9a input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yl s ev 112=panSem.Word msg ->YzG s ev rec msg ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ spendable t ev<=spendable s ev/\ (forall a,w2n rec<=w2n a ->(w2n a<=w2n rec+103 \/w2n ev<=w2n a) ->Yg3r ev a ->Ye9 ev rec a ->memory t a=memory s a).
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YVt _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "ev")=Some(ValWord ev) /\ spendable before ev<=spendable z ev/\ forall a,Ye9 ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));destruct(Bind _ B)as(Ez&Cz).
split;[exact B|split;[exact Logic.I|]].
unfold spendable,Ybn,Yl;rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact Cz|split;[exact Ez|split;[reflexivity|intros;reflexivity]]].
- destruct(Yie handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(Yiq z(strlit "evm_empty")).
refine(YtR _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YoY st u ev rec err rv[strlit "ev"]eq_refl Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YME st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v)).
split;[exact B|split;[reflexivity|]].
rewrite(f_equal globals Res:globals before=globals u).
split;[exact Cu|split;[rewrite(Keys _(or_introl eq_refl));exact V|split]].
+change(spendable(Yj before)ev<=spendable(Yj z)ev).
rewrite Res,<-Hst;exact(Yh63 st u ev rec err rv Mst Fr Gap V R Em Loc Hand).
+intros a Away;rewrite(f_equal memory Res:memory before=memory u),(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Eb&Debit&Kb).
destruct(YLn _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory before a).
{ intros a Safe;rewrite(f_equal memory End:memory t=memory last);destruct W as[Eq|(_&H)];[rewrite Eq;reflexivity|exact(H _ Safe)]. }
assert(P:Yl en ev 112=panSem.Word msg)by(unfold Yl;rewrite Mem;exact Ptr).
assert(Ee:YF en ev)by(unfold YF;now rewrite Glo).
unfold YF;rewrite Gt;split;[exact Eb|split;[exact Rb|split]].
- pose proof(Yh9Z input ctxt s0 k lower s t ev rec msg ret D U Pairs Time Rs Act Fr Rlow Gap Ptr Mode Run en z rr Site Entry B Flow)as Z.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
transitivity(spendable before ev).
+unfold spendable,Ybn,Yl;rewrite !Keep;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
+transitivity(spendable z ev);[exact Debit|].
change(spendable z ev<=spendable(Yj s)ev);rewrite<-Entry;exact Z.
- intros a Low Band Out Away;rewrite(Keep a(proj2 Away)),(Kb a Away),<-Mem.
pose proof(Ya8 _ _ _ _ _ _ _ _ Site Run B)as T.
assert(Floor:w2n(rec+n2w 103)%w=w2n rec+103)by(rewrite Yo by(pose proof(w2n_lt ev);lia);reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z rr ev(rec+n2w 103)%w a lower D Ren Ee Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)B Flow ltac:(lia)_ _).
+change(Yhw(Yj en)ev(rec+n2w 103)%w);rewrite Entry;exact(proj2(proj2 Mode)).
+intros site x args b ls rt o y At Call Enter Eval Good _ w Later.
exact(Y2n input ctxt s0 k lower s en rec ev msg D U Pairs Rs ltac:(rewrite Run;exact Time)Act Fr Ptr Rlow Mode Site Entry w ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Enter o y Eval Good).
+intros site y args b ls rt o v AtY Call Enter Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)AtY));exact Ee. }
assert(Cy:code y=Yi)by exact(YJ _ _ C _ _ AtY).
assert(Target:b=YhR)by(rewrite(Qcf.entry_body y _ _ _ _ _ Cy Enter);reflexivity).
subst b.
exact(Yg4R input ctxt s0 k site y args ls rt ev a o v D(QY.reached_trans _ _ _ _ _ _ Ren AtY)Call Enter Ay Fr Above Out(Y33 a Above)Eval Good).
Qed.
End QbtZ.
Module Qbta.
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
Import QgL QJL Qbg4 Qbg6 QdA QFl QZ QT Qbj Quh QJ QN Qk4 Qae Qbs Qba Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yh9b(s en:S)m:YZ s ->reached Ybl s(Yh guestFn_start_child)en ->transfer_arguments s en m ->globals en=globals s|+ (strlit "scratch_ptr",ValWord m) -> (forall a,w2n a<scratchStart ->memory en a=memory s a) ->YBk s ->YgiK en m.
Proof.
intros(hp&fp&sp& (Hp&_) &_&Limit&_&_&_&Al&_)At Args G Old Rows.
apply NNPP;intro Miss.
refine(YgiL s en en m hp _ _(fun i I=>eq_refl)Args Miss Rows).
- constructor.
+exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Hp.
+exact Al.
+exact(conj(N.le_refl _)Limit).
+rewrite G,FLOOKUP_UPDATE;reflexivity.
+rewrite G,FLOOKUP_UPDATE;reflexivity.
+exact(YbJ _ _ _ _ At).
+exact(reached_byte_order _ _ _ _ At).
+intros;apply Old;lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yh9c(s en:S)m hp:table_heap_frame s en hp hp ->FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->Yl en m 16=Yl s m 16 ->Yl en m 32=Yl s m 32 ->YgiK s m ->YgiK en m.
Proof.
intros Frame J L16 L32(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient& (R&Ix&Fld&Links) &Log&From&To&A&B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(Ysm s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
assert(Lift:forall key,Yct bs tx anchor fence first s key ->Yct bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yci s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxh s en bs tx anchor fence first hp hp Frame X Y)). }
rewrite J,L16,L32;exact(conj Log(conj From(conj To(conj(Lift sender A) (Lift recipient B))))).
Qed.
End Qbta.
Module Qbtb.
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
Import QdF QZ Qhh QT QU Qc5 QaN QaI Qam QQ QJ Qacw Qaj Qm4 Qa5v QN Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Theorem Yh9d {F} root(start:state 64 F)fields(s t:state 64 F)rec ret:reached root start(fill_resume fields)s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) -> (forall off key,List.In(off,key)fields ->off<104/\ exists w,Ya s key w) ->evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\ mapped entry/\ globals entry=globals s/\ (forall a,~YKi rec a ->memory entry a=memory s a) /\ YaxQ fields s entry rec/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final.
Proof.
revert s;induction fields as[|[off key]rest IH];intros s Path M Rec Keys E;pose proof(proj1 M)as C.
- destruct(Yrk _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &L&Call&End).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by exact(YdA6 _ _ _ _ _ _ E).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[eapply reached_child;[eapply reached_child;[exact Path|apply seq_left_run]|eapply(called_run _ _ _ _ _ _ One);exists[];auto]|];split;[exact M|];split;[reflexivity|split;[intros;reflexivity|split;[intros slot H;reflexivity|auto]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
destruct(YcV _ _ _ _ _ _ E)as(u&Put&Tail).
destruct(YbQ s u _(Var Local key)_ w(YdJ _ _ _ _ Rec)W Put)as(_&Cell&Other).
destruct(Ybm _ _ _ _ Put)as(Lu&Gu).
destruct(IH u(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Put)) (YI _ _ _ _ Put M)ltac:(rewrite Gu;exact Rec))as(entry&last&out&At&Code&Cur&Keep&Fields&Start&End).
+intros i k H;destruct(Keys i k(or_intror H))as(R&x&X);split;[exact R|exists x;unfold Ya;rewrite Lu;exact X].
+exact Tail.
+exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split;[|split;[|auto]]].
{ intros a A;rewrite Keep by exact A;apply Other;intro Eq;apply A;exists off;auto. }
intros slot S;specialize(Fields slot S);cbn[saved_key];destruct(saved_key rest slot)as[k|]eqn:Which.
*intros v V;apply Fields;unfold Ya;rewrite Lu;exact V.
*destruct(N.eqb_spec off slot)as[->|Diff].
-- intros v V;rewrite Fields;unfold Ya in V,W;rewrite V in W;injection W as<-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(YdC rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence.
Qed.
Theorem Yh9e {F} root(start s t:state 64 F)rec parent prev kind msg sp fp ret:reached root start Ynz s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent prev kind msg ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->YiW s(strlit "csnap"::YfT) ->evaluate(Ynz,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\(forall a,~YKi rec a ->memory entry a=memory s a) /\Yjk entry rec parent prev kind msg/\ Yl entry rec 48=panSem.Word sp/\Yl entry rec 56=panSem.Word fp/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path Map Rec Link W SavedFp Keys E;pose proof(proj1 Map)as C;unfold Ynz in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold YaxP in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YKh,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YKh ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YKh List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfT List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume YKh)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity. }
destruct(Yh9d root start YKh u last rec ret Here Map Rec Ks Tail)as(entry&final&out&At&Me&Ge&Keep&Fields&Start&End).
exists entry,final,out;split;[exact At|];split;[exact Me|split;[exact Ge|split;[exact Keep|split]]].
- destruct Link as(P&V&K&M).
assert(NoStore:forall i,List.In i[0;8;16;40] ->Yl entry rec i=Yl u rec i).
{ intros i[<-|[<-|[<-|[<-|[] ]]]];lazymatch goal with|-Yl _ _ ?i=_=>exact(Fields i ltac:(lia))end. }
assert(Zero:memory entry rec=memory u rec)by(pose proof(NoStore 0 ltac:(cbn;auto))as Z;unfold Yl in Z;rewrite(proj1 WORD_ADD_0)in Z;exact Z).
unfold Yjk;rewrite Zero,!NoStore by(cbn;auto);repeat split;assumption.
- split;[|split;[|exact(conj Start End)]].
+apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W.
+apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact SavedFp.
Qed.
End Qbtb.
Module Qbtc.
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
Import Qbtb QdF QlV QCl QZ Qhh QT Qa2 QU Qcl Qc5 Qaa QaiZ QbK Qao QaG QbJ QaY QbF2 QQ QXQ QgM Qp2 QzQ QJ Qaj Qju Qk6 QN QqM Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Parameters.
Local Opaque guestAst.
Import Qjv Qag Qpz QJm QcQ QiS Qje QwY Qxz Qbj Qbs Qae QaP.
Definition Yh9f {F}(s head:state 64 F)child rec:Prop:= (exists hp,table_heap_frame s head hp hp) /\ FLOOKUP(globals head)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") /\ Yeq(w2n rec)(globals head) /\Yhw head child(rec+n2w 103)%w.
Theorem Yh9g {F} root(start s t:state 64 F)parent prev msg fp gas bank ret:reached root start(Yh guestFn_start_child)s ->mapped s ->YZ s ->empty_word s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->YiW s YfT ->FLOOKUP(globals s)YBG=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord msg) ->w2n fp<=w2n msg ->w2n msg+176<=w2n prev ->Yl s msg 40=panSem.Word gas ->Yl s msg 48=panSem.Word bank ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists head last out child rec,reached root start(Yh guestFn_frame_start)head/\mapped head/\empty_word head/\ YF head child/\FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) /\ YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\w2n child+280<=w2n msg/\ Yjk head rec parent prev(n2w 1)msg/\Yl head child 112=panSem.Word msg/\ Yl head child 32=panSem.Word(n2w 0) /\Yl head child 64=panSem.Word gas/\ Yl head child 192=panSem.Word(n2w 0) /\ (forall a,w2n msg<=w2n a ->memory head a=memory s a) /\ Yh9f s head child rec/\ evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yx t=Yx last.
Proof.
intros Path Ms A Empty Ev Cur Cm0 K0 Keys0 Fp Sp Order Below BodyGas BodyBank E.
destruct(YfXF root start s t msg ret Path Cm0 K0 Keys0 E)as(fin&Site&Run&Time&Data&Cm&K&Keys).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
change(evaluate(Seq(discard "frame_open" Y53)Ynz,u)=(Some(panSem.Return ret),fin))in Run.
destruct(Yrk _ _ _ _ _ _ Run)as(vs&b&ls&sh&value&opened&Args&Lookup&Open&After).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ Run Args Lookup Open)as Fall.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Fall))as Ready.
pose proof(evaluate_clock _ _ _ _ Fall)as Earlier.
cbn[Y53 extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Lookup;change(code u)with(code s)in Lookup;rewrite(proj1 Ms),YaeG in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Open with evaluate(_,?x)=_=>set(entry:=x)in*end.
lazymatch type of After with evaluate(_,?x)=_=>set(ready:=x)in*end.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt prev);lia).
pose proof(Ybt entry msg 120)as L.
pose proof(YHC entry opened parent msg fp msg _ value Ms Ev eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Open)as Fit.
assert(C:Yq6 entry)by(exists prev;exact Cur).
pose proof(YH2 entry opened _ Ms A Open Logic.I)as Arena.
destruct(YVO entry opened parent(n2w 1)msg fp msg _ _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Fit Open Arena)as(child&rec& -> &Act&Current&Bottom&Gap&_).
destruct(YdZW entry opened parent(n2w 1)msg _ Ms A Ev C eq_refl eq_refl Open)as(ch& [= <-] &_&Fr&Zero&_).
destruct(YaxD entry opened parent(n2w 1)msg fp msg _ gas bank _ Ms Ev C eq_refl eq_refl Fp Sp Order(N.le_refl _)Room L Fit BodyGas BodyBank Open)as(ch&Far& [= <-] &_&Top&Ptr&Charge&_).
destruct(YazG entry opened parent(n2w 1)msg fp msg _ gas bank _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Fit BodyGas BodyBank Open)as(ch& [= <-] &_&_&_&Spill).
destruct(Y5A entry opened parent prev(n2w 1)msg _(proj1 Ms)Ev Cur eq_refl eq_refl Open)as(c&r& [= <-] &_&Cr&Link).
rewrite Current in Cr;injection Cr as<-.
destruct(Keys(strlit "child_mark")ltac:(cbn[YfT List.In List.map];intuition))as(mark&Mark).
destruct(Keys(strlit "child_mem_mark")ltac:(cbn[YfT List.In List.map];intuition))as(mem&Mem).
destruct(Yh9e root start ready fin rec parent prev(n2w 1)msg mark mem ret Ready(YI _ _ _ _ Open Ms)Current Link Mark Mem Keys After)as(head&last&out&At&Mh&Gl&Keep&Saved&_&_&Start&End).
assert(H:forall a,w2n child<=w2n a ->memory head a=memory opened a).
{ intros a I;apply Keep;intros(i&B& ->);rewrite Yo in I by lia;lia. }
assert(Fields:forall i,i<280 ->Yl head child i=Yl opened child i).
{ intros i I;apply H;rewrite Yo by lia;lia. }
exists head,last,out,child,rec.
split;[exact At|split;[exact Mh|split]].
- unfold empty_word;rewrite Gl;exact(YtR _ entry _ _(strlit "evm_empty")Empty Open).
- unfold YF;rewrite Gl.
split;[exact Act|split;[exact Current|split;[exact Fr|split;[exact Bottom|split;[exact Gap|split;[exact Top|split;[exact Saved|]]]]]]].
rewrite !Fields by lia.
split;[exact Ptr|split;[exact Zero|split;[exact Charge|split;[exact Spill|split]]]].
+intros a B;rewrite H by lia;exact(Far Empty a B).
+split;[|exact(conj Start(eq_trans Data End))].
destruct A as(hp&f&sp& (Hp&Fp1&Sp1) &Ord).
unfold YBG in Fp;unfold scratch_key in Sp.
rewrite Fp in Fp1;injection Fp1 as<-;rewrite Sp in Sp1;injection Sp1 as<-.
assert(PtrA:YaI entry hp fp msg)by(exact(conj Hp(conj Fp Sp))).
destruct(YXc entry opened parent(n2w 1)msg hp fp msg _ Ms Empty PtrA Ord(or_intror(N.le_refl _))Room Fit Ev C eq_refl eq_refl Open)as(Ho&Heap&_).
assert(Gentry:globals head=globals opened)by exact Gl.
assert(Kept:forall key,List.In key Yzf ->FLOOKUP(globals head)key=FLOOKUP(globals s)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[Check Key].
rewrite Gentry,(Yap key _ Check(Yh guestFn_frame_open,entry) (proj1 Ms)Key _ _ Open);reflexivity. }
split.
*exists hp;constructor.
-- exact Hp.
-- unfold Yn;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
-- exact(conj(N.le_refl _)(proj1(proj2 Ord))).
-- exact(Kept _(or_intror(or_introl eq_refl))).
-- exact(Kept _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Mh),(proj2 Ms).
-- exact(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))).
-- intros a Early;assert(Low:w2n a<scratchStart)by(destruct Ord as(_&Lim&_);lia).
rewrite Keep;[exact(Heap a Low)|intros(i&I& ->);rewrite Yo in Low by lia;lia].
*split.
-- assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbN _ _(YbK _ 10)_ Check entry opened _(proj1 Ms)Open);reflexivity.
-- split.
++destruct(YbVY entry opened parent(n2w 1)msg fp msg _ _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Fit Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Current in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto.
++destruct(YfRZ entry opened parent(n2w 1)msg fp msg(ValWord child)Ms Ev C eq_refl eq_refl Fp Sp ltac:(destruct Ord as(_&_&O3&_);exact O3)Order ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Current in Cur3;injection Cur3 as<-.
apply(Yuy opened head child _ Fr Fo);intros cell Later.
apply Keep;intros(i&I& ->);rewrite !Yo in Later by lia;lia.
Qed.
End Qbtc.
Module Qbtd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbWa QZ QT Qag Qck QiS Qao Qam QbBq QaU Qbn QfZ QbBj Q9d QdC QZE Qjr Qaf QJ QbD Qab Qaj Qdu QY QN QG Qak QbtX QbtN QbtR Qaa Qf3 Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh9h input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Yk8 mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yh9N ev a ->evaluate(Yk8,mid)=(r,last) ->YaZ r ->YCM last a<=YCM mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YJ _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\YCM s a<=YCM mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P,YCM;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yej Yk8 mid P Yk8).
{ refine(YzA _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Ygp _ YbT8 p Q s t rr(YJ _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YJ _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbT8 _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(YhR,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args YhR ls rt)by(exists vs;auto).
split.
*pose proof(YBv _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Ynj(strlit "run_precompile")=true))as B.
rewrite(Yap _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*refine(N.le_trans _ _ _(Yh9X input ctxt initial k p s args ls rt ev a rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside Body Good)_).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active(N.le_refl _))Run Flow)).
Qed.
Theorem Yh9i input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yh9N ev a ->Yl en ev 112=panSem.Word msg ->YiQ en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->YCM t a<=YCM en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YJ _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8X en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ unfold YCM;rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YYN en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq YvA Yk8):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YvA Yk8)(YD9 en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Yk8 mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
unfold YCM;rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite<- (f_equal fst Same:memory mid=memory en).
exact(Yh9h input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch ltac:(destruct r;exact Flow||contradiction)).
Qed.
Theorem Yh9j input ctxt initial k en ev msg r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->Yl en ev 112=panSem.Word msg ->YiQ en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->spendable t ev<=spendable en ev.
Proof.
intros D Site Active Record Ptr Quiet Run Flow.
assert(B:forall i,i=64 \/i=192 ->Ybn t ev i<=Ybn en ev i).
{ intros i Which.
assert(Above:scratchStart<=w2n(ev+n2w i)%w).
{ pose proof Record as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Lo.
rewrite Yo by(destruct Which as[->| ->];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Yh9i input ctxt initial k en ev msg _ r t D Site Active Record Above(ex_intro _ i(conj Which eq_refl))Ptr Quiet Run Flow). }
exact(N.add_le_mono _ _ _ _(B 64(or_introl eq_refl))(B 192(or_intror eq_refl))).
Qed.
End Qbtd.
Module Qbte.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbWa QZ QT Qag Qf6 QdZ Qhy Qck QiS QbK Qao QaG QbBq QbJ QaU QQ Qac QbBj Q9d QdC Qjr QJ Qab Qdu QY QN QG QbAj Qk2 QAb QfN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbtd Qbrp Qaa Qf3 Qa3 Qol Qm3 QbF2.
Theorem Yh9k input ctxt s0 k s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yl s ev 112=panSem.Word msg ->YiQ s msg ->w2n msg+176<=dimword 64 ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ spendable t ev<=spendable s ev/\ (forall a,scratchStart<=w2n a ->Yg3r ev a ->Ye9 ev rec a ->memory t a=memory s a).
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Quiet Room Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YVt _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "ev")=Some(ValWord ev) /\ spendable before ev<=spendable z ev/\ forall a,Ye9 ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));destruct(Bind _ B)as(Ez&Cz).
split;[exact B|split;[exact Logic.I|]].
unfold spendable,Ybn,Yl;rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact Cz|split;[exact Ez|split;[reflexivity|intros;reflexivity]]].
- destruct(Yie handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(Yiq z(strlit "evm_empty")).
refine(YtR _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YoY st u ev rec err rv[strlit "ev"]eq_refl Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YME st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v)).
split;[exact B|split;[reflexivity|]].
rewrite(f_equal globals Res:globals before=globals u).
split;[exact Cu|split;[rewrite(Keys _(or_introl eq_refl));exact V|split]].
+change(spendable(Yj before)ev<=spendable(Yj z)ev).
rewrite Res,<-Hst;exact(Yh63 st u ev rec err rv Mst Fr Gap V R Em Loc Hand).
+intros a Away;rewrite(f_equal memory Res:memory before=memory u),(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Eb&Debit&Kb).
destruct(YLn _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory before a).
{ intros a Safe;rewrite(f_equal memory End:memory t=memory last);destruct W as[Eq|(_&H)];[rewrite Eq;reflexivity|exact(H _ Safe)]. }
assert(Q:YiQ en msg)by(exact(YfXP s en msg Room(f_equal memaddrs Entry)ltac:(intros;now rewrite Mem)Quiet)).
assert(P:Yl en ev 112=panSem.Word msg)by(unfold Yl;rewrite Mem;exact Ptr).
assert(Ee:YF en ev)by(unfold YF;now rewrite Glo).
unfold YF;rewrite Gt;split;[exact Eb|split;[exact Rb|split]].
- pose proof(Yh9j input ctxt s0 k en ev msg rr z D Ren Ee Fr P Q B Flow)as Z.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
transitivity(spendable before ev).
+unfold spendable,Ybn,Yl;rewrite !Keep;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
+transitivity(spendable z ev);[exact Debit|].
change(spendable z ev<=spendable(Yj s)ev);rewrite<-Entry;exact Z.
- intros a Above Out Away;rewrite(Keep a(proj2 Away)),(Kb a Away).
rewrite(Yg4T input ctxt s0 k en ev msg a rr z D Ren Ee Fr Above Out P Q B Flow),Mem;reflexivity.
Qed.
End Qbte.
Module Qbtf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbrr Q7H QPb QbtI Qas QZ Qhh QT QU Qgz Qem Qao QaG QQ Qac Qai Qjr Qgv QJ Qab QY QN QG Qf3 Qar QbtZ Qbg6 Qbta QbM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qbtc Qbte QbF2 Qc5 Qaa QbJ QdZ Qa3 Qm3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh9l input ctxt s0 k(s en fin:S)value ev rec m fp bank gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YH ev ->w2n rec+104<=w2n ev ->YZ en ->reached QG.entry_call start(Yh guestFn_start_child)en ->evaluate(Yh guestFn_start_child,en)=(Some(panSem.Return value),fin) ->Ya en(strlit "cm")m ->Ya en(strlit "kind")(n2w 1) ->YiW en YfT ->YF en ev ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) ->FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n rec ->Yl en m 40=panSem.Word gas ->Yl en m 48=panSem.Word bank -> (YiQ en m \/ (YgiK en m/\ exists lower,YB QG.entry_call start lower/\YA QG.entry_call start lower/\lower<=clock fin)) ->Yei s en ev rec ->YdK en ev ->spendable en ev+w2n gas+2<=spendable s ev ->Yms s fin ev rec.
Proof.
intros D start M Fr Gap Arena Reach Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank Mode Obs Len Credit.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D Reach ltac:(cbn;auto))as Empty.
destruct(Yh9g(Yh guestFn_start_child)en en fin ev rec m fp gas bank value(reached_root _ _)Me Arena Empty Ev Cur Cm Kind Keys Fp Sp Fits Below Gas Bank Child)as(head&last&out&c&r&LocalSite&Mh&Em&Act&R&Fc&Base&Sep&EndC&Link&Msg&Zero&G&Spill&High&Frame&Run&End).
pose proof(reached_trans _ _ _ _ _ _ Reach LocalSite)as Site.
assert(Room:w2n m+176<=dimword 64)by(pose proof(w2n_lt rec);lia).
assert(Result:YF last c/\FLOOKUP(globals last)(strlit "cur_cont")=Some(ValWord r) /\ spendable last c<=spendable head c/\ (forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c<=w2n a) ->Yg3r c a ->Ye9 c r a ->memory last a=memory head a)).
{ destruct Mode as[Quiet|(Rows&lower&U&P&Time)].
- assert(Q:YiQ head m)by(exact(YfXP en head m Room(eq_trans(proj2 Mh)(eq_sym(proj2 Me)))High Quiet)).
destruct(Yh9k input ctxt s0 k head last c r out m D M Site Em Act R Fc Sep Base Msg Q Room Run)as(Al&Cl&Paid&Protect).
refine(conj Al(conj Cl(conj Paid _)));intros a A _;apply Protect;lia.
- destruct Frame as((hp&Heap) &J&SO&Fresh).
assert(Q:YzG head c r m).
{ refine(conj _(conj SO Fresh));refine(Yh9c en head m hp Heap J _ _ Rows);unfold Yl;apply High;rewrite Yo by lia;lia. }
exact(Yh9a input ctxt s0 k lower head last c r out m D M Site Em Act R Fc Sep Base Msg Q U P(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ LocalSite Child Run))Run). }
destruct Result as(Al&Cl&Paid&Protect).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(Ext:forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c+280<=w2n a \/a=(c+n2w 32)%w) ->a<>(r+n2w 32)%w ->memory fin a=memory head a).
{ intros a A Place Apart;rewrite(f_equal fst End:memory fin=memory last).
apply Protect;[exact A| | |].
- destruct Place as[L|[H| ->]];[auto|right;lia|right;rewrite Yo by lia;lia].
- destruct Place as[L|[H|Eq]];[left;left;left;lia|left;left;auto|right;exists 32;auto].
- split;[|exact Apart].
intros i I Eq;assert(B:i<280/\i<>32)by(cbn in I;intuition lia).
destruct Place as[L|[H| ->]].
+rewrite Eq,Yo in L by lia;lia.
+rewrite Eq,Yo in H by lia;lia.
+apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
assert(Above:forall a,w2n m<=w2n a ->memory fin a=memory en a).
{ intros a B;rewrite Ext;[apply High;exact B|lia|right;left;lia|intros ->;rewrite Yo in B by lia;lia]. }
assert(Fields:forall i,i<280 ->Yl fin ev i=Yl en ev i).
{ intros i I;apply Above;rewrite Yo by lia;lia. }
split.
- intros a H;rewrite Above;[exact(Obs a H)|].
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Yo by lia;lia|lia].
- split;[apply(YsK en fin ev Len);exact(Fields 32 ltac:(lia))|].
right;exists c,r,(n2w 1),m.
unfold YF;rewrite(f_equal snd End:globals fin=globals last).
split;[exact Al|split;[exact Cl|split;[exact Fc|split;[exact Sep|split;[lia|split;[discriminate|]]]]]].
split.
+assert(K:forall i,i<104 ->i<>32 ->Yl fin r i=Yl head r i).
{ intros i I Ne;apply Ext;[rewrite Yo by lia;lia|left;rewrite Yo by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
unfold Yjk;rewrite !K by lia;rewrite Ext;[exact Link|lia|left;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia].
+split.
*apply YdGp;unfold Yl;rewrite Ext;[exact Zero|rewrite Yo by lia;lia|auto|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
*assert(Parent:spendable fin ev=spendable en ev)by(unfold spendable,Ybn;rewrite !Fields by lia;reflexivity).
assert(Same:spendable fin c=spendable last c)by(unfold spendable,Ybn,Yl;rewrite(f_equal fst End:memory fin=memory last);reflexivity).
assert(Total:spendable head c=w2n gas)by(unfold spendable,Ybn;rewrite G,Spill;change(w2n gas+0=w2n gas);lia).
lia.
Qed.
End Qbtf.
Module Qbtg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbrr QPc Q7H QPb QbtI QbtL QDp Qas QZ Qhh QT QU Qgz QbW Qan Qem Qao QaG Qfo QbE Qah QaE Qml QQ Qa9 Qac Qai Qjr Qgv QJ Qab QY QN QG Qf3 Qay Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yh9m input ctxt s0 k sys lower h op t ret ev rec kb:let f0:=Yax op in let body:=Yh f0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (op=244 \/op=250) ->Yj h=Yj s ->evaluate(body,h)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YdK s ev -> (forall en fin value m fp bank gas,reached main sys(Yh guestFn_start_child)en ->evaluate(Yh guestFn_start_child,en)=(Some(panSem.Return value),fin) ->Ya en(strlit "cm")m ->Ya en(strlit "kind")(n2w 1) ->YiW en YfT ->YF en ev ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) ->FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n rec ->Yl en m 40=panSem.Word gas ->Yl en m 48=panSem.Word bank ->YiQ en m ->Yei s en ev rec ->YdK en ev ->spendable en ev+w2n gas+2<=spendable s ev ->Yms s fin ev rec) ->Yms s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len Start.
refine(Yh90 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t ret ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Reach.
pose proof(Ywc input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(Yxf _ _ _ _ At)))as Ga.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yh96 s en mid ev rec gas(proj1(path_mapped _ _ _ _ M Reach))Fr Gap Ga Stack Obs Align Arg Credit Body)as(u&fin&value&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor&Fits&Below&Gas&Bank&Transfer&_&_&_&Seen&Al&Paid).
change(Yms s(Yj mid)ev rec);rewrite Same.
exact(Start u fin value m fp bank gas(reached_trans _ _ _ _ _ _ At Site)Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(Transfer Quiet)Seen Al Paid).
Qed.
End Loss.
End Qbtg.
Module Qbth.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbrr Q7H QPb QbtI QDp Qas QT Qgz QbW Qan Qem Qao Qfo QbE Qah QaE Qml QQ Qa9 Qai Qgv QJ Qab QY QN QG Qay Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QbtM Qbtf Qbtg.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem priced_return input ctxt s0 k sys lower h op t ret ev rec kb:let f0:=Yax op in let body:=Yh f0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (op=244 \/op=250) ->Yj h=Yj s ->evaluate(body,h)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YdK s ev ->Yms s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len.
refine(Yh9m s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t ret ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len _).
intros en fin value m fp bank gas Site.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Reach.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yh99 input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(Yxf _ _ _ _ Site)))as Ga.
intros Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank Quiet.
exact(Yh9l input ctxt s0 k s en fin value ev rec m fp bank gas D M Fr Gap Ga Reach Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(or_introl Quiet)).
Qed.
End Loss.
End Qbth.
Module Qbti.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbrr Q7H QPb Qbsk Qbt2 Qbsy QbdY Qbt8 QDp Qas QT Qgz QbW Qan Qem Qao Qfo QbE Qah QaE Qml QQ Qa9 Qai QJ Qab QY QN QG Qay Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QbtC Qbrs QPc Qgv QbtH Qbth.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yh9n input ctxt s0 k sys lower h op t ret ev rec kb:let f0:=Yax op in let body:=Yh f0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (op=244 \/op=250) ->Yj h=Yj s ->evaluate(body,h)=(ret,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YdK s ev ->match ret with|Some(panSem.Return _) =>Yms s t ev rec|Some(Exception tag _) =>tag=strlit "EvmErr" ->Yr0 s t ev rec|_=>True end.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len.
destruct ret as[[| | | |value|tag err|event]|];try exact Logic.I.
- exact(priced_return s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t value ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len).
- intros ->.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YPQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygc5 s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
assert(W:Yh8R s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec).
{ refine(Yh8S s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec Kind H Before After Arena Mx Fr Gap St Init Safe Pricing _).
intros site args y p ls rt v z.
exact(Yh7j input ctxt s0 k sys lower h f0 site args y p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Hit U P Time Sponge Order Gap). }
refine(Yh8q start s h t op ev rec err Op M(reached_trans _ _ _ _ _ _ Sys Hit)Fr Gap Run _ _ _).
2:{ intros en Site.
pose proof(reached_trans _ _ _ _ _ _ Hit Site)as R.
exact(Ywc input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys R) (N.le_trans _ _ _ Time(Yxf _ _ _ _ R))). }
{ intros x Path.
destruct(Yh8Y s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec x Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Path)as(_&Fee&View).
split;[exact(View Len)|lia]. }
exact(Yh8z s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec t err Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Len).
Qed.
End Loss.
End Qbti.
Module Qbtj.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import Qbc Qbsw QuQ QbeB QKN QbeA Qcx Q4l QyV QT Qao Qam QaG Qfo QaM QQ Qac Qaq QJ Qa5 QY QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Lemma Yh9o {F} target(o:state 64 F) (u next:state 64 F)q ev(rec:word 64):mapped next ->YH ev ->w2n rec+104<=w2n ev ->YF next ev ->YmP o ev rec next ->caller_path Yb5 target u(Dec(strlit "reservoir")One(Ybb(strlit "ev")72)(Seq Ygdg q))next ->exists x,reached(Dec(strlit "reservoir")One(Ybb(strlit "ev")72)(Seq Ygdg q))next q x/\ caller_path Yb5 target u q x/\YmP o ev rec x.
Proof.
intros Mnext Fr Gap Ev View Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(Ygdg,?st)=(None,?last) |- _=>exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];refine(Yh8N Ygdg st last o ev rec None _ _ Fr Gap View E Logic.I); [vm_compute;reflexivity|exact Mnext]end.
Qed.
Definition Yh9p {F} op(h o:state 64 F)ev rec:Prop:=forall site x args b ls rt val z,caller_path sender_site site x(YeI op)h ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->YmP o ev rec x ->YmP o ev rec z.
Lemma Yh9q {F} op(h next u o:state 64 F)ev(rec:word 64)target: (op=241 \/op=242) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Yh9p op h o ev rec ->reached(Yh(Yax op))h(Y7b op)next ->YmP o ev rec next ->caller_path Yb5 target u(Y7b op)next ->YmP o ev rec u.
Proof.
intros Op M Fr Gap Keep R View Path.
pose proof(proj1 M)as C.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as Ev.
pose proof(path_mapped _ _ _ _ M R)as Mnext.
destruct(Ygdh op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(Yh9o _ o _ _ _ _ _ Mnext Fr Gap Ev View Path)as(x&Site&Tail&Len).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(Ygdf _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(Ygdi _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run Len)as Same.
destruct(YfM _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(YlT _ _ _ _ At)C)).
pose proof(YdD _(Yb3 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
exact(YIY o z u ev rec(eq_trans(eq_sym Data)Back)Same).
Qed.
End Qbtj.
Module Qbtk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qbc Qlz QVy QCi Qbd1 QFG QbWk Q7H QbcB QPb Qbc3 QKN QSu QDp Qas QyV QT QU QkX Qe0 QbW Qan Qaa Qao QbFB Qbo QaG Qfo Qah QaE Qgo Qfs Qml Qyl QQ Qa9 QeY Qac Qai Qaq QJ QaV Qab Qaj QY QN QbH0 Qkl QG Qak Qar Qad QdA Qbfw Qbg8 QbcX QYK.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma Yh9r input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n rec+104<=w2n ev ->YaB x ev rec ->YeZ x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb5(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGb bs tx(set_locals ls(dec_clock x)) ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS x ev rec St)as Low.
intros a Bound.
exact(Yfd0 input ctxt s0 k sys sys en z target v a top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
Theorem Yh9s input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->Yem en bs tx target ->C en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(Yfq en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Ygr en bs tx target Read Mode)as(Kp&Kb).
destruct(Y9r input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R&High).
intros q Hq;apply High;lia.
Qed.
Theorem Yh9t input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->Yem en bs tx target ->C en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(Yfq en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Ygr en bs tx target Read Mode)as(Kp&Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YfYM input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
intros q Hq;apply High;lia.
Qed.
Theorem Yh9u input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YlF o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Yh9t input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
intros q Hq;transitivity(memory y q);[exact(f_equal(fun m=>m q)(f_equal fst Data))|exact(Mid q Hq)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yh9v input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YF h ev ->Yj h=Yj s ->YZ s ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->YkN bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb5(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z/\(forall q,w2n rec<=w2n q ->memory z q=memory x q).
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- destruct(YgiR bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(Y1V s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al&_&owns&R&Own)].
2:{ destruct(YgZM input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(YhO x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_&New&High).
exact(conj New High). }
assert(KeyArg:Yem en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgRx input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Yh9s input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YYl op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+exact(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Yh9u input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qbtk.
Module Qbtl.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbsx QbJU QaM QaB QJ Qab QN.
Open Scope N_scope.
Fixpoint value_straight(allow:mlstring->bool) (p:prog 64):bool:=match p with|panLang.Skip|Assign Local _ _=>true|DecCall _ _ f _ q=>allow f&&value_straight allow q|Seq a b|If _ a b=>value_straight allow a&&value_straight allow b|Call(Some(None,None))f _=>allow f|_=>false end.
Fixpoint value_prefix(mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>value_prefix mark allow q|Seq a b=>value_straight allow a&&value_prefix mark allow b|DecCall _ _ f _ q=>allow f&&value_prefix mark allow q|_=>false end.
Section PricePath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yj y=Yj x ->P x ->P y.
Local Opaque evaluate Yi.
Lemma Yh9w root(start:state 64 F)allow(env:forall f,allow f=true ->Yh8P P root start f)p:value_straight allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;cbn[value_straight];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as<-;trivial.
- destruct v;try discriminate.
intros _ s t R E Ps;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
injection E as<-;eapply(Data s);[reflexivity|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run;[discriminate|].
intro Ps;eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E|].
eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0)eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(negb _)eqn:Shape;[discriminate|];injection E as<-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
intro Ps;refine(Data u(set_locals(locals s)u)eq_refl(env m H _ s l body ls rt u _ _ R Ps Enter Run));split;reflexivity.
- intros H initial t R E Ps;apply Bool.andb_true_iff in H as[A B].
destruct(Yfjo _ _ _ _ _ _ _ E)as(body&ls&rt&val&z&last&Enter&Run&Child&Tail& ->).
refine(Data last(QaB.YcU initial last m)eq_refl(IHp B _ _(reached_child _ _ _ _ _ _ R Child)Tail _)).
refine(Data z(set_var m val(set_locals(locals initial)z))eq_refl(env _ A _ initial _ body ls rt z val _ R Ps Enter Run));split;reflexivity.
Qed.
Lemma value_prefix_sound root(start:state 64 F)allow(env:forall f,allow f=true ->Yh8P P root start f)mark target u p s:caller_path mark target u p s ->value_prefix mark allow p=true ->reached root start p s ->P s ->P u.
Proof.
induction 1;intros Checked R Ps;[exact Ps| | |].
- cbn[value_prefix]in Checked;rewrite H in Checked;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]|eapply(Data s);[reflexivity|exact Ps]].
- cbn[value_prefix]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]|].
eapply Yh9w;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0|exact Ps].
- cbn[value_prefix]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]|].
eapply(Data mid);[reflexivity|];refine((env _ A _ _ _ _ _ _ _ _ _ R Ps H0 H1));split;reflexivity.
Qed.
End PricePath.
End Qbtl.
Module Qbtm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsw QCi QbYZ Qbbr QzC QbWk Q7H QbcB QPb QI2 Qbst QbYd QSu QN5 QbYY Qbs5 Qbtl Qxd Qas QyV QNz QZ QT QbW Qem Qaa Qao Qbo QaE QaU QVd QbO1 QdH QaM QAe QQ Qac Q3F Qaq QJ Qab Qaj QN Qa3 Qf3 QHV Qak Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yh9x(h:S)f0 ev rec:=forall site f args x p ls rt val z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb5(Yh f0))h site x ->Live ev rec(ev+n2w 112)%w x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec(ev+n2w 112)%w z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Definition Yh9y(f:mlstring):bool:=existsb(fun x=>bool_decide(x=f)) (List.map strlit["warm_address";"calculate_delegation_cost";"charge_gas";"ext_code_of";"charge_state_gas";"is_account_alive"]).
Lemma Yh9z h f0 ev rec target x u p:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yh9x h f0 ev rec ->reached(before_mark Yb5(Yh f0))h p x ->caller_path Yun target u p x ->value_prefix Yun Yh9y p=true ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w u/\spendable u ev<=spendable x ev/\ (forall o,YmP o ev rec x ->YmP o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R&C);split.
- intros L Input;exact(YIa x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypj x0 z ev ->(Links ev x0/\Tables x0/\Ymq s x0 ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x0 z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x0 z ev msg Saved(YSg x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yys _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzU x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(I:=fun y=>Live ev rec a y/\spendable y ev<=spendable x ev/\ (forall o,YmP o ev rec x ->YmP o ev rec y)).
refine(value_prefix_sound I _ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E(Ly&Y&V);split.
+exact(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Ly).
+split;[|intros o View;exact(YIY o y z ev rec(f_equal(@Yx _)E)(V o View))].
change(spendable(Yj z)ev<=spendable x ev);rewrite E;exact Y.
- intros f Name site y args b ls rt z val Here At(Iy&Y&V)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+pose proof Iy as(((_&Sx&_) &Px) &Bf&Ga).
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
split.
*split.
-- exact(YgQl s bs tx msg fence first ev rec a Fr Gap Cls(fun w=>Links ev w/\Tables w/\Ymq s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(Ywr _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*split.
2:{ intros o View;destruct(V o View)as((Bank&_) &Len).
split.
- split;[exact(YkT _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(Ywr _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(Yff6 _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(Yh8G ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdIZ _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
2:{ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz&Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yo;[lia|].
destruct Fr as(_&Room&_);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybn,Yl;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_&Obs) &_) &Len).
split;[|exact(YsK y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Iy))))))as Ev.
split.
*exact(setup_state_charge s bs tx msg fence first ev rec a Fr Gap Hand(fun w=>Links ev w/\Tables w/\Ymq s w ev msg)Move _ h site args M Here y b ls rt _ z At Iy Enter Body Good).
*split.
-- exact(N.le_trans _ _ _(Yh6S y z ev _ args b ls rt _ My Fr Ev(or_intror eq_refl)Enter Body Good)Y).
-- intros o View;destruct(V o View)as(Rj&Len);split.
++exact(YfxT _ h o ev rec site args M Fr Gap Here y b ls rt _ z At Rj Enter Body Good).
++refine(YsK y z ev Len _).
destruct Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 My)QVd.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K' &Fw).
unfold Yl;apply(YHG(set_locals ls(dec_clock y))z ev _ _ _(proj1 My)Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
Qed.
End Loss.
End Qbtm.
Module Qbtn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlk QfI Qbf3 Qbsp Qbsq Qa52 QyV QXE Qa54 QZ QT QU QfD Qao QaN QaI Qam QaG Qfo Q2a QaM QQ QEe QkN Qdc Qaz QJ Qaj Qa55 QN Qap Qa3 Qf3 QHV Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YhA0(value:v 64):N:=if bool_decide(value=YKy)then 0 else 2300.
Definition value_args:list(exp 64):=[loc "value";loc "gw";Ybb(strlit "ev")64;Const(n2w 0);Const(n2w 0)].
Definition YhA1 tail:=DecCall(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")value_args(Seq Yaok tail).
Definition YaFU(value:v 64)request left:=FEMPTY|++List.combine(map strlit["value";"gas";"gas_left";"memory_cost";"extra_gas"]) [value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)].
Lemma YhA2 value request left pc ls rt:lookup_code Yi(strlit "calculate_message_call_gas") [value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)] =Some(pc,(ls,rt)) -> (pc,ls,rt)=(Yh guestFn_calculate_message_call_gas,YaFU value request left,Comb[One;One]).
Proof.
unfold lookup_code;assert(D:FLOOKUP Yi(strlit "calculate_message_call_gas")=Some([(strlit "value",Comb[One;One;One;One]);(strlit "gas",One);(strlit "gas_left",One);(strlit "memory_cost",One);(strlit "extra_gas",One)], (Yh guestFn_calculate_message_call_gas,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D;match goal with|- context[bool_decide ?P]=>destruct(bool_decide P)end;intro E;[injection E as<- <- <-;reflexivity|discriminate E].
Qed.
Lemma YhA3 {F} (s t:state 64 F)value request left out:code s=Yi ->evaluate(Yh guestFn_calculate_message_call_gas,set_locals(YaFU value request left)s)=(Some(panSem.Return out),t) ->exists debit child,out=panSem.RStruct[ValWord debit;ValWord child] /\ w2n child<=w2n debit+YhA0 value/\ Yx t=Yx s.
Proof.
intros C E;set(st:=set_locals(YaFU value request left)s)in*.
destruct(YaSf st t left request out C eq_refl eq_refl eq_refl eq_refl E)as(stipend&Cases&Zero&debit& -> &Clamp).
exists debit,(debit+stipend)%w;split;[reflexivity|split].
- unfold word_add;rewrite w2n_n2w.
eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.add_le_mono_l;unfold YhA0;destruct(bool_decide(value=YKy))eqn:Z.
+apply bool_decide_spec in Z;subst value;rewrite(Zero eq_refl);reflexivity.
+destruct Cases as[->| ->];[apply N.le_0_l|reflexivity].
- exact(YTH _(@YtZ F 2)_ reserve_pure st t _ C E).
Qed.
Theorem YhA4 {F}(s site:state 64 F)mark target tail ev request value:mark(Seq Yaok tail)=false ->mark(YhA1 tail)=false ->FLOOKUP(locals s)(strlit "value")=Some value ->mapped s ->YH ev ->YF s ev ->Ya s(strlit "gw")request ->caller_path mark target site(YhA1 tail)s ->exists next debit child,caller_path mark target site tail next/\ FLOOKUP(locals next)(strlit "mcg")=Some(panSem.RStruct[ValWord debit;ValWord child]) /\ reached(YhA1 tail)s tail next/\YF next ev/\spendable next ev+w2n child<=spendable s ev+YhA0 value.
Proof.
intros SeqOff Off Value M Fr Act Gw Path.
pose proof(proj1 M)as C.
unfold YhA1 in Path.
destruct(Yh89 mark target site s(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")value_args(Seq Yaok tail)Off Path)as(pc&ls&rt&v&mid& (vs&A&L&_) &Calc&More&Visit).
cbn[value_args OPT_MMAP]in A;change(eval s(loc "value"))with(FLOOKUP(locals s)(strlit "value"))in A;rewrite Value in A;change(eval s(loc "gw"))with(FLOOKUP(locals s)(strlit "gw"))in A;rewrite Gw in A.
destruct(eval s(Ybb(strlit "ev")64))as[val|]eqn:G;[|discriminate A].
destruct(YTj _ _ _ G)as([left] & ->);injection A as<-.
fold(ValWord left)in L;rewrite C in L;apply YhA2 in L;injection L as -> -> ->.
destruct(YhA3(dec_clock s)mid value request left v C Calc)as(debit&child& -> &Clamp&Frame).
unfold Yx in Frame;injection Frame as Mem Gl.
pose proof(evaluate_code_invariant _ _ _ _ Calc)as Cm;change(code mid=code s)in Cm.
set(cont:=set_var(strlit "mcg") (panSem.RStruct[ValWord debit;ValWord child]) (set_locals(locals s)mid))in*.
destruct(Y3f _ _ _ _ _ _ More SeqOff)as(next&Charge&Rest).
destruct(YaC YE Yaok cont)as(j&W).
destruct(YBE cont next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&Args&Look&Pay&_& -> &_).
assert(Mcg:FLOOKUP(locals cont)(strlit "mcg")=Some(panSem.RStruct[ValWord debit;ValWord child]))by(unfold cont;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval loc]in Args;rewrite Mcg in Args;injection Args as<-.
change(code cont)with(code mid)in Look;rewrite Cm,C,YaTE in Look;injection Look as<- <- <-.
exists(set_locals(locals cont)paid),debit,child;split;[exact Rest|split;[exact Mcg|]].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YI _ _ _ _ Calc M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in*end.
split.
- destruct(Yaob _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(Yaoq entry paid ev before debit rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+w2n child<=spendable s ev+YhA0 value).
pose proof(YfJs entry paid ev debit rv Mid Fr E eq_refl Pay)as Spend;change(spendable paid ev+w2n debit=spendable mid ev)in Spend.
assert(Same:spendable mid ev=spendable s ev)by(unfold spendable,Qa3.Ybn,Yl;change(memory mid=memory s)in Mem;now rewrite Mem);lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhA5(s site:S)op ev request value target:let body:=Yh(Yax op)in(op=241 \/op=242) ->FLOOKUP(locals s)(strlit "value")=Some value ->mapped s ->YH ev ->YF s ev ->Ya s(strlit "gw")request ->caller_path Yb5 target site(YhA1(YPY body))s ->exists gas rest,eval site YIw=Some(ValWord gas) /\ caller_path Yb5 target site(YOb body)rest/\ reached(YhA1(YPY body))s(YOb body)rest/\ YF rest ev/\spendable rest ev+w2n gas<=spendable s ev+YhA0 value.
Proof.
intros body Kind V0 M Fr Act Req Path.
destruct(YhA4 _ _ _ _ _ _ _ _ eq_refl eq_refl V0 M Fr Act Req Path)as(paid&debit&child&Walk&Mcg&Visit&E&Debit).
assert(Stable:preserves_to Yb5(strlit "mcg")(YPY body)=true).
{ unfold body;destruct Kind as[->| ->];vm_compute;reflexivity. }
pose proof(path_local _ _ _ _ _ _ Walk Stable)as Seen.
rewrite Mcg in Seen.
assert(Shape:YPY body=Seq Yaor(YOb body))by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite Shape in Walk,Visit.
destruct(Y3f _ _ _ _ _ _ Walk ltac:(unfold body;destruct Kind as[->| ->];reflexivity))as(rest&Store&Exit).
exists child,rest;split;[unfold YIw;cbn[eval];rewrite Seen;reflexivity|];split;[exact Exit|split].
{ rewrite Shape;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Store)). }
split.
- unfold YF;rewrite(proj2(Ybm _ _ _ _ Store));exact E.
- destruct(Yuq _ _ _ _ Store)as(v&V).
destruct(Yaos _ _ _ _ V)as(a&b&_&_& ->).
destruct(YbQ _ _ _ _ _ _(YdJ paid _ ev 184 E)V Store)as(_&_&Keep).
unfold spendable,Ybn,Yl in Debit|-*.
rewrite !Keep by(intro H;apply YdC in H;change(dimword 64)with 18446744073709551616 in*;lia);exact Debit.
Qed.
End Qbtn.
Module Qbto.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import Qlk QfI Qbe8 Qbsq Qbtn Qa52 Qa2S Qq6 QXE Qa54 QZ Q6Y QT QU QfD Qao Qa51 QaG Qet Q2a QaM QQ QEe Qac Qaz QJ Qaj QY QN Qap Qa3 Qf3 QHV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YhA6 {F} target(s site:state 64 F)ev access transfer tail:mapped s ->YH ev ->YF s ev ->Ya s(strlit "access_cost")access ->Ya s(strlit "transfer_cost")transfer ->w2n access+w2n transfer<dimword 64 ->caller_path Yun target site(YaTF tail)s ->exists next,caller_path Yun target site tail next/\ reached(YaTF tail)s tail next/\YF next ev/\spendable next ev+(w2n access+w2n transfer)<=spendable s ev.
Proof.
intros M Fr Act A T Fit Path.
pose proof(proj1 M)as C.
unfold YaTF in Path.
destruct(Yh89 Yun target site s(strlit "need")One(strlit "add_sat") [Op Add[YJc "access_cost";YJc "transfer_cost"];RField 0(YJc "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YJc "need"])tail)eq_refl Path)as(pc&ls&rt&val&mid& (vs&Args&D&_) &Call&More&Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(YtZ 1 _ Check _ _ _ _ D(set_locals ls(dec_clock s))_ _ C Call)as Frame.
unfold Yx in Frame;injection Frame as Mem Gl.
cbn[OPT_MMAP]in Args.
destruct(eval s(RField 0(YJc "x")))as[memory_cost|]eqn:Cost.
2:{ destruct(eval s(Op Add[YJc "access_cost";YJc "transfer_cost"]));discriminate Args. }
cbn[YJc eval extra.OPT_MMAP]in Args;rewrite A,T in Args.
change(Some[ValWord(access+(transfer+n2w 0))%w;memory_cost]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(Found:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct(_&&_)%bool;[injection D as<- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct(YaL1 entry mid(access+transfer)%w val ltac:(unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "a",ValWord(access+transfer)%w)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord(access+transfer)%w));rewrite !FLOOKUP_UPDATE;reflexivity)Call)as(fee& -> &Bound)end.
unfold word_add in Bound;rewrite w2n_n2w,N.mod_small in Bound by exact Fit.
set(entry:=set_var(strlit "need") (ValWord fee) (set_locals(locals s)mid))in*.
destruct(Y3f _ _ _ _ _ _ More eq_refl)as(next&Charge&Rest).
destruct(YaC YE(panLang.Call(Some(None,None))(strlit "charge_gas")[YJc "need"])entry)as(j&W).
destruct(YBE entry next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&V&Look&Pay&_& -> &_).
assert(Need:Ya entry(strlit "need")fee)by(unfold Ya,entry;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[YJc eval extra.OPT_MMAP]in V;rewrite Need in V;injection V as<-.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
change(code entry)with(code mid)in Look;rewrite Cm,C,YaTE in Look;injection Look as<- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in*end.
split.
- destruct(Yaob _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(Yaoq debit paid ev before fee rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+(w2n access+w2n transfer)<=spendable s ev).
apply N.le_trans with(spendable paid ev+w2n fee);[lia|].
rewrite(YfJs debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qa3.Ybn,Yl.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.
Lemma YhA7 {F} target(s site:state 64 F)ev access vz tail:mapped s ->YH ev ->YF s ev ->Ya s(strlit "access_cost")access ->Ya s(strlit "vz")vz ->w2n access<=3000 ->caller_path Yun target site(YaTG tail)s ->exists next,caller_path Yun target site tail next/\ reached(YaTG tail)s tail next/\YF next ev/\ spendable next ev+(w2n access+YaTH vz)<=spendable s ev.
Proof.
intros M Fr Act A V Small Path.
unfold YaTG in Path.
destruct(YWJ _ _ _ _ _ _ _ _ Path eq_refl)as(init& [= <-] &SeqPath).
set(first:=set_var(strlit "transfer_cost")(ValWord(n2w 0))s)in*.
assert(First:reached(YaTG tail)s(Seq YgdT(YaTF tail))first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(Y3f _ _ _ _ _ _ SeqPath eq_refl)as(after&Step&Next).
pose proof(reached_child _ _ _ _ _ _ First(seq_right_run _ _ _ _ Step))as Rafter.
assert(Vz:Ya first(strlit "vz")vz)by(unfold Ya,first;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
rewrite(evaluate_eqn(If _ _ _))in Step;cbn[evaluate_body YJc eval]in Step;rewrite Vz in Step;cbn[ValWord word_cmp]in Step.
unfold YaTH;destruct(bool_decide(vz=n2w 0)).
+change(bool_decide(n2w 1=n2w 0:>word 64))with false in Step.
rewrite(evaluate_eqn(Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[|discriminate Step].
injection Step as<-.
destruct(YhA6 _ _ _ _ access(n2w 11300)_(path_mapped _ _ _ _ M Rafter)Fr Act ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;exact A)ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(change(w2n access+11300<18446744073709551616);lia)Next)as(u&Walk&R&Eu&Paid).
exists u;exact(conj Walk(conj(reached_trans _ _ _ _ _ _ Rafter R)(conj Eu Paid))).
+change(bool_decide(n2w 0=n2w 0:>word 64))with true in Step.
rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-.
destruct(YhA6 _ _ _ _ access(n2w 0)_(path_mapped _ _ _ _ M Rafter)Fr Act ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;exact A)ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(change(w2n access+0<18446744073709551616);lia)Next)as(u&Walk&R&Eu&Paid).
exists u;exact(conj Walk(conj(reached_trans _ _ _ _ _ _ Rafter R)(conj Eu Paid))).
Qed.
  Lemma YhA8 {F} target(s site test tested:state 64 F)ev access vz a b c d tail:mapped s ->YH ev ->YF s ev ->Ya s(strlit "access_cost")access ->Ya s(strlit "vz")vz ->100<=w2n access<=3000 ->FLOOKUP(locals test)(strlit "a")=Some(Yjv a b c d) ->evaluate(Yh guestFn_u256_is_zero,test)=(Some(panSem.Return(ValWord vz)),tested) ->caller_path Yun target site(YaTG tail)s ->exists next,caller_path Yun target site tail next/\ reached(YaTG tail)s tail next/\YF next ev/\ spendable next ev+100+YhA0(Yjv a b c d)+Yaoa(Yjv a b c d)<=spendable s ev.
Proof.
intros M Fr Act A V(Low&High)Value Test Path.
destruct(YhA7 _ _ _ _ _ _ _ M Fr Act A V High Path)as(u&More&R&E&Debit).
exists u;split;[exact More|split;[exact R|split;[exact E|]]].
unfold YhA0,Yaoa.
destruct(bool_decide(Yjv a b c d=YKy))eqn:Z;[lia|].
assert(NZ:Yjv a b c d<>YKy)by(intro H;apply(proj2(bool_decide_spec _))in H;congruence).
pose proof(YaSh _ _ _ _ _ _ _ Value NZ Test)as Flag;injection Flag as ->.
change(spendable u ev+(w2n access+11300)<=spendable s ev)in Debit;lia.
Qed.
End Qbto.
Module Qbtp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe8 Qbsq Qbto Qbtn Qa2S Qq6 QZ Q6Y QT QU Qao Qa51 QaG Q2a QaM QQ QEe Qac QJ Qaj QY QN Qa3 Qf3 Qa53 QHV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YhA9 {F}(s:state 64 F)a b c d:=exists test tested vz,Ya s(strlit "vz")vz/\ FLOOKUP(locals test)(strlit "a")=Some(Yjv a b c d) /\ evaluate(Yh guestFn_u256_is_zero,test)=(Some(panSem.Return(ValWord vz)),(tested:state 64 F)).
Definition YhAA tail:=DecCall(strlit "vz")One(strlit "u256_is_zero")[YJc "value"]tail.
Lemma YhAB {F} mark target(s site:state 64 F)a b c d tail:mark(YhAA tail)=false ->code s=Yi ->FLOOKUP(locals s)(strlit "value")=Some(Yjv a b c d) ->caller_path mark target site(YhAA tail)s ->exists next,caller_path mark target site tail next/\ reached(YhAA tail)s tail next/\Yx next=Yx s/\ (forall k,k<>strlit "vz" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\ YhA9 next a b c d.
Proof.
intros Off C V Path.
destruct(Yh89 mark target site s(strlit "vz")One(strlit "u256_is_zero") [YJc "value"]tail Off Path)as(pc&ls&rt&val&mid& (vs&Args&L&_) &Body&More&Visit).
cbn[extra.OPT_MMAP eval YJc]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(test:=st)in*end.
pose proof(@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_u256_is_zero)eq_refl test mid _ C Body)as D.
assert(A:FLOOKUP(locals test)(strlit "a")=Some(Yjv a b c d))by reflexivity.
assert(W:exists vz,val=ValWord vz).
{ destruct(bool_decide(Yjv a b c d=YKy))eqn:Z.
- apply bool_decide_spec in Z;rewrite Z in A;exists(n2w 1);exact(YaSd _ _ _ A Body).
- exists(n2w 0);refine(YaSh _ _ _ _ _ _ _ A _ Body).
intro H;apply(proj2(bool_decide_spec _))in H;congruence. }
destruct W as(vz& ->).
eexists;refine(conj More(conj Visit(conj D(conj _ _)))).
- intros k Diff;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence.
- exists test,mid,vz;exact(conj eq_refl(conj A Body)).
Qed.
Lemma YhAC {F} target(s site:state 64 F)ev cc a b c d tail:mapped s ->YH ev ->YF s ev ->FLOOKUP(locals s)(strlit "value")=Some(Yjv a b c d) -> (cc=false ->YhA9 s a b c d) ->caller_path Yun target site(Y2c cc tail)s ->exists next,caller_path Yun target site tail next/\ reached(Y2c cc tail)s tail next/\YF next ev/\spendable next ev+100+YhA0(Yjv a b c d)+Yaoa(Yjv a b c d)<=spendable s ev.
Proof.
intros M Fr Act Value Prior Path.
unfold Y2c in Path.
destruct(YWJ _ _ _ _ _ _ _ _ Path eq_refl)as(init& [= <-] &SeqPath).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
assert(First:reached(Y2c cc tail)s(Seq Yaof(if cc then YhAA(YaTG tail)else YaTG tail))first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(Y3f _ _ _ _ _ _ SeqPath eq_refl)as(after&Step&Next).
pose proof(reached_child _ _ _ _ _ _ First(seq_right_run _ _ _ _ Step))as Rafter.
assert(A:Yx after=Yx s/\(forall k,k<>strlit "access_cost" ->FLOOKUP(locals after)k=FLOOKUP(locals s)k) /\exists fee,Ya after(strlit "access_cost")fee/\100<=w2n fee<=3000).
{
rewrite(evaluate_eqn Yaof)in Step;unfold Yaof at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]|vs|nm vs]|];try discriminate Step.
destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[|discriminate Step].
injection Step as<-.
split;[reflexivity|split].
{ intros k Diff;unfold first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists(n2w 3000);split;[|split;vm_compute;discriminate||reflexivity].
unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-.
split;[reflexivity|split].
{ intros k Diff;unfold first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists(n2w 100);split;[|split;vm_compute;discriminate||reflexivity].
unfold Ya,first;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
}
destruct A as(Same&Keep&fee&Bind&Bounds).
assert(Ready:exists z,caller_path Yun target site(YaTG tail)z/\ reached(Y2c cc tail)s(YaTG tail)z/\Yx z=Yx s/\ Ya z(strlit "access_cost")fee/\YhA9 z a b c d).
{ destruct cc.
- assert(Va:FLOOKUP(locals after)(strlit "value")=Some(Yjv a b c d))by(rewrite Keep by discriminate;exact Value).
destruct(YhAB Yun _ _ _ _ _ _ _ _ eq_refl(proj1(path_mapped _ _ _ _ M Rafter))Va Next)as(z&N&R&D&K&T).
exists z;refine(conj N(conj(reached_trans _ _ _ _ _ _ Rafter R)(conj(eq_trans D Same)(conj _ T)))).
unfold Ya;rewrite K by discriminate;exact Bind.
- exists after;refine(conj Next(conj Rafter(conj Same(conj Bind _)))).
destruct(Prior eq_refl)as(test&tested&vz&Z&T).
exists test,tested,vz;split;[unfold Ya;rewrite Keep by discriminate;exact Z|exact T]. }
destruct Ready as(z&Walk&Rz&D&A&test&tested&vz&V&Val&Test).
assert(E:YF z ev)by(unfold YF;rewrite(f_equal snd D:globals z=globals s);exact Act).
destruct(YhA8 _ _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Rz)Fr E A V Bounds Val Test Walk)as(u&End&R&Eu&Paid).
exists u;split;[exact End|split;[exact(reached_trans _ _ _ _ _ _ Rz R)|split;[exact Eu|]]].
unfold spendable,Qa3.Ybn,Yl in Paid|-*;rewrite(f_equal fst D:memory z=memory s)in Paid;exact Paid.
Qed.
End Qbtp.
Module Qbtq.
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
Import QfI Qbf3 Qbtn QyV QT QU Qao QaM Qbd QbL QJ Qaj QN Qa3.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YhAD tail:=DecCall(strlit "gw")One(strlit "sat_word")[Var Local(strlit "gasv")](YhA1 tail).
Lemma YhAE {F} target(site s:state 64 F)tail:code s=Yi ->caller_path Yb5 target site(YhAD tail)s ->exists x request,caller_path Yb5 target site(YhA1 tail)x/\ reached(YhAD tail)s(YhA1 tail)x/\ Ya x(strlit "gw")request/\FLOOKUP(locals x)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\Yx x=Yx s.
Proof.
intros C Path.
unfold YhAD in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(YfD _ Sv)as(request& ->).
pose proof Enter as(vs&Args&Look&Tick);rewrite C in Look.
assert(Check:arithmetic_function 1(strlit "sat_word")=true)by(vm_compute;reflexivity).
pose proof(YtZ 1 _ Check _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Call)as Same.
eexists;exists request;split;[exact P|split].
- eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
- split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[reflexivity|exact Same]].
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qbtq.
Module Qbtr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsv Qbe8 Qbss Qbf3 Q7H QPb Qbsp QbYd QSu Qbtq Qbtl Qbtm Qbtn Qbtp Qas QyV Qa2S Qq6 QZ QT QbW Qao Qa51 Qbo QaG Qfo QaE QaM QQ Qac QJ Qa55 QY QN Qa3 Qf3 Qa53 QHV QR3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YhAF {F} target(x:state 64 F)body h:caller_path Yun target x body h ->prefix_target(fun p=>Yb5 p||Yun p) []body=Some target ->Yb5 target=false ->caller_path Yun(before_mark Yb5 target)x(before_mark Yb5 body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target Yb5 Yun orb]in Test.
cbn[before_mark Yb5];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb5(Seq a b))eqn:C;[injection Test as<-;congruence|].
destruct(_&&_)%bool in Test;[|discriminate].
eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb5(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Lemma YhAG {F} (s w:state 64 F)cc ev a b c d tail:mapped s ->YH ev ->YF s ev ->FLOOKUP(locals s)(strlit "value")=Some(Yjv a b c d) -> (cc=false ->YhA9 s a b c d) ->Y6n tail=true ->caller_path Y6n tail w(Y2c cc tail)s ->spendable w ev+100+YhA0(Yjv a b c d)+Yaoa(Yjv a b c d)<=spendable s ev.
Proof.
intros M Fr Act Val Prior Hit Path.
assert(P:caller_path Yun(request_site Skip)w(Y2c cc(request_site Skip))s).
{ unfold Y2c,YaTG,YaTF in*.
inversion Path;subst;[discriminate|].
eapply after_dec;[reflexivity|eassumption|eassumption|].
destruct cc;cbn beta iota in*.
all:match goal with H:caller_path _ _ _(Seq _ _)_|- _=>inversion H;subst end;[discriminate|eapply after_seq;[reflexivity|eassumption|]].
1:match goal with H:caller_path _ _ _(DecCall _ _ _ _ _)_|- _=>inversion H;subst end;[discriminate|eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|]].
all:match goal with H:caller_path _ _ _(Dec _ _ _ _)_|- _=>inversion H;subst end;[discriminate|eapply after_dec;[reflexivity|eassumption|eassumption|]].
all:match goal with H:caller_path _ _ _(Seq _ _)_|- _=>inversion H;subst end;[discriminate|eapply after_seq;[reflexivity|eassumption|]].
all:match goal with H:caller_path _ _ _(DecCall _ _ _ _ _)_|- _=>inversion H;subst end;[discriminate|eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|]].
all:match goal with H:caller_path _ _ _(Seq(Call _ _ _)_)_|- _=>inversion H;subst end.
all:try solve[destruct tail;first[discriminate Hit|discriminate]].
all:eapply after_seq;[reflexivity|eassumption|].
all:match goal with H:caller_path _ ?t _ ?t _|- _=>inversion H;subst;try congruence end.
all:apply at_mark;reflexivity.
}
destruct(YhAC _ _ _ _ _ _ _ _ _ _ M Fr Act Val Prior P)as(u&Q&_&_&Paid).
inversion Q;subst;try discriminate;exact Paid.
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhAH(entry site h:S)op ev rec a b c d target:let body:=Yh(Yax op)in let region:=Y2c(op=?242) (after_access body)in(op=241 \/op=242) ->mapped entry ->YH ev ->YF entry ev ->FLOOKUP(locals entry)(strlit "value")=Some(Yjv a b c d) -> ((op=?242)=false ->YhA9 entry a b c d) ->caller_path Yb5 target site region entry ->mapped h ->w2n rec+104<=w2n ev ->YaB s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yh9x s bs pl rows n bo arr tx log buf address msg fence first lo h(Yax op)ev rec ->let pre:=before_mark Yb5 body in reached pre h(Y2c(op=?242) (after_access pre))entry -> (forall v,caller_path Y6n(after_access pre)v(Y2c(op=?242)(after_access pre))entry ->Live ev rec(ev+n2w 112)%w v) ->exists gas rest,eval site YIw=Some(ValWord gas) /\ caller_path Yb5 target site(YOb body)rest/\ reached region entry(YOb body)rest/\YF rest ev/\ spendable rest ev+w2n gas+100+Yaoa(Yjv a b c d)<=spendable entry ev.
Proof.
intros body region Kind M Fr Act Val Prior Path Mh Gap Stack Before AfterLog Writers pre At Init.
assert(Cut:prefix_target(fun p=>Yb5 p||Yun p) []region=Some(YhAD(YPY body)))by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ Path Cut eq_refl)as(x&Early&After).
pose proof(YhAF _ _ _ _ Early Cut eq_refl)as P.
assert(Form:before_mark Yb5 region=Y2c(op=?242)(after_access pre))by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in P.
assert(B:prefix_target(fun p=>Yun p||Y6n p) [] (Y2c(op=?242)(after_access pre))=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Yun(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Hit:Y6n(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ P B Off)as(v&R&Middle).
pose proof(YhAG _ _ _ _ _ _ _ _ _ M Fr Act Val Prior Hit R)as Fee.
assert(Check:value_prefix Yun Yh9y(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(Yh9z s bs pl rows n bo arr tx log buf address msg fence first lo h(Yax op)ev rec _ v x _ Mh Fr Gap Stack Before AfterLog Writers(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ R))Middle Check(Init v R))as(L&Less&_).
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 L))))))as Ex.
assert(Stable:preserves_to Yun(strlit "value")region=true)by(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity).
pose proof(path_local _ _ _ _ _ _ Early Stable)as Value.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YhAE _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Keep&Same).
rewrite Value,Val in Keep.
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd Same:globals u=globals x);exact Ex).
destruct(YhA5 u site op ev request _ target Kind Keep(path_mapped _ _ _ _ Mx Step)Fr Eu Req Walk)as(gas&rest&Field&More&Rr&Er&Debit).
exists gas,rest;refine(conj Field(conj More(conj(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Step Rr))(conj Er _)))).
assert(Eq:spendable u ev=spendable x ev)by(unfold spendable,Qa3.Ybn,Yl;rewrite(f_equal fst Same:memory u=memory x);reflexivity).
lia.
Qed.
End Loss.
End Qbtr.
Module Qbts.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QnC Qbc QgS Qbsv Q71 Qbe8 QCi Qbbr QNq QbWk Q7H QbcB QPb Qbt0 Qbsp QI2 QbYd QSu QN5 QbYY QDp Qbtm Qbtr Qbtp Qas QyV Qq6 QBj QZ QT QqB QdZ QbW Qcl Qaa Qao Qb9 Qa51 Qbo QaG Qfo QbE QaE Qfs QsY Qqh QdH Qml QaM QAe QQ Qjy QfO Qff Qac QJ Qab Qaj Qbu QlW Qa55 QN Qf3 Qa53 Qak QR3 Qar Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition YhAI f0:=before_mark Y6n(before_mark Yb5(Yh f0)).
Lemma YhAJ f0: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->Yjp(fun _=>false)(effect_function Yh8K 5)(YhAI f0)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypj x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Lemma YhAK(e y:state 64 F)f0: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->Live e ->evaluate(YhAI f0,e)=(None,y) ->Live y.
Proof.
intros Kind M Ie Run.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlS x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXk o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YpH;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
refine(YBB _ e Live T _(YpZ _ _ Live T Yh8K _ M 5)M(fun _=>false)_ _(YhAJ f0 Kind)e None y(reached_root _ _)Ie Run Logic.I).
2:{ intros q Sp;discriminate. }
intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yh8K in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;split.
*exact(YgQl o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSw(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
*exact(YgQl o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgMA o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
Qed.
End Prefix.
Lemma YhAL {F} (stop cut:prog 64->bool)target(site:state 64 F)body h first x:caller_path cut first x body h ->prefix_target(fun p=>stop p||cut p) []body=Some first ->stop first=false ->caller_path stop target site first x ->caller_path stop target site body h.
Proof.
intros P;induction P;intros Test Off Tail;[exact Tail| | |].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(Dec k sh e b))eqn:C.
+injection Test as<-;congruence.
+eapply after_dec;[exact C|eassumption|eassumption|exact(IHP Test Off Tail)].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(Seq a b))eqn:C.
+injection Test as<-;congruence.
+destruct(_&&_)%bool in Test;[|discriminate Test].
eapply after_seq;[exact C|eassumption|exact(IHP Test Off Tail)].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(DecCall k sh f args q))eqn:C.
+injection Test as<-;congruence.
+eapply after_bind;[exact C|exact H0|exact H1|exact H2|exact H3|exact(IHP Test Off Tail)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhAM start0 kb0 h f0 ev rec u: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaB s ev rec ->storage_layout start0 s bs pl rows n bo arr tx log buf address msg fence first lo kb0 ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->caller_path Y6n(after_access(before_mark Yb5(Yh f0)))u(before_mark Yb5(Yh f0))h ->Live ev rec(ev+n2w 112)%w u.
Proof.
intros Kind H Before After Buffer Arena M Fr Gap Stack(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Seed Walk.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypj x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSg x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yys _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzU x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yh8U _ _ _ _ _ Walk)as(y&Run&E).
refine(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y u Fr Gap Cls Before After(f_equal(@Yx _)(eq_sym E))(f_equal(@memaddrs _ _)(eq_sym E))(f_equal(@be _ _)(eq_sym E))_).
refine(YhAK s bs tx msg fence first ev rec a Fr Gap Cls(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h y f0 Kind Mh _ Run).
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yys _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC6 s h H));split;auto|].
exact(YPZ s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
Theorem YhAN start kb(entry site h:S)op ev rec a b c d target:let body:=Yh(Yax op)in let region:=Y2c(op=?242) (after_access body)in(op=241 \/op=242) ->mapped entry ->YH ev ->YF entry ev ->FLOOKUP(locals entry)(strlit "value")=Some(Yjv a b c d) -> ((op=?242)=false ->YhA9 entry a b c d) ->caller_path Yb5 target site region entry ->Yj h=Yj s ->Yae s ev ->YZ s ->mapped s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->w2n rec+104<=w2n ev ->YaB s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yh9x s bs pl rows n bo arr tx log buf address msg fence first lo h(Yax op)ev rec ->let pre:=before_mark Yb5 body in caller_path Yaog(Y2c(op=?242) (after_access pre))entry pre h ->exists gas rest,eval site YIw=Some(ValWord gas) /\ caller_path Yb5 target site(YOb body)rest/\ reached region entry(YOb body)rest/\YF rest ev/\ spendable rest ev+w2n gas+100+Yaoa(Yjv a b c d)<=spendable entry ev.
Proof.
intros body region Kind M Fr Act Val Prior Path H Buf Arena Ms Layout Root Seed Gap St Before After Writers pre Access.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
refine(YhAH s bs pl rows n bo arr tx log buf address msg fence first lo entry site h op ev rec a b c d target Kind M Fr Act Val Prior Path Mh Gap St Before After Writers(cut_path_reaches _ _ _ _ _ Access)_).
intros v Walk.
refine(YhAM start kb h(Yax op)ev rec v _ H Before After Buf Arena Ms Fr Gap St Layout Root Seed _).
- destruct Kind as[->| ->];[left|right];reflexivity.
- refine(YhAL _ _ _ _ _ _ _ _ Access _ eq_refl Walk).
unfold pre,body;destruct Kind as[->| ->];reflexivity.
Qed.
End Loss.
End Qbts.
Module Qbtt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsu Qbe8 Qbss Qbf3 Qbsl Q7H QbeH QPb Qbsp Qbst QbYd QSu QDp Qbtm Qbts Qbtp QnM Qas QyV Qq6 QZ QT QU QbW Qao Qa51 Qbo QaG Qfo QbE QaE Qh0 Q2a Qml QaM QQ Qa5u Qac QJ Qab Qaj Qa55 QY QN Qa3 Qf3 Qa53 Qde QR3 Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition YhAO(p:prog 64):=match find_binding(strlit "value")p with|Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Lemma value_bound(h u:state 64 HostMemory.HostMemory)op target:let pre:=before_mark Yb5(Yh(Yax op))in(op=241 \/op=242) ->caller_path Yaog target u pre h ->exists a b c d,FLOOKUP(locals u)(strlit "value")=Some(Yjv a b c d).
Proof.
intros pre Kind Path.
set(tail:=YhAO pre).
assert(Cut:prefix_target(fun p=>Yaog p||Yvt(strlit "value")p) []pre=Some(DecCall(strlit "value")(Comb[One;One;One;One])(strlit "stack_pop")[]tail))by(unfold tail,pre;destruct Kind as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ Path Cut eq_refl)as(x&_&Rest).
inversion Rest as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(YFO v Sv)as(a&b&c&d& ->).
exists a,b,c,d;rewrite(path_local _ _ _ _ _(strlit "value")P ltac:(unfold tail,pre;destruct Kind as[->| ->];vm_compute;reflexivity)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YhAP(h u:state 64 HostMemory.HostMemory)ev mark target p:mapped h ->YH ev ->YF h ev ->caller_path mark target u p h ->prefix_gas mark Yh8H p=true ->YF u ev/\spendable u ev<=spendable h ev.
Proof.
intros M Fr Act Path Check.
exact(Yh7n(Yh8D ev) (Yh8E ev) (Yh8F ev)_ _ _(fun f=>Yh8I(before_mark mark p)h ev f M Fr)_ _ _ _ _ Path Check(reached_root _ _)Act).
Qed.
Definition YhAQ:=match find_binding(strlit "vz")(before_mark Yb5(Yh guestFn_op_call))with|Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Lemma YhAR(h u:state 64 HostMemory.HostMemory)ev target a b c d:let pre:=before_mark Yb5(Yh guestFn_op_call)in mapped h ->YH ev ->YF h ev ->FLOOKUP(locals u)(strlit "value")=Some(Yjv a b c d) ->caller_path Yaog target u pre h ->YF u ev/\spendable u ev<=spendable h ev/\YhA9 u a b c d.
Proof.
intros pre M Fr Act Val Path.
assert(Cut:prefix_target(fun p=>Yaog p||Yvt(strlit "vz")p) []pre=Some(YhAA(Seq Ygdw YhAQ)))by reflexivity.
destruct(YWk _ _ _ _ _ _ _ Path Cut eq_refl)as(x&Early&Rest).
destruct(YhAP _ _ _ _ _ _ M Fr Act Early eq_refl)as(Ex&Less).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Early))as Mx.
rewrite(path_local _ _ _ _ _(strlit "value")Rest ltac:(vm_compute;reflexivity))in Val.
destruct(YhAB Yaog _ _ _ _ _ _ _ _ eq_refl(proj1 Mx)Val Rest)as(y&Y&Ry&Same&_&test&tested&vz&Flag&Info).
destruct(Y3f _ _ _ _ _ _ Y eq_refl)as(z&Guard&Z).
pose proof(path_mapped _ _ _ _ Mx Ry)as My.
pose proof(@Ygp HostMemory.HostMemory(fun _=>false)ltac:(intros f Bad;discriminate Bad)Ygdw eq_refl y z _(proj1 My)Guard)as G.
assert(Eq:Yx z=Yx x)by exact(eq_trans G Same).
assert(Ez:YF z ev)by(unfold YF;rewrite(f_equal snd Eq:globals z=globals x);exact Ex).
pose proof(reached_child _ _ _ _ _ _ Ry(seq_right_run _ _ _ _ Guard))as Rz.
destruct(YhAP _ _ _ _ _ _(path_mapped _ _ _ _ Mx Rz)Fr Ez Z eq_refl)as(Eu&I).
split;[exact Eu|split].
- unfold spendable,Qa3.Ybn,Yl in I,Less|-*;rewrite(f_equal fst Eq:memory z=memory x)in I;lia.
- exists test,tested,vz;split;[|exact Info].
unfold Ya;rewrite(path_local _ _ _ _ _(strlit "vz")Y ltac:(vm_compute;reflexivity));exact Flag.
Qed.
Lemma YhAS {F} target(x:state 64 F)body h:caller_path Yaog target x body h ->prefix_target(fun p=>Yb5 p||Yaog p) []body=Some target ->Yb5 target=false ->caller_path Yaog(before_mark Yb5 target)x(before_mark Yb5 body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target Yb5 orb]in Test.
rewrite H in Test;cbn[before_mark Yb5];eapply after_dec;[exact H|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb5(Seq a b))eqn:C;[injection Test as<-;congruence|].
destruct(_&&_)%bool in Test;[|discriminate].
eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb5(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhAT start kb(site h:S)op ev rec target:let body:=Yh(Yax op)in(op=241 \/op=242) ->YH ev ->caller_path Yb5 target site body h ->Yj h=Yj s ->Yae s ev ->YZ s ->mapped s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->w2n rec+104<=w2n ev ->YaB s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yh9x s bs pl rows n bo arr tx log buf address msg fence first lo h(Yax op)ev rec ->exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(Yjv a b c d) /\ eval site YIw=Some(ValWord gas) /\ caller_path Yb5 target site(YOb body)rest/\ reached body h(YOb body)rest/\YF rest ev/\ spendable rest ev+w2n gas+100+Yaoa(Yjv a b c d)<=spendable s ev.
Proof.
intros body Kind Fr Path H Buf Arena Ms Layout Root Seed Gap St Before After Writers.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
assert(E:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 St))).
set(pre:=before_mark Yb5 body).
set(region:=Y2c(op=?242)(after_access body)).
assert(Cut:prefix_target(fun p=>Yb5 p||Yaog p) []body=Some region)by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ Path Cut eq_refl)as(entry&Early&Rest).
pose proof(cut_path_reaches _ _ _ _ _ Early)as R.
pose proof(YhAS _ _ _ _ Early Cut eq_refl)as Access.
assert(Form:before_mark Yb5 region=Y2c(op=?242)(after_access pre))by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in Access.
destruct(value_bound h entry op _ Kind Access)as(a&b&c&d&Val).
assert(Ready:YF entry ev/\spendable entry ev<=spendable h ev/\ ((op=?242)=false ->YhA9 entry a b c d)).
{ destruct Kind as[->| ->].
- destruct(YhAR h entry ev _ a b c d Mh Fr E Val Access)as(A&L&T);auto.
- destruct(YhAP _ _ _ _ _ _ Mh Fr E Access eq_refl)as(A&L).
split;[exact A|split;[exact L|discriminate]]. }
destruct Ready as(Act&Less&Prior).
destruct(YhAN s bs pl rows n bo arr tx log buf address msg fence first lo start kb entry site h op ev rec a b c d target Kind(path_mapped _ _ _ _ Mh R)Fr Act Val Prior Rest H Buf Arena Ms Layout Root Seed Gap St Before After Writers Access)as(gas&rest&Field&More&Visit&Er&Debit).
exists a,b,c,d,gas,rest;split.
- rewrite(path_local _ _ _ _ _(strlit "value")Rest ltac:(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity));exact Val.
- refine(conj Field(conj More(conj(reached_trans _ _ _ _ _ _ R Visit)(conj Er _)))).
change(spendable entry ev<=spendable(Yj h)ev)in Less;rewrite H in Less;exact(N.le_trans _ _ _ Debit Less).
Qed.
End Loss.
End Qbtt.
Module Qbtu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QuQ Qbbr QbWk Q7H QbcB QbdB QPb QYM Qbd3 QXm Qbsp QbYd QSu QDp Qbtk Qbtt Qbtm Qas QyV Qq6 QT Q0w QDd Qe0 QbW Qan Qao Qa51 Qbo QaG Qfo QbE Qah QaE QaU Qml QaM QQ Qa9 Qac Qai Qaq QJ Qab Qa55 QY QN QG Qf3 Qay QCI Qak QbS4 Qar Qa6 QdA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhAU input ctxt s0 k sys lower h op ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->YgRu s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcC bs tx msg fence first s ev ->Yh9x s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygav s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>Yh9r input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Gap)as Lookup.
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Yh9v s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
intros site f args x p ls rt val z Fns Here Visit I0 Enter Body.
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb5(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\(forall q,w2n rec<=w2n q ->memory z' q=memory y q)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGb bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "is_account_alive"))as[Account|Other].
{ exact(Accounts Cls Cell site f args x p ls rt val z(or_intror Account)Here Visit I0 Enter Body ltac:(congruence)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGt(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgRg op h x site args Op Mh Visit Here _).
destruct(wmark(Yhu op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y80 x ev ls Fr(proj2(proj2 I0))).
exact(YgRf op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6K s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgRc x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|intros q Q;apply High;pose proof(YcS x ev rec(proj1(proj2 Wa)));lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb5(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y4m en z val(fun y=>Live ev rec a y/\(forall q,w2n rec<=w2n q ->memory y q=memory x q))Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
intros i I;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru);split.
-- exact(YgYP s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
intros q Q;rewrite Hi;[exact(Ru q Q)|pose proof(YcS s ev rec Stack);lia].
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly Kp).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz Kp).
Qed.
Theorem YhAV input ctxt s0 k sys lower h op ev rec kb site target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->let body:=Yh f0 in caller_path Yb5 target site body h ->exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(Yjv a b c d) /\ eval site YIw=Some(ValWord gas) /\ caller_path Yb5 target site(YOb body)rest/\ reached body h(YOb body)rest/\YF rest ev/\ spendable rest ev+w2n gas+100+Yaoa(Yjv a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap body Path.
pose proof(YPQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(YhAU input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
exact(YhAT s bs pl rows n bo arr tx log buf address msg fence first lo start kb site h op ev rec target Op Fr Path H Buffer Arena Ms Layout Init Seed Gap Stack Before After Writers).
Qed.
End Loss.
End Qbtu.
Module Qbtv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Qbbr Qbe6 QbeD QbWk Q7H QbcB QPb QFa QVX QI2 QKN QbYd QbYe QSu QN5 QDp Qbtk Qbtu Qcx Qas QyV Qkp QZ QT QkX QbW Qan Qaa Qao Qb9 Qbj Qbo QaG Qfo QbE Qah QaE QaU Qqh QdH Qml QaM QQ Qjy Qa9 QfO Qac Qbe5 Qai Qaq QJ QbD Qab Qaj QY QN QG Qay Qar Qa6 QdA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhAW input ctxt s0 k sys lower h op ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->let pre:=before_mark Yb5(Yh f0)in forall mark target x,(mark=sender_site \/mark=Yr2) ->caller_path mark target x pre h ->Live ev rec(ev+n2w 112)%w x/\ (mark=Yr2 ->Yl x ev 32=Yl s ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap pre mark target x0 CutMark Path0.
pose proof(YPQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(YhAU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Price.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Yh9v s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypj x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSg x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yys _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzU x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(Step:forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->sender_site site=true) ->forall x p ls rt v z,reached(before_mark Yb5(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yah v ->Live ev rec a z/\record_words x z rec/\(f<>strlit "extend_memory" ->Yl z ev 32=Yl x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(Y6t start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YY2 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6f _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGN start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
enough(Live ev rec a z/\record_words x z rec/\Yl z ev 32=Yl x ev 32)as(J0&J1&J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ym0 in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeY f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Foot:Live ev rec a z/\forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ destruct(classic(f=strlit "get_account"))as[Account|Other].
- exact(Accounts Cls Cell site f args x p ls rt val z(or_introl Account)Here Visit I0 Enter Body Sender).
- exact(Price site f args x p ls rt val z ltac:(tauto)Here Visit I0 Enter Body). }
destruct Foot as(Lz&W);split;[exact Lz|split].
- intros i I;unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt ev);pose proof(YgXq ev rec Gap i I);destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- unfold Yl;apply W;destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Writers:forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->sender_site site=true) ->YcR(before_mark Yb5(Yh f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz&W&_).
exact(conj Lz(Yrd s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yys _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC6 s h H));split;auto|].
exact(YPZ s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
pose proof(cut_path_reaches _ _ _ _ _ Path0)as At.
destruct(YfM _ _ _ _ _ Path0)as(y&Exec&Eq).
destruct(YgdM s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h y f0 None mark Kind Mh CutMark Writers InitH Exec Logic.I)as(Iy&_).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
split.
- exact(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x0 Fr Gap Cls Before After(eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(YI _ _ _ _ Exec Mh)))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Iy).
- intros ->.
assert(Init32:Yl h ev 32=Yl s ev 32)by(unfold Yl;now rewrite(f_equal memory H:memory h=memory s)).
unshelve epose proof(Ygdn s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h y f0 None Kind Mh _(conj(proj1 InitH)Init32)Exec Logic.I)as(Iz&Len).
+intros site f args Name Here x p ls rt v z Visit(I0&Lx)Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\ (YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply Ym0 in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|]; (split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne&Ng&F).
destruct(Step site f args F Here ltac:(tauto)x p ls rt v z Visit I0 Enter Body Good)as(Ly&_&L).
exact(conj Ly(eq_trans(L Ne)Lx)).
+unfold Yl;rewrite<-(f_equal fst Eq:memory y=memory x0);exact Len.
Qed.
End Loss.
End Qbtv.
Module Qbtw.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import QT Qav Qb9 Qfo Qbp QbH QaM Qbe5 QJ Qa55 QN QbS4.
Open Scope N_scope.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_sequence_spine(p:prog 64):bool:=if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_sequence_spine b|Dec _ _ _ b=>checked_sequence_spine b|DecCall _ _ f _ b=>allowed f&&checked_sequence_spine b|_=>false end.
Hypothesis closed:forallb(YaF mark allowed)(functions guestAst)=true.
Lemma sequence_spine_path {F} p:checked_sequence_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfB _ _ _ _ C Edge)as Cu;cbn[checked_sequence_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
Definition expansion_bad:=Eval vm_compute in grow_bad Yr2[]20.
Definition YhAX f:=negb(YdB expansion_bad f).
Example expansion_closed:forallb(YaF Yr2 YhAX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YddA {F} op(h rest:state 64 F):let body:=Yh(Yax op)in(op=241 \/op=242) ->code h=Yi ->reached body h(YOb body)rest ->caller_path Yr2(YOb body)rest body h.
Proof.
intros body Kind C R.
refine(sequence_spine_path Yr2 YhAX expansion_closed body _ h rest _ C R _);unfold body;destruct Kind as[->| ->];vm_compute;reflexivity.
Qed.
End Qbtw.
Module Qbtx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbWk Q7H QPb Qbsp Qbt5 QbYd QSu QDp Qbtv Qbtw Qbtu Qas QyV Qq6 QT QbW Qan Qem Qao Qa51 Qbo QaG Qfo QbE Qws Qah QaE Q2a QaY Qml QaM QQ Qa9 Qac Qbe5 Qai QJ Qab Qa55 QY QN QG Qf3 Qay Qar QdA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YhAY {F} target(x:state 64 F)body h:caller_path Yr2 target x body h ->prefix_target(fun p=>Yb5 p||Yr2 p) []body=Some target ->Yb5 target=false ->caller_path Yr2(before_mark Yb5 target)x(before_mark Yb5 body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target Yb5 orb]in Test.
rewrite H in Test;cbn[before_mark Yb5];eapply after_dec;[exact H|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb5(Seq a b))eqn:C;[injection Test as<-;congruence|].
destruct(_&&_)%bool in Test;[|discriminate].
eapply after_seq;[exact H|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb5(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Definition YhAZ body:=match YOb body with Seq _ rest=>rest|_=>Skip end.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhAa input ctxt s0 k sys lower h op ev rec kb site target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->YdK s ev ->let body:=Yh f0 in caller_path Yb5 target site body h ->exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(Yjv a b c d) /\ eval site YIw=Some(ValWord gas) /\ caller_path Yb5 target site(YhAZ body)rest/\ reached body h(YhAZ body)rest/\YF rest ev/\ spendable rest ev+w2n gas+100+Yaoa(Yjv a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len body Path.
destruct(YhAV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path)as(a&b&c&d&gas&rest&Val&Field&Walk&R&Er&Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
pose proof(YddA op h rest Op(proj1 Mh)R)as Exp.
assert(Cut:prefix_target(fun p=>Yb5 p||Yr2 p) []body=Some(YOb body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(YhAY _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
destruct(YhAW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Yr2 _ rest(or_intror eq_refl)E)as((((Wa&St&_) &_) &Bf&Ga) &L).
assert(Aligned:YdK rest ev)by exact(YsK s rest ev Len(L eq_refl)).
assert(Shape:YOb body=Seq(discard "extend_memory"[Y4p])(YhAZ body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h(YOb body)rest)in R.
change(caller_path Yb5 target site(YOb body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(Y3f _ _ _ _ _ _ Walk eq_refl)as(z&Call&Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(Yh8e start rest z ev rec _ M0(reached_trans _ _ _ _ _ _ Hit Rc)Fr Gap(conj St Aligned)Bf Ga Call)as(_&Ez&Debit).
exists a,b,c,d,gas,z;refine(conj Val(conj Field(conj Next(conj(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))(conj Ez _))))).
lia.
Qed.
End Loss.
End Qbtx.
Module Qbty.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsv Qbsw Qbss QbWk Q7H QPb QbYd QSu QDp Qbtq Qbtx Qbtw Qbtl Qbtm Qbts Qbtu Qcx Qas QyV QT QbW Qan Qem Qao Qbo Qfo QbE Qah QaE Qml QaM QQ Qa9 Qac Qbe5 Qai QJ Qab Qaj Qa55 QY QN QG Qay Qa53 QHV QR3 Qar QdA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhAb input ctxt s0 k sys lower h op ev rec kb rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->YdK s ev ->let body:=Yh f0 in reached body h(YOb body)rest ->YmP s ev rec rest.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len body R.
pose proof(YPQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(YhAU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
pose proof(YddA op h rest Op(proj1 Mh)R)as Exp.
assert(Cut:prefix_target(fun p=>Yb5 p||Yr2 p) []body=Some(YOb body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(YhAY _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
set(pre:=before_mark Yb5 body)in*.
assert(A:prefix_target(fun p=>Yr2 p||Y6n p) []pre=Some(after_access pre))by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ E A ltac:(unfold pre,body,f0;destruct Op as[->| ->];reflexivity))as(v&Price&More).
assert(B:prefix_target(fun p=>Yr2 p||Yun p) [] (after_access pre)=Some(YhAD(YPY pre)))by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ More B eq_refl)as(x&Middle&EndPath).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
pose proof(YhAM s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v Kind H Before After Buffer Arena Ms Fr Gap Stack Layout Init Seed Price)as LiveV.
assert(Check:value_prefix Yun Yh9y(after_access pre)=true)by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(Yh9z s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec _ v x _ Mh Fr Gap Stack Before After Writers(cut_path_reaches _ _ _ _ _ Price)Middle Check LiveV)as(_&_&Transfer).
pose proof(path_mapped _ _ _ _ Mh(cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(YfM _ _ _ _ _ EndPath)as(y&Eval&Same).
apply(YIY s y rest ev rec(eq_sym Same)).
refine(Yh8N _ x y s ev rec None _ Mx Fr Gap(Transfer s _)Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- destruct(YfM _ _ _ _ _ Price)as(z&Exec&Eq).
apply(YIY s z v ev rec(eq_sym Eq)).
refine(Yh8N _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
+unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
+refine(YIY s s h ev rec(f_equal(@Yx _)H)_).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len).
Qed.
End Loss.
End Qbty.
Module Qbtz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsw QCi Qbt4 Qbbr QbWk Q7H QPb QKN Qbtj QbYd QSu QDp QbeA Qbtv Qbtx Qbtk Qbty Qbtu Qas QyV Qkp QT QbW Qan Qem Qaa Qao QaG Qfo QbE Qws Qah QaE Q2a QaY Qml QaM QQ Qa9 Qac Qai QJ Qab Qa55 QY QN QG Qay Qar Qa6 QdA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhAc input ctxt s0 k sys lower h op ev rec kb site target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->YdK s ev ->let body:=Yh f0 in caller_path Yb5 target site body h ->YmP s ev rec site.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len body Path.
destruct(YhAV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path)as(a&b&c&d&gas&rest&Val&Field&Walk&R&Er&Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
pose proof(YhAb s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb rest D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len R)as View.
assert(Shape:YOb body=Seq(discard "extend_memory"[Y4p])(YhAZ body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h(YOb body)rest)in R.
change(caller_path Yb5 target site(YOb body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(Y3f _ _ _ _ _ _ Walk eq_refl)as(z&Call&Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(Yh8c start rest z s ev rec _ M0(reached_trans _ _ _ _ _ _ Hit Rc)Fr Gap View Call)as(_&Vz&_).
assert(Sh:YhAZ body=Y7b op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
refine(Yh9q op h z site s ev rec target Op Mh Fr Gap _ At Vz Next).
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
intros node x args p ls rt val fin Visit Mark Here Enter Run(((St&Obs) &_) &L).
destruct(YhAW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap sender_site _ x(or_introl eq_refl)Visit)as(Lx&_).
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(ptr:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec ptr).
{ refine(conj K(conj Unt(conj Lev _)));unfold ptr;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yh9v s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec ptr lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell node _ args x p ls rt val fin(or_introl eq_refl)Here(cut_path_reaches _ _ _ _ _ Visit)Lx Enter Run(fun _=>Mark))as((((_&Sf&_) &_) &Bf&Ga) &Keep).
refine(conj(conj(conj Sf _)(conj Bf Ga))(YsK x fin ev L _)).
- intros q I;rewrite<- (Obs q I);apply Keep.
destruct I as([(off&Low& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite Yo by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Loss.
End Qbtz.
Module Qbu0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeT Qbbt QbeV QbI6 Qbsp Qbso QZ QT Qpl QU Qsu QbW Qao QaI Qam QaG QCS QFE QDc QbO1 QQ QaB QeR QaZ QlW QN QaA Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma YhAd(x z:S):mapped x ->YaB x ev rec ->evaluate(clear_empty,x)=(None,z) ->Yl z ev 32=Yl x ev 32.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:QaA.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbM _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9F entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
apply Keep;intros i In E;apply YdC in E;cbn[List.In]in In;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma YhAe(s t:S):YF s ev ->evaluate(cr_s2,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Ev E.
change(evaluate(Yvo 72 "reservoir",s)=(None,t))in E.
destruct(YapA _ _ _ _ E)as(e&_&_&Act&_&_&_&Other).
unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
apply Other;intro H;apply YdC in H;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma YhAf(s t:S)p: (p=YAc \/p=YCR) ->mapped s ->YaB s ev rec ->evaluate(p,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=YgeO(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold YgeO in Run.
destruct(Ya2 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YgXH ev rec Fr Gap YfxW s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YI _ _ _ _ Push M)as M1.
destruct(YdW _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya2 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Ygec ev rec Fr Gap d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya2 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgXJ ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
pose proof(Yff1 _ _ _ _ _ _ _ Ck M Fr Gap Q Push Logic.I)as K1.
pose proof(YhAd d m2 M1(proj1(proj1 Q1))Rc)as K2.
change(Yl m2 ev 32=Yl m1 ev 32)in K2.
assert(K3:Yl m3 ev 32=Yl m2 ev 32).
{ destruct(Yuq _ _ _ _ St1)as(w&Vw).
change(evaluate(panLang.Store(YfH(strlit "ev")64) (Op asm.Add[Ybb(strlit "ev")64;YIw]),m2)=(None,m3))in St1.
change(eval m2(Op asm.Add[Ybb(strlit "ev")64;YIw])=Some w)in Vw.
destruct(YBt _ _ _ _ Vw)as(reg&g&A&B& ->).
pose proof(YdJ m2 _ ev 64(proj1(proj1(proj1(proj1 Q2)))))as Addr.
apply(proj2(proj2(YbQ _ _ _ _ _ _ Addr Vw St1))).
intro H;apply YdC in H;change(dimword 64)with 18446744073709551616 in*;lia. }
change(Yl u ev 32=Yl s ev 32).
rewrite<-K1,<-K2,<-K3.
pose proof(proj1(proj1(proj1(proj1 Q3))))as E3.
destruct End as[->| ->].
- exact(YhAe m3 u E3 Rest2).
- destruct(Ya2 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite<-(YhAe m3 m4 E3 St2).
rewrite S2 in St2.
pose proof(YgXJ ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
exact(Yh7s m4 u ev(YI _ _ _ _ St2(YI _ _ _ _ St1 M2))Fr(proj1(proj1(proj1(proj1 Q4))))IfR).
Qed.
Lemma YhAg(s t:S)p ex: (p=YAc \/p=YCR) ->mapped s ->YaB s ev rec ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfxW q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold YgeO;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YBb _(Yn2 16)_ Safe m t ex(proj1(YI _ _ _ _ Push M))Rest).
- exact(Yff1 _ _ _ _ _ _ _(proj1 cr_checks)M Fr Gap Q Push eq_refl).
Qed.
End PaidReject.
End Qbu0.
Module Qbu1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlk QeU QbsH QbeT Qbbt QbeV Qbsp QZ QT Qpl QU Qsu QbW Qao QaI Qam QaG QAU QaY QCS QFE QDc QbO1 QQ Qaz QaB QeR QaZ QbCx Qcn QJ QlW QAf QN Qap Qa3 Qf3 QaA Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma YhAh(s t:S):mapped s ->Ya7 s ev rec ->evaluate(YfxW,s)=(None,t) ->locals t=locals s/\ spendable t ev=spendable s ev.
Proof.
intros M(Ev&Cur&Empty&Stack)Push.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(discard "stack_push" args,s)=(None,t))in Push.
destruct(YaC YE(discard "stack_push" args)s)as(k&W).
destruct(YBE s _ _ _ k Push W)as(vs&p&ls&sh&value&z&j&Args&Lookup&Body&_& -> &_).
assert(Clock:clock s<>0).
{ intro Zero;unfold discard in Push;rewrite evaluate_eqn in Push;cbn[evaluate_body]in Push;rewrite Args,Lookup,Zero in Push;discriminate. }
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;auto).
destruct(YEj s args p ls sh(proj1 M)Enter)as(-> &Width).
split;[reflexivity|].
exact(YfJr(set_locals ls(dec_clock s))z ev _ M Fr Ev Stack Width Body Logic.I).
Qed.
Lemma YhAi(x z:S):mapped x ->YaB x ev rec ->evaluate(clear_empty,x)=(None,z) ->locals z=locals x/\spendable z ev=spendable x ev.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:QaA.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbM _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9F entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
split;[reflexivity|].
change(spendable u ev=spendable x ev).
unfold spendable,Ybn,Yl.
rewrite !Keep;[reflexivity| |];intros i In E;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in In;lia.
Qed.
Lemma YhAj(s t:S)gas:YF s ev ->eval s YIw=Some(ValWord gas) ->evaluate(cr_s1,s)=(None,t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros Ev Gas E.
change(evaluate(panLang.Store(YfH(strlit "ev")64) (Op asm.Add[Ybb(strlit "ev")64;YIw]),s)=(None,t))in E.
destruct(Yuq _ _ _ _ E)as(v&V).
destruct(YBt _ _ _ _ V)as(reg&g&A&B& ->).
rewrite Gas in B;injection B as<-.
pose proof(YdJ s _ ev 64 Ev)as Addr.
pose proof(YmE _ _ _ _ Addr A)as Reg.
destruct(proj2(YbQ _ _ _ _ _ _ Addr V E))as(Total&Keep).
unfold spendable,Ybn,Yl in*.
rewrite(Keep(ev+n2w 192)%w)by(intro H;apply YdC in H;change(dimword 64)with 18446744073709551616 in*;lia).
rewrite Total,Reg;pose proof(YayJ reg gas);lia.
Qed.
Lemma YhAk(s t:S):YF s ev ->evaluate(cr_s2,s)=(None,t) ->spendable t ev=spendable s ev.
Proof.
intros Ev E.
change(evaluate(Yvo 72 "reservoir",s)=(None,t))in E.
destruct(YapA _ _ _ _ E)as(e&_&_&Act&_&_&_&Other).
unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
unfold spendable,Ybn,Yl.
rewrite Other,Other by(intro H;apply YdC in H;change(dimword 64)with 18446744073709551616 in*;lia).
reflexivity.
Qed.
Lemma YhAl(s t:S)p gas:eval s YIw=Some(ValWord gas) -> (p=YAc \/p=YCR) ->mapped s ->YaB s ev rec ->evaluate(p,s)=(None,t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros Gas Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=YgeO(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold YgeO in Run.
destruct(Ya2 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YgXH ev rec Fr Gap YfxW s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YI _ _ _ _ Push M)as M1.
destruct(YdW _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya2 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Ygec ev rec Fr Gap d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya2 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgXJ ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
destruct(YhAh s m1 M(proj1 Q)Push)as(L1&C1).
destruct(YhAi d m2 M1(proj1(proj1 Q1))Rc)as(L2&C2).
assert(G2:eval m2 YIw=Some(ValWord gas)).
{ unfold YIw in*;cbn[eval]in Gas|-*;rewrite L2;unfold d;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L1;exact Gas. }
pose proof(YhAj m2 m3 gas(proj1(proj1(proj1(proj1 Q2))))G2 St1)as C3.
change(spendable m2 ev=spendable m1 ev)in C2.
change(spendable u ev<=spendable s ev+w2n gas).
pose proof(proj1(proj1(proj1(proj1 Q3))))as E3.
destruct End as[->| ->].
- rewrite(YhAk m3 u E3 Rest2);lia.
- destruct(Ya2 _ _ _ _ Rest2)as(m4&St2&IfR).
pose proof(YhAk m3 m4 E3 St2)as C4.
rewrite S2 in St2.
pose proof(YgXJ ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
pose proof(Yh6s m4 u ev(YI _ _ _ _ St2(YI _ _ _ _ St1 M2))Fr(proj1(proj1(proj1(proj1 Q4))))IfR)as C5;lia.
Qed.
Lemma YhAm(s t:S)p ex: (p=YAc \/p=YCR) ->mapped s ->YaB s ev rec ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->spendable t ev=spendable s ev.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfxW q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold YgeO;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YBb _(Yn2 16)_ Safe m t ex(proj1(YI _ _ _ _ Push M))Rest).
- destruct(proj1 Q)as(Ev&Cur&Empty&Stack).
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
destruct(YcMk s t args ev ex M Fr Ev(YeqY _ _ Stack)Push)as(_&_&Data).
unfold spendable,Ybn,Yl;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
Qed.
End PaidReject.
End Qbu1.
Module Qbu2.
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
Import Qbsw Qbrs Qbrr QbeV QbI6 Qbsp Qbso Qbu0 Qbu1 QfX Ql9 Qem Qao QFI QFE QDc QQ QzB Qff Qab QN Qf3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhAn(a site post fin y:S)ev rec p gas value: (p=YAc \/p=YCR) ->mapped site ->YH ev ->w2n rec+104<=w2n ev ->YmP a ev rec site ->eval site YIw=Some(ValWord gas) ->spendable site ev+w2n gas<=spendable a ev ->evaluate(p,site)=(None,post) ->evaluate(QFI.after_started,post)=(Some(panSem.Return value),fin) ->Yj y=Yj fin ->Yms a y ev rec.
Proof.
intros Kind M Fr Gap(((St&Obs) &_) &Len)Gas Budget Run Tail Fy.
pose proof(YI _ _ _ _ Run M)as Mp.
destruct(proj1(Yged ev rec Fr Gap site post p Kind M St Run))as(Live&Watch).
assert(B:YdO a post ev rec).
{ split;[exact Live|intros addr In;rewrite(Watch addr In);exact(Obs addr In)]. }
destruct(Yh7v post fin a ev rec _ Mp Fr Gap B Tail Logic.I)as(((E&R&_) &_) &W).
change(Yms a(Yj y)ev rec);rewrite Fy.
split;[exact W|split].
- refine(YsK post fin ev _(Yff1 _ _ _ _ _ _ _ started_tail_checked Mp Fr Gap(proj1 B)Tail Logic.I)).
exact(YsK site post ev Len(YhAf ev rec Fr Gap site post p Kind M St Run)).
- left;refine(conj E(conj R _)).
assert(Static:Yeh(effect_function YAl 1)QFI.after_started=true)by reflexivity.
pose proof(proj2(YfJv _ _ _ ev rec _ _ Static Mp Fr(proj1(proj1 B))Tail Logic.I))as Same.
change(spendable fin ev<=spendable a ev);rewrite Same.
exact(N.le_trans _ _ _(YhAl ev rec Fr Gap site post p gas Gas Kind M St Run)Budget).
Qed.
Theorem YhAo(a site y:S)ev rec p ex: (p=YAc \/p=YCR) ->mapped site ->YH ev ->w2n rec+104<=w2n ev ->YmP a ev rec site ->spendable site ev<=spendable a ev ->evaluate(p,site)=(Some(Exception(strlit "EvmErr")ex),y) ->Yr0 a y ev rec.
Proof.
intros Kind M Fr Gap(((St&Obs) &_) &Len)Budget Run.
destruct(proj1(Ygee ev rec Fr Gap site y p ex Kind M St Run))as(((E&R&Emp&_) &_) &Watch).
refine(conj E(conj R(conj Emp(conj _(conj _ _))))).
- intros addr In;rewrite(Watch addr In);exact(Obs addr In).
- exact(YsK site y ev Len(YhAg ev rec Fr Gap site y p ex Kind M St Run)).
- rewrite(YhAm ev rec Fr site y p ex Kind M St Run);exact Budget.
Qed.
End Qbu2.
Module Qbu3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbsw Qbrs Qbrr Qbsp Qbu2 QyV QT Qao QFI QCS QFE QDc QRN QaM QQ QfO Qbd QJ QN Qf3 QcG.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YWr(a y:S)ev rec(r:option(result 64)):Prop:=match r with|Some(panSem.Return _) =>Yms a y ev rec|Some(Exception _ _) =>Yr0 a y ev rec|_=>False end.
Theorem YhAp(a h u last:S)f target r ev rec gas: (f=guestFn_op_call \/f=guestFn_op_callcode) ->prefix_target Yb5[] (Yh f)=Some target ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->YmP a ev rec u ->eval u YIw=Some(ValWord gas) ->spendable u ev+w2n gas<=spendable a ev ->reached(Yh f)h target u ->evaluate(target,u)=(r,last) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YWr a last ev rec r \/exists pay,(pay=cc_pay \/pay=YvO) /\ reached(Yh f)h pay u/\ ((exists v m,r=Some(panSem.Return v) /\evaluate(pay,u)=(None,m) /\evaluate(after_started,m)=(r,last)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(pay,u)=(r,last))).
Proof.
intros Kind Cut Mu Fr Gap View Gas Budget Site Run Flow.
assert(Parts:exists reject pay,(reject=YAc \/reject=YCR) /\ (pay=cc_pay \/pay=YvO) /\target=Seq(If YAI reject pay)after_started/\ falls_through(If YAI reject pay)=true).
{ destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
exists YCR,YvO;rewrite call_tail_shape in Sh;auto.
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
exists YAc,cc_pay;rewrite cc_tail_shape in Sh;auto. }
destruct Parts as(reject&pay&Reject&Pay& -> &FT).
set(test:=If YAI reject pay)in*.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- destruct Flow as[(v& ->)|(ex& ->)].
2:{ exfalso;refine(Yj1(after_started,_)_(eq_refl:evm_free YeY after_started=true)_ _ Tail ex eq_refl).
exact(proj1(YI _ _ _ _ Test Mu)). }
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+left;exact(YhAn a u m last last ev rec reject gas v Reject Mu Fr Gap View Gas Budget Test Tail eq_refl).
+right;exists pay;split;[exact Pay|split;[exact Reach|left;exists v,m;auto]].
- pose proof(YiD test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+left;exact(YhAo a u last ev rec reject ex Reject Mu Fr Gap View ltac:(lia)Test).
+right;exists pay;split;[exact Pay|split;[exact Reach|right;exists ex;auto]].
Qed.
End Qbu3.
Module Qbu4.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import Qbc QuQ QbeB QKN QbeA Qcx Q4l QyV QZ QT Qao QaI Qam QaG Qfo QaM Qaq QJ Qa5 QY QN Qa3 Qf3 Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Lemma YhAq {F} target(u next:state 64 F)q ev(rec:word 64):YH ev ->w2n rec+104<=w2n ev ->YF next ev ->caller_path Yb5 target u(Dec(strlit "reservoir")One(Ybb(strlit "ev")72)(Seq Ygdg q))next ->exists x,reached(Dec(strlit "reservoir")One(Ybb(strlit "ev")72)(Seq Ygdg q))next q x/\ caller_path Yb5 target u q x/\spendable x ev=spendable next ev.
Proof.
intros Fr Gap Ev Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(Ygdg,?st)=(None,?last) |- _=>exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];destruct(YbQ _ _ _ _ _ _(YdJ st _ ev 72 Ev) (eq_refl:eval st(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))E)as(_&_&Keep);unfold spendable,Ybn,Yl;rewrite !Keep by(intro Bad;apply YdC in Bad;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity end.
Qed.
Definition YhAr {F} op(h:state 64 F)ev:Prop:=forall site x args b ls rt val z,caller_path sender_site site x(YeI op)h ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->spendable z ev=spendable x ev.
Lemma YhAs {F} op(h next u:state 64 F)ev(rec:word 64)target: (op=241 \/op=242) ->code h=Yi ->YH ev ->w2n rec+104<=w2n ev ->YhAr op h ev ->reached(Yh(Yax op))h(Y7b op)next ->YF next ev ->caller_path Yb5 target u(Y7b op)next ->spendable u ev=spendable next ev.
Proof.
intros Op C Fr Gap Keep R Ev Path.
destruct(Ygdh op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(YhAq _ _ _ _ _ _ Fr Gap Ev Path)as(x&Site&Tail&Len).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(Ygdf _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(Ygdi _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run)as Same.
destruct(YfM _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(YlT _ _ _ _ At)C)).
pose proof(YdD _(Yb3 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
rewrite<-Len,<-Same;unfold spendable,Ybn,Yl;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End Qbu4.
Module Qbu5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Qbbr QbWk Q7H QPb Qbsp QKN QbYd QSu QDp QbeA Qbtv Qbtx Qbtk Qbu4 Qas QyV Qq6 Qkp QZ QT QbW Qan Qem Qaa Qao Qa51 QaG Qfo QbE Qah QaE Qml QaM QQ Qa9 Qac Qai QJ Qab QY QN QG Qa3 Qf3 Qay Qar Qa6 QdA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhAt input ctxt s0 k sys lower h op ev rec kb site target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->YdK s ev ->let body:=Yh f0 in caller_path Yb5 target site body h ->exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(Yjv a b c d) /\ eval site YIw=Some(ValWord gas) /\ spendable site ev+w2n gas+100+Yaoa(Yjv a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len body Path.
destruct(YhAa s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)as(a&b&c&d&gas&rest&Val&Field&Walk&R&Er&Budget).
exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Shape:YhAZ(Yh(Yax op))=Y7b op)by(destruct Op as[->| ->];reflexivity).
unfold f0 in Walk,R;rewrite Shape in Walk,R.
enough(YhAr op h ev)as W by(rewrite(YhAs op h rest site ev rec target Op(proj1 Mh)Fr Gap W R Er Walk);exact Budget).
intros node x args p ls rt val z Visit Mark Here Enter Call.
destruct(YhAW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap sender_site _ x(or_introl eq_refl)Visit)as(Lx&_).
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(ptr:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec ptr).
{ refine(conj K(conj Unt(conj Lev _)));unfold ptr;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yh9v s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec ptr lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell node _ args x p ls rt val z(or_introl eq_refl)Here(cut_path_reaches _ _ _ _ _ Visit)Lx Enter Call(fun _=>Mark))as(_&Keep).
unfold spendable,Qa3.Ybn,Yl.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End Loss.
End Qbu5.
Module Qbu6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import ListNotations.
Import QZ Qbc Q3q Qbsp Qcx QAD QjP QT QU QZO Qbo QFE QDc QRN QaM QfO QJ Qab Qaj QlW Qa5 QN QnA QSE QbJc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Yh.
Lemma YhAu {F} gas pay root(start u m:state 64 F):eval u YIw=Some(ValWord gas) ->(pay=cc_pay \/pay=YvO) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFC u en/\Ya en(strlit "gas")gas.
Proof.
intros Gas Pay C R Run.
assert(Sh:Yfya pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(YfyZ _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& -> &Slots1).
rewrite E2 in R1,Run1;destruct(YfyZ _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& -> &Slots2).
rewrite E3 in R2,Run2;destruct(YfyZ _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& -> &Slots3).
rewrite E4 in R3,Run3;destruct(YfyZ _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& -> &Slots4).
rewrite E5 in R4,Run4.
destruct(Ydgz _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply YapC in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ split.
1:{ pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YVv \/List.nth_error args 3=Some to_target)by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(YfyX _ _ _ _ _ _ A3 A4 Eval L)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yl;rewrite<-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm. }
pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A0:List.nth_error args 0=Some YIw)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(Yh7x _ _ _ _ _ _ A0 Eval L)as(g&Amount&LocalGas).
unfold YIw in Gas,Amount;cbn[eval]in Gas,Amount.
rewrite Slots4,Slots3,Slots2,Slots1 in Amount by discriminate.
rewrite Gas in Amount;injection Amount as<-;exact LocalGas. }
rewrite !YfXa by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
Lemma YhAv {F} gas pay root(start u m:state 64 F)err:eval u YIw=Some(ValWord gas) ->(pay=cc_pay \/pay=YvO) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(Some(Exception evm_tag err),m) ->exists en mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yj m=Yj mid/\ Ya en(strlit "gas")gas.
Proof.
intros Gas Kind C R Run.
assert(Cut:prefix_target gen_mark[]pay=Some(dc_q(dc_q(dc_q(dc_q pay)))) /\ evm_error_free(evm_safe_callee 16)(before_mark gen_mark pay)=true/\ arithmetic_read_only(arithmetic_reader 5)(before_mark gen_mark pay)=true)by(destruct Kind as[->| ->];[exact cc_pay_cut|exact call_pay_cut]).
destruct Cut as(CutG&Safe&RO).
assert(Sh:Yfya pay)by(destruct Kind as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(_&_&_&_&E5).
destruct(YEL _ _ _ CutG _ _ _ _ _ _ R Run)as[Early|(v&last&Path&Site&Bind)].
{ exfalso;exact(YBb _(Yn2 16)(before_mark gen_mark pay)Safe u m err C Early). }
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YdD _(Yb3 5)_ RO u pre None C Exec)as Keep.
rewrite E5 in Bind,Site.
destruct(YfXn _ _ _ v last _ _ Bind)as(b&ls&rt&zz&Entry&Body&SF).
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Site),<-(YlT _ _ _ _ R);exact C).
pose proof Entry as(vs&Eval&Look&_);rewrite Cv in Look.
assert(A0:List.nth_error(call_args(dc_q(dc_q(dc_q(dc_q pay)))))0=Some YIw)by(destruct Kind as[->| ->];reflexivity).
destruct(Yh7x _ _ _ _ _ _ A0 Eval Look)as(g&Amount&LocalGas).
assert(Keys:prefix_target gen_mark[strlit "mcg"]pay=Some(dc_q(dc_q(dc_q(dc_q pay)))))by(destruct Kind as[->| ->];reflexivity).
pose proof(YfkZ _ _ _ _ _ _ Path Keys(strlit "mcg") (or_introl eq_refl))as Slot.
unfold YIw in Gas,Amount;cbn[eval]in Gas,Amount.
rewrite Slot,Gas in Amount;injection Amount as<-.
apply YapC in Look;subst b.
exists(set_locals ls(dec_clock v)),zz;split;[exact(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx v=Yx u);rewrite<-Data;exact Keep|split;[exact Body|rewrite Exit;exact(conj SF LocalGas)]].
Qed.
End Qbu6.
Module Qbu7.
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
Import Qbsw Qbrs Qbsp Qbso QbtB Qbu6 Qbu3 QyV QZ QT QU Qem Qao QFI Qqh QaM QQ Qbd Qac QJ Qab Qaj QN Qa3 Qf3 Qk4 Q3q.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YhAw(a u en:S)ev rec(gas:word 64):Yx en=Yx u ->YmP a ev rec u ->spendable u ev+w2n gas<=spendable a ev ->YmP a ev rec en/\spendable en ev+w2n gas<=spendable a ev.
Proof.
intros D(B&L)Budget.
pose proof(f_equal fst D:memory en=memory u)as Mem.
split;[split;[exact(rjbL_data a u en ev rec D B)|apply(YsK u en ev L);now rewrite Mem]|].
unfold spendable,Ybn,Yl;rewrite Mem;exact Budget.
Qed.
Theorem YhAx(a h u last:S)f target r ev rec(gas:word 64): (f=guestFn_op_call \/f=guestFn_op_callcode) ->prefix_target Yb5[] (Yh f)=Some target ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YmP a ev rec u ->eval u YIw=Some(ValWord gas) ->spendable u ev+w2n gas<=spendable a ev ->reached(Yh f)h target u ->evaluate(target,u)=(r,last) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YWr a last ev rec r \/exists en mid,reached(Yh f)h Ybl en/\Yx en=Yx u/\ YFC u en/\Ya en(strlit "gas")gas/\YmP a ev rec en/\ spendable en ev+w2n gas<=spendable a ev/\ evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yj last=Yj mid/\(exists v,r=Some(panSem.Return v)).
Proof.
intros Kind Cut M Fr Gap View Gas Budget Site Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YhAp a h u last f target r ev rec gas Kind Cut Mu Fr Gap View Gas Budget Site Run Flow)as[Done|(pay&Pay&R& [(v&post& -> &Exec&Tail)|(ex& -> &Exec)])].
- now left.
- destruct(YhAu gas pay _ h u post Gas Pay(proj1 Mu)R Exec)as(en&flag&mid&Reach&Data&Body&Frame&Started&Addr&Amount).
destruct(YhAw a u en ev rec gas Data View Budget)as(V&B).
destruct(classic(flag=ValWord(n2w 1)))as[->|Reject].
+right;pose proof(QFI.started_skip _ _ _(Started:Ya post(strlit "started")(n2w 1))Tail)as ->.
exists en,mid;exact(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj B(conj Body(conj Frame(ex_intro _ v eq_refl))))))))).
+left;destruct V as(((Stack&Obs) &_) &Len).
exact(Yh7w a en mid post last last ev rec flag gas v(path_mapped _ _ _ _ M Reach)Fr Gap Stack Amount Obs Len B Body Reject Frame(YI _ _ _ _ Exec Mu)Tail eq_refl).
- left;destruct(YhAv gas pay _ h u last ex Gas Pay(proj1 Mu)R Exec)as(en&mid&Reach&Data&Body&Frame&Amount).
destruct(YhAw a u en ev rec gas Data View Budget)as((((Stack&Obs) &_&Ga) &Len) &B).
change(Yr0 a(Yj last)ev rec);rewrite Frame.
exact(Yh8p a en mid ev rec ex gas(path_mapped _ _ _ _ M Reach)Ga Fr Gap Stack Amount Obs Len B Body).
Qed.
End Qbu7.
Module Qbu8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsw Qbtz Qbrs Qbrr QbWk Q7H QPb Qbsp QbYd QSu QDp Qbu3 Qbu5 Qbu7 Qas QyV Qq6 QjP QZ QT QU QbW Qan Qem Qao Qa51 Qbo Qfo QbE Qah QaE QFE QDc QRN Qml QaM QQ Qa9 Qac Qai QJ Qab Qaj QY QN QG Qa3 Qf3 Qay Qk4 QSE Qar Q3q QdA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhAy input ctxt s0 k sys lower h op ev rec kb t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->YdK s ev ->let body:=Yh f0 in evaluate(body,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YWr s t ev rec r \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex) /\ evaluate(before_mark Yb5 body,h)=(r,t)) \/exists u target a b c d gas en mid,caller_path Yb5 target u body h/\ FLOOKUP(locals u)(strlit "value")=Some(Yjv a b c d) /\ eval u YIw=Some(ValWord gas) /\ reached body h Ybl en/\Yx en=Yx u/\ YFC u en/\Ya en(strlit "gas")gas/\YmP s ev rec en/\ spendable en ev+w2n gas+100+Yaoa(Yjv a b c d)<=spendable s ev/\ evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yj t=Yj mid/\(exists v,r=Some(panSem.Return v)).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len body Run Flow.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target Yb5[]body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists YTQ;exact(proj1 call_cut)|exists YTR;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
assert(Split:(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark Yb5 body,h)=(r,t)) \/exists u last,caller_path Yb5 target u body h/\reached body h target u/\evaluate(target,u)=(r,last)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(Yhc _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- destruct(YEL _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;exists ex;auto|now right]. }
destruct Split as[Early|(u&last&Path&Site&Bind)];[right;now left|].
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YhAt s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb u target D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)as(a&b&c&d&gas&Val&Field&Budget).
pose proof(YhAc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb u target D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)as View.
destruct(YhAx s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia)Site Bind Flow)as[Done|(en&mid&Reach&Data&Addr&Amount&V&_&Gen&Frame&Ret)].
- left;destruct Flow as[(v& ->)|(ex& ->)].
+change(Yms s(Yj t)ev rec);rewrite Exit;exact Done.
+change(Yr0 s(Yj t)ev rec);rewrite Exit;exact Done.
- right;right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj(eq_trans Exit Frame)Ret))))))))))).
unfold spendable,Ybn,Yl;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End Loss.
End Qbu8.
Module Qbu9.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbtl Qbtm QyV QT Qb9 Qbo Qjy QfO Qa53.
Open Scope N_scope.
Definition YhAz f:=Yh9y f||YIQ f.
Lemma YhB0 f0: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->value_prefix(evm_free YeY)YhAz(after_access(before_mark Yb5(Yh f0)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Lemma YhB1 f:YhAz f=true ->f<>strlit "charge_gas" ->f<>strlit "charge_state_gas" ->YeY f=true.
Proof.
intros N Diff State;unfold YhAz in N;apply Bool.orb_true_iff in N as[N|N].
- apply List.existsb_exists in N as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try contradiction;vm_compute;reflexivity.
- unfold YIQ in N;apply Ym0 in N.
assert(C:List.forallb YeY YcNx=true)by(vm_compute;reflexivity).
exact(proj1(List.forallb_forall _ _)C f N).
Qed.
End Qbu9.
Module QbuA.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbsx Qbtl QfO Qaf Qaq QJ Qab QN.
Open Scope N_scope.
Section FaultPath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yj y=Yj x ->P x ->P y.
Context(root:prog 64)(start:state 64 F)(allow:mlstring->bool).
Hypothesis Normal:forall f,allow f=true ->Yh8P P root start f.
Hypothesis Fault:forall f,allow f=true ->forall site s args p ls rt t v,YN site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(Exception evm_tag v),t) ->P t.
Local Opaque evaluate Yi.
Lemma YhB2 p:value_straight allow p=true ->forall s t err,reached root start p s ->evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;cbn[value_straight];try discriminate 1.
- intros _ s t err R E;rewrite evaluate_eqn in E;discriminate E.
- destruct v;try discriminate 1.
intros _ s t err R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(is_valid_value _ _ _ _)in E;discriminate E.
- intros H s t err R E Ps;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run.
+injection E as -> ->;exact(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps).
+exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))E(Yh9w P Data root start allow Normal p1 A s u(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps)).
- intros H s t err R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ _ At E)|exact(IHp2 B _ _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate 1.
intros H s t err R E Ps;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
+destruct(negb _)in E;discriminate E.
+injection E as -> -> <-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;auto).
refine(Data u _ _ _);[reflexivity|];refine(Fault m H _ s l body ls rt u err _ R Ps Enter Run);split;reflexivity.
- intros Q st t err Reach E Ps;apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as -> -> <-;refine(Data z _ _ _);[reflexivity|];refine(Fault m0 A _ st l b ls rt z err _ Reach Ps Called Call);split;reflexivity. }
destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
refine(Data endst _ _ _);[reflexivity|];apply(IHp B _ _ _ R Tail).
refine(Data z _ _ _);[reflexivity|];refine(Normal m0 A _ st l b ls rt z _ _ Reach Ps Called Call);split;reflexivity.
Qed.
Hypothesis Code:code start=Yi.
Lemma YhB3(mark:prog 64->bool) (Stop:forall p,mark p=true ->evm_free YeY p=true)p:value_prefix mark allow p=true ->forall s t err,reached root start p s ->evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;intros Q st t err Reach E Ps;cbn[value_prefix]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[match type of Reach with reached _ _ ?q _=>exfalso;exact(Yj1(q,st) (YJ _ _ Code _ _ Reach) (Stop q Mark)_ _ E err eq_refl)end];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
refine(Data z _ _ _);[reflexivity|];exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail(Data st(set_var _ _ st)eq_refl Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:Left.
+injection E as -> ->;exact(YhB2 _ A _ _ _(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps).
+exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ Left))E(Yh9w P Data root start allow Normal p1 A st z(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as -> -> <-;refine(Data z _ _ _);[reflexivity|];refine(Fault m0 A _ st l b ls rt z err _ Reach Ps Called Call);split;reflexivity. }
destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
refine(Data endst _ _ _);[reflexivity|];apply(IHp B _ _ _ R Tail).
refine(Data z _ _ _);[reflexivity|];refine(Normal m0 A _ st l b ls rt z _ _ Reach Ps Called Call);split;reflexivity.
Qed.
End FaultPath.
End QbuA.
Module QbuB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc Qbsw QCi QbYZ Qbbr QzC QbWk Q7H QbcB QPb QI2 Qbst QbYd QSu QN5 QbYY Qbs5 Qbu9 QbuA Qbtl Qbtm Qxd Qas QyV QNz QZ QT QbW Qem Qaa Qao Qb9 Qbo QgY QaE QaU QVd QsY QbO1 QdH QAe QQ Qjy QfO Qac Q2k Q3F Qaf QJ Qaj QN Qa3 Qf3 Qa9M Qak Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhB4 h f0 ev rec err x u p:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yh9x s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->reached(before_mark Yb5(Yh f0))h p x ->evaluate(p,x)=(Some(Exception evm_tag err),u) ->value_prefix(evm_free YeY)YhAz p=true ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w u/\spendable u ev<=spendable x ev/\ (forall o,YmP o ev rec x ->YmP o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R&C);split.
- intros L Input;exact(YIa x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypj x0 z ev ->(Links ev x0/\Tables x0/\Ymq s x0 ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x0 z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x0 z ev msg Saved(YSg x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yys _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzU x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(I:=fun y=>Live ev rec a y/\spendable y ev<=spendable x ev/\ (forall o,YmP o ev rec x ->YmP o ev rec y)).
assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z).
{ intros y z E Dom Byte(Ly&Y&V);split.
- exact(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After E Dom Byte Ly).
- split;[|intros o View;exact(YIY o y z ev rec E(V o View))].
unfold spendable,Ybn,Yl;rewrite(f_equal fst E:memory z=memory y);exact Y. }
refine(YhB3 I _ _ _ YhAz _ _(proj1 M) (evm_free YeY) (fun _ A=>A)p Check x u err Visit Walk(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E;exact(Transfer y z(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros f Name site y args b ls rt z val Here At(Iy&Y&V)Enter Body.
unfold YhAz in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
2:{ assert(Ar:Qbc.arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At(conj Iy(conj Y V))Enter Body Logic.I). }
unfold Yh9y in Name;apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+pose proof Iy as(((_&Sx&_) &Px) &Bf&Ga).
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
split.
*split.
-- exact(YgQl s bs tx msg fence first ev rec a Fr Gap Cls(fun w=>Links ev w/\Tables w/\Ymq s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(Ywr _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*split.
2:{ intros o View;destruct(V o View)as((Bank&_) &Len).
split.
- split;[exact(YkT _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(Ywr _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(Yff6 _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(Yh8G ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdIZ _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
2:{ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz&Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yo;[lia|].
destruct Fr as(_&Room&_);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybn,Yl;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_&Obs) &_) &Len).
split;[|exact(YsK y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Iy))))))as Ev.
split.
*exact(setup_state_charge s bs tx msg fence first ev rec a Fr Gap Hand(fun w=>Links ev w/\Tables w/\Ymq s w ev msg)Move _ h site args M Here y b ls rt _ z At Iy Enter Body Good).
*split.
-- exact(N.le_trans _ _ _(Yh6S y z ev _ args b ls rt _ My Fr Ev(or_intror eq_refl)Enter Body Good)Y).
-- intros o View;destruct(V o View)as(Rj&Len);split.
++exact(YfxT _ h o ev rec site args M Fr Gap Here y b ls rt _ z At Rj Enter Body Good).
++refine(YsK y z ev Len _).
destruct Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 My)QVd.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K' &Fw).
unfold Yl;apply(YHG(set_locals ls(dec_clock y))z ev _ _ _(proj1 My)Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YJ _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbNh(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+destruct(classic(f=strlit "charge_state_gas"))as[->|OtherState].
*pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ Cy Enter QVd.charge_lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbOe(set_locals ls(dec_clock y))z _ Cy Body)D B Iy).
*exfalso;exact(Yj1(b,set_locals ls(dec_clock y))Cy(Ysy y f args b ls rt Cy Enter(YhB1 f Name Other OtherState))_ _ Body val eq_refl).
Qed.
End Loss.
End QbuB.
Module QbuC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtD Qbsv Qbsw Qbrs Q7H QPb Qbt0 QbYd QSu QDp QbuB Qbu9 Qbtm Qbts Qas QyV QjP QBj QT QbW Qem Qao Qbo QaG Qfo QbE QaE QsY Qml QaM QQ QfO Qff QJ Qab Qaj QN Qf3 Qa53 QSE Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhB5 start kb h op ev rec t err:let f0:=Yax op in let body:=Yh f0 in let pre:=before_mark Yb5 body in(op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yh9x s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->YdK s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->Yr0 s t ev rec.
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Len Run.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Start:YmP s ev rec h).
{ apply(YIY s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,YmP s ev rec z ->spendable z ev<=spendable h ev ->Yr0 s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yj h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y6n[]pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YEL _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yjp Yni(effect_function Yh8K 5)(YhAI f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh8N _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(Yh8r h t _ ev _(YhAJ f0 Kind)Mh Fr E Early eq_refl).
- destruct(Ykp _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
pose proof(YhAM s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
destruct(YhB4 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec err v last _ Mh Fr Gap Stack Before After Writers Site Body(YhB0 f0 Kind)V)as(_&J&Keep).
destruct(Yh8U _ _ _ _ _ Init)as(y&Eval&Same).
change(Yr0 s(Yj t)ev rec);rewrite Exit;apply(Final last).
+apply Keep;apply(YIY s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
assert(Check:Yjp Yni(effect_function Yh8K 5)(YhAI f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh8N _ h y s ev rec _ Check Mh Fr Gap Start Eval Logic.I).
+transitivity(spendable v ev);[exact J|].
change(spendable(Yj v)ev<=spendable h ev);rewrite<-Same.
exact(Yh8r h y _ ev _(YhAJ f0 Kind)Mh Fr E Eval Logic.I).
Qed.
End Loss.
End QbuC.
Module QbuD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsw QbWk Q7H QPb Qbsp QbYd QSu QDp Qbu8 Qbu3 QbuC Qbtu Qas QyV Qq6 QT QU QbW Qan Qem Qao Qa51 Qfo QbE Qah QaE Qml QaM QQ Qa9 Qac Qai QJ Qab Qaj QY QN QG Qf3 Qay Qk4 Qar Q3q QdA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhB6 input ctxt s0 k sys lower h op ev rec kb t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->YdK s ev ->let body:=Yh f0 in evaluate(body,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YWr s t ev rec r \/exists u target a b c d gas en mid,caller_path Yb5 target u body h/\ FLOOKUP(locals u)(strlit "value")=Some(Yjv a b c d) /\ eval u YIw=Some(ValWord gas) /\ reached body h Ybl en/\Yx en=Yx u/\ YFC u en/\Ya en(strlit "gas")gas/\YmP s ev rec en/\ spendable en ev+w2n gas+100+Yaoa(Yjv a b c d)<=spendable s ev/\ evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yj t=Yj mid/\(exists v,r=Some(panSem.Return v)).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len body Run Flow.
destruct(YhAy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb t r D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Run Flow)as[Done|[(ex& -> &Early)|Launch]].
- now left.
- left.
pose proof(YPQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(YhAU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
exact(YhB5 s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec t ex Op H Before After Buffer Arena Ms Fr Gap Stack Layout Init Seed Writers Len Early).
- now right.
Qed.
End Loss.
End QbuD.
Module QbuE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3q QbeE QbWk Q7H QPb Qbfw Qbg4 QbYd QSu QDp Qro Qcx Qas QyV QT QbW Qan Qao QaG Qfo QbE Qah QaE Qml QaM QQ Qa9 Qac Qai QJ Qab Qaj QY QN QG Qay Qk4 Qar QdA QbgA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhB7 input ctxt s0 k sys lower h op ev rec kb target u en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->let body:=Yh f0 in caller_path Yb5 target u body h ->reached body h Ybl en ->Yx en=Yx u ->YFC u en ->YBk en.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap body Path Site Data Addr.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Same).
refine(Y5E _ _ _ _ _ _ Exec Site Same(eq_trans Data(eq_sym Same))Addr _).
pose proof(YPQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
destruct(YgiU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op None ev rec kb D Sys Handler U P Time Floor Order Op H Exec Logic.I Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as(((((Pres&_) & ((Carry&_) &_) & (Ix&OrderPre&Marks) &Cells) &_) &_) &_).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y6C pre bs pl rows n bo arr tx log buf address msg fence first lo L(Carry L Rows) (proj1 Ix)OrderPre Marks)as(TablesPre&Journal).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(Y0k h pre u ev f0 target bs pl rows n bo arr tx log builder msg fence first _(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))Fr _ Path TablesPre Journal _).
- unfold f0;destruct Op as[->| ->];[now left|now right].
- change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack)).
- exact(Y1V s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target Cells Pres).
Qed.
End Loss.
End QbuE.
Module QbuF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbWk Q7H QPb QbYd QSu QDp Qbu8 Qbu3 QbuC Qbtu Qas QT QbW Qan Qem Qao Qfo QbE Qah QaE Qml QaM QQ Qa9 Qac Qai QJ Qab QY QN QG Qay Qar QbuD QbuE QbtL Qbta Qbtf QbtM Qbrr Qgv QbM QdA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhB8 input ctxt s0 k sys lower h op ev rec kb t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->YdK s ev ->let body:=Yh f0 in evaluate(body,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YWr s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len body Run Flow.
destruct(YhB6 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb t r D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Run Flow)as[Done|(u&target&a&b&c&d&gas&en&mid&Path&_&_&Hit&Data&Addr&Arg& (((StackEn&Obs) &_&Ga) &Align) &Credit&Body&Frame&v& ->)];[exact Done|].
pose proof(YhB7 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path Hit Data Addr)as Rows.
pose proof(reached_trans _ _ _ _ _ _ Handler Hit)as At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yh96 s en mid ev rec gas(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))Fr Gap Ga StackEn Obs Align Arg ltac:(lia)Body)as(u0&fin&value&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor0&Fits&Below&Gas&Bank&_&Transfer&Globals&Old&Seen&Al&Paid).
pose proof(Yh9b en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(Yxf _ _ _ _ Entry))as Bound.
pose proof(Yh99 input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn[snd]in Time.
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(Yms s(Yj t)ev rec);rewrite Frame,Same.
exact(Yh9l input ctxt s0 k s u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank(or_intror(conj Rows0(ex_intro _ lower(conj U(conj P EndTime)))))Seen Al Paid).
Qed.
End Loss.
End QbuF.
Module QbuG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdE QCi Qbdo QbdC QB3 Qbc4 QbeM QbdD QFG Q7H QbcB QPb Qbcq Qbfw QdA QFa QbcX Qbc3 QbYd QSu QDp Q4l Qas QZ QT QU QkX Qan Qao Qah QaE Qgo Qfs Q49 QQ Qa9 QYK Qac Qai Qaq QJ Qab QY QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbtk Qbfx.
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhB9 input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->YkN bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yl x ev 112=Yl s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Yct bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(Yghn h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yl;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(Y1V s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX YjF _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al&_&owns&R&Own)].
2:{ destruct(YgZM input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(YhO x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_&New&High).
exact High. }
assert(KeyArg:Yem en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
exact(Yh9s input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End QbuG.
Module QbuH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbbr Qbd2 QbWk Q7H QbcB QS9 QbdB QPb Qbd3 QFa QVX QI2 QbYd QbYe QSu QN5 Qas QZ QT QkX QbW Qao Qb9 Qbo QbE QaE Qbn Qqh QdH Qml QQ Qac QJ Qab Qaj QN QG QCI Qar Qa6 QB3 Qbcq Qfs QdZ QCi.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Import Qbc4 QXM QsY Qjy QBj Qff QbF8.
Definition YhBA f:=(YsJ f&&negb(YdB Yia f)) ||YfY4 f||bool_decide(f=strlit "extend_memory").
Definition YhBB:=before_mark account_mark(creation_body false).
Lemma YhBC:Yjp(fun _=>false)(effect_function YhBA 5)YhBB=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhBD(start h pre:S)r ev rec watch:code start=Yi ->reached QG.entry_call start(creation_body false)h ->mapped h ->Yj h=Yj s ->evaluate(YhBB,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YeR ev rec watch ->Ye9 ev rec watch ->cellP s ev rec watch(memory s watch) ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypj x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSg x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yys _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzU x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yys _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC6 s h H));split;auto|].
exact(YPZ s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(YgXr s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h pre _ _(fun _=>false)_ r YhBC _ Mh _ _ InitH Run Flow).
- intros f B;unfold YhBA in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+left;apply andb_true_iff in Core;exact(proj1 Core).
+right;left;unfold YfY4 in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B[W|Bad]Here x p ls rt v z Visit(I0&Rx)Enter Body Good;[|discriminate Bad].
assert(Name:f=strlit "extend_memory").
{ unfold YhBA in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
- unfold YfY4 in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
- now apply bool_decide_spec in R. }
subst f.
{ destruct(YgX account_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(Yrd s x z rec Rx);exact(Y6t start x z site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YY2 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6f _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGN start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
- intros q Bad;discriminate Bad.
Qed.
End Loss.
End QbuH.
Module QbuI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdE QCi Qbdo QbdC QB3 Qbc4 QbeM QbdD Q3q Q7H QbcB QPb Qbcq Qbfw QdA QFa Qbc3 QbYd QSu QDp Q4l Qas QT QbW Qan Qao QbE Qah QaE Qfs Q49 Qml QQ Qa9 Qai QJ Qab QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbtk Qbfx QaM Qaj Qa6 QbuG QbuH Qbcs QXM Q3q Qbcq Qbc4 QR3 Qbo QRA QCi Qbbr.
Definition YhBE:=DecCall(strlit "a")One(strlit "get_account")[YVv](YWH false).
Lemma YhBF {F} target(x:state 64 F)body h:caller_path account_mark target x body h ->prefix_target(fun p=>YjF p||account_mark p) []body=Some target ->YjF target=false ->caller_path account_mark(before_mark YjF target)x(before_mark YjF body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target YjF account_mark orb]in Test.
cbn[before_mark YjF];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target YjF account_mark orb]in Test.
destruct(_&&_)%bool in Test;[|discriminate].
cbn[before_mark YjF];eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(YjF(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhBG input ctxt s0 k sys h ev rec lower kb:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->YkN bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yae s ev ->YZ s ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->forall x p ls rt val z,caller_path account_mark YhBE x(creation_body false)h ->QJ.entry_call x(strlit "get_account")[YVv]p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec(ev+n2w 112)%w z/\(forall q,w2n rec<=w2n q ->memory z q=memory x q).
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack Buffer Arena Init x p ls rt val z Path Enter Run.
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YAD _ _ _ _ _ Path)as(y&Eval&Same).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YhBD s bs pl rows n bo arr tx log buf address msg fence first lo start h y None ev rec a(proj1 M0)(reached_trans _ _ _ _ _ _ Sys Handler)Mh E Eval Logic.I Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed)as(L&_).
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x Fr Gap Cls Before After(f_equal(@Yx _) (eq_sym Same))(f_equal(@memaddrs 64 _)(eq_sym Same))(f_equal(@be 64 _)(eq_sym Same))L)as Lx.
pose proof(YhBF _ _ _ _ Path eq_refl eq_refl)as Cut.
split.
- refine(proj1(Ygho s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Cls(before_mark YjF YhBE) [YVv]x p ls rt val z(conj eq_refl eq_refl)(cut_path_reaches _ _ _ _ _ Cut)Lx _ Enter Run)).
exact(proj2(proj2(proj2(proj1(proj1 Lx))))).
- refine(YhB9 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Cls(before_mark YjF YhBE) [YVv]x p ls rt val z(conj eq_refl eq_refl)(cut_path_reaches _ _ _ _ _ Cut)Lx _ Enter Run).
exact(proj2(proj2(proj2(proj1(proj1 Lx))))).
Qed.
End Loss.
End QbuI.
Module QbuJ.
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
Import QT QN QU QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo.
Local Opaque evaluate Yi.
Definition YhBH(second:bool):exp 64:=Op Add(panLang.Const(n2w 12000)::(if second then[Panop Mul[panLang.Const(n2w 6);Var Local(strlit "w")];Panop Mul[panLang.Const(n2w 2);Var Local(strlit "w")]]else[Panop Mul[panLang.Const(n2w 2);Var Local(strlit "w")]])).
Lemma YhBI {F}(s:state 64 F)second w v:Ya s(strlit "w")w ->w2n w<=576460752303423487 ->eval s(YhBH second)=Some v ->exists fee,v=ValWord fee/\12000<=w2n fee.
Proof.
intros W Limit E;destruct second;cbn[YhBH eval extra.OPT_MMAP]in E;rewrite W in E.
- change(Some(ValWord(n2w 12000+(n2w 6*w+(n2w 2*w+n2w 0)))%w)=Some v)in E.
injection E as<-;eexists;split;[reflexivity|].
rewrite(proj1 WORD_ADD_0);unfold word_add,word_mul;rewrite !w2n_n2w.
change(12000<=(12000+((6*w2n w)mod 18446744073709551616+(2*w2n w)mod 18446744073709551616)mod 18446744073709551616)mod 18446744073709551616).
rewrite !N.mod_small by lia;lia.
- change(Some(ValWord(n2w 12000+(n2w 2*w+n2w 0))%w)=Some v)in E.
injection E as<-;eexists;split;[reflexivity|].
rewrite(proj1 WORD_ADD_0);unfold word_add,word_mul;rewrite !w2n_n2w.
change(12000<=(12000+(2*w2n w)mod 18446744073709551616)mod 18446744073709551616).
rewrite !N.mod_small by lia;lia.
Qed.
End QbuJ.
Module QbuK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlk Qbw QfI Q86 QbuJ Qbsq Qa52 Qa2S QXE Qa54 QZ QT QU QfD Qao QaG Qet Q2a Q49 QaM QQ Qac Qaz QJ Qaj QY QN Qap Qa3 Qf3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YhBJ(p:prog 64):bool:=match p with|Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "extend_memory") |DecCall k _ _ _ _=>bool_decide(k=strlit "salt") |_=>false end.
Definition YhBK(early:bool):prog 64->bool:=if early then YhBJ else YjF.
Definition creation_charge second(tail:prog 64):=DecCall(strlit "cost")One(strlit "add_sat")[YhBH second;RField 0(YJc "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YJc "cost"])tail).
Lemma YhBL {F} early target(s site:state 64 F)ev second w tail:mapped s ->YH ev ->YF s ev ->Ya s(strlit "w")w ->w2n w<=576460752303423487 ->caller_path(YhBK early)target site(creation_charge second tail)s ->exists next,caller_path(YhBK early)target site tail next/\ reached(creation_charge second tail)s tail next/\YF next ev/\spendable next ev+12000<=spendable s ev.
Proof.
intros M Fr Act A Limit Path.
pose proof(proj1 M)as C.
unfold creation_charge in Path.
destruct(Yh89(YhBK early)target site s(strlit "cost")One(strlit "add_sat") [YhBH second;RField 0(YJc "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YJc "cost"])tail)ltac:(destruct early;reflexivity)Path)as(pc&ls&rt&val&mid& (vs&Args&D&_) &Call&More&Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(YtZ 1 _ Check _ _ _ _ D(set_locals ls(dec_clock s))_ _ C Call)as Frame.
unfold Yx in Frame;injection Frame as Mem Gl.
cbn[OPT_MMAP]in Args;destruct(eval s(YhBH second))as[v|]eqn:Base;[|discriminate Args].
destruct(YhBI s second w v A Limit Base)as(access& -> &Lower).
destruct(eval s(RField 0(YJc "x")))as[memory_cost|];[|discriminate Args];injection Args as<-.
assert(Found:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct(_&&_)%bool;[injection D as<- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct(YaL1 entry mid access val ltac:(unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity)Call)as(fee& -> &Bound)end.
set(entry:=set_var(strlit "cost") (ValWord fee) (set_locals(locals s)mid))in*.
destruct(Y3f _ _ _ _ _ _ More ltac:(destruct early;reflexivity))as(next&Charge&Rest).
destruct(YaC YE(panLang.Call(Some(None,None))(strlit "charge_gas")[YJc "cost"])entry)as(j&W).
destruct(YBE entry next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&V&Look&Pay&_& -> &_).
assert(Need:Ya entry(strlit "cost")fee)by(unfold Ya,entry;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[YJc eval extra.OPT_MMAP]in V;rewrite Need in V;injection V as<-.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
change(code entry)with(code mid)in Look;rewrite Cm,C,YaTE in Look;injection Look as<- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in*end.
split.
- destruct(Yaob _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(Yaoq debit paid ev before fee rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+12000<=spendable s ev).
apply N.le_trans with(spendable paid ev+w2n fee);[lia|].
rewrite(YfJs debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qa3.Ybn,Yl.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.
Definition YhBM second(tail:prog 64):=DecCall(strlit "w")One(strlit "words_of")[YJc "n"](creation_charge second tail).
Lemma YhBN {F} early target(s site:state 64 F)ev second tail:mapped s ->YH ev ->YF s ev ->caller_path(YhBK early)target site(YhBM second tail)s ->exists next,caller_path(YhBK early)target site tail next/\ reached(YhBM second tail)s tail next/\YF next ev/\spendable next ev+12000<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold YhBM in Path.
destruct(Yh89(YhBK early)target site s(strlit "w")One(strlit "words_of") [YJc "n"](creation_charge second tail)ltac:(destruct early;reflexivity)Path)as(pc&ls&rt&val&mid& (vs&Args&D&_) &Call&More&Visit).
rewrite(proj1 M)in D.
pose proof(YbTM(strlit "words_of")eq_refl _ _ _ _ D(set_locals ls(dec_clock s))mid _(proj1 M)Call)as Read.
assert(Fn:FLOOKUP Yi(strlit "words_of")=Some([(strlit "n",One)],(Yh guestFn_words_of,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn D)as(n& -> &Arg& ->).
destruct(YaL3(set_locals ls(dec_clock s))mid n val(proj1 M)Arg Call)as(w& -> &_&Limit).
set(a:=set_var(strlit "w")(ValWord w)(set_locals(locals s)mid))in*.
assert(W:Ya a(strlit "w")w)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(Yx a=Yx s)in Read.
assert(E:YF a ev)by(unfold YF;rewrite(f_equal snd Read:globals a=globals s);exact Act).
destruct(YhBL early target a site ev second w tail(path_mapped _ _ _ _ M Visit)Fr E W Limit More)as(next&Rest&Hit&On&Debit).
exists next;refine(conj Rest(conj(reached_trans _ _ _ _ _ _ Visit Hit)(conj On _))).
unfold spendable,Qa3.Ybn,Yl in Debit;rewrite(f_equal fst Read:memory a=memory s)in Debit;exact Debit.
Qed.
End QbuK.
Module QbuL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXM Qb1J QlD Q49 QaM QQ Qbd Qac QJ QN QR3 Qbcq Qbc5 Qbcr Qbc4 Qab Qbo.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import QbuK Qbsl Qbst QZ QT QDD Qao QaG QQ Qac Qab QN Qa3 Qf3 QY Qbc Qaj Qa5u Qbsu.
Definition YhBO f:=bool_decide(f=strlit "stack_pop") ||arithmetic_reader 5 f.
Lemma YhBP root(start:S)ev:mapped start ->YH ev ->forall f,YhBO f=true ->Yh7l(Yh8D ev)root start f.
Proof.
intros M Fr f B;apply orb_true_iff in B as[Eq|Ar].
- apply bool_decide_spec in Eq;subst f;exact(Yh8I root start ev(strlit "stack_pop")M Fr eq_refl).
- intros x args body ls rt z v(vs&Args&Look&_)At Body.
pose proof(proj1(path_mapped _ _ _ _ M At))as C;change(code x=Yi)in C;rewrite C in Look.
pose proof(Yb3 5 f Ar _ _ _ _ Look(set_locals ls(dec_clock x))z _ C Body)as Read.
change(Yx z=Yx x)in Read.
change(Yh8D ev x z);unfold Yh8D,YF,spendable,Qa3.Ybn,Yl.
rewrite(f_equal fst Read:memory z=memory x),(f_equal snd Read:globals z=globals x);intros;split;[assumption|reflexivity].
Qed.
Definition YhBQ(p:prog 64):bool:=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "words_of")|_=>false end.
Definition YhBR second:=match first_mark YhBQ(creation_body second)with Some p=>p|_=>panLang.Skip end.
Definition YhBS second:=match YhBR second with|DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Import Qbss QawU.
Definition before_price second:=before_mark(fun p=>YhBJ p||YhBQ p)(creation_body second).
Lemma YhBT second:first_mark(fun p=>YhBJ p||YhBQ p)(creation_body second)=Some(YhBR second) /\ YhBQ(YhBS second)=false/\YhBQ(YhBR second)=true/\ YhBR second=YhBM second(YhBS second).
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.
Theorem creation_charge_site(h u:S)second ev:mapped h ->YH ev ->caller_path YjF(YDm second)u(creation_body second)h ->YF h ev ->exists next,caller_path YjF(YDm second)u(YhBS second)next/\ caller_path YhBJ(YhBS second)next(creation_body second)h/\ reached(creation_body second)h(YhBS second)next/\YF next ev/\ spendable next ev+12000<=spendable h ev.
Proof.
intros M Fr P Pre;destruct(YhBT second)as(First&Different&Marked&Shape).
assert(Cut:prefix_target(fun p=>YjF p||YhBJ p) [] (creation_body second)=Some(YhBS second))by(destruct second;reflexivity).
destruct(YWk _ _ _ _ _ _ _ P Cut ltac:(destruct second;reflexivity))as(site&ToTail&Tail).
destruct(Yejb YhBJ YhBQ _ _ _ _ ToTail)as[L|(nd&x&_&To&Rest)].
{ pose proof(Yef0 _ _ _ _ _ L)as F;rewrite First in F;injection F as Eq;rewrite Eq in Marked;congruence. }
pose proof(Yef0 _ _ _ _ _ To)as F;rewrite First in F;injection F as<-.
pose proof(cut_path_reaches _ _ _ _ _ To)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx.
assert(Check:prefix_gas(fun p=>YhBJ p||YhBQ p)YhBO(creation_body second)=true)by(destruct second;vm_compute;reflexivity).
pose proof(Yh7n(Yh8D ev)(Yh8E ev)(Yh8F ev)_ _ _(YhBP(before_price second)h ev M Fr)_ _ _ _ _ To Check(reached_root _ h))as Seen.
change(Yh8D ev h x)in Seen;destruct(Seen Pre)as(Act&C).
rewrite Shape in Rest,R.
destruct(YhBN true _ x site ev second _ Mx Fr Act Rest)as(next&More&Visit&E&Debit).
assert(Here:caller_path(YhBK true)(YhBS second)next(YhBS second)next)by(apply at_mark;destruct second;reflexivity).
pose proof(Y07 _ _ _ _ _ _ More Here)as Eq;subst site.
exists next;refine(conj Tail(conj ToTail(conj(reached_trans _ _ _ _ _ _ R Visit)(conj E _)))).
exact(N.le_trans _ _ _ Debit C).
Qed.
End QbuL.
Module QbuM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Qbdp Qbc8 QgL Qbbr QFG Q7H QbcB QdA QbcX QDp Qbtk Qas QZ QT QU Qky Qd5 Qgz Qub QbW Qan Qaa Qao QaE Qgo Qa9 Qjh Qai QJ Qab QY Qnl QN QG Qa3 Qf3 Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhBU input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbU en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yj pre=Yj en ->Live ev rec a pre ->YJP en x ev ->reached YbU en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Yct bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in Yei pre post ev rec/\Yl post ev 32=Yl pre ev 32/\ spendable post ev=spendable pre ev.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YJP pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YJP;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(Ygcr s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ destruct Mode as[Mode|Mode].
- assert(KeyArg:Yem g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpS g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
exact(Yh9s input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Key:Ycj g bs tx msg fence first target).
{ refine(Yci en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yje en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia]. }
destruct(YgZM input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Run)as(_&Lz&High).
exact High. }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory post q=memory pre q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Frame))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
- intros q(See&_);apply Watch.
+destruct See as[(i&I& ->)|Hi];[rewrite Yo by lia|];lia.
+intros i I;apply YUR;[exact(Ydz6 ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->Yl post ev i=Yl pre ev i).
{ intros i I;apply Watch;[rewrite Yo by lia;lia|].
intros j J Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
split;[apply W;auto|unfold spendable,Ybn;rewrite !W by auto;reflexivity].
Qed.
End Loss.
End QbuM.
Module QbuN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import asm.
Import QbcC QFV QGM QZ QU QaN QaI Qam QaG QCS QQ QkN Qbd QJ Qab QN Qa3 Qf3 Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition YhBV:=Op asm.Sub[Var Local(strlit "gl");panLang.Shift ast.Lsr(Var Local(strlit "gl"))(panLang.Const(n2w 6))]:exp 64.
Definition YhBW:=panLang.Store(YfH(strlit "ev")64) (Op asm.Sub[Var Local(strlit "gl");Var Local(strlit "create_gas")]).
Definition YhBX:=Dec(strlit "gl")One(Ybb(strlit "ev")64) (Dec(strlit "create_gas")One YhBV(Seq YhBW YHi)).
Theorem YhBY(s t:S)ev r:mapped s ->YF s ev -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YhBX,s)=(r,t) ->exists u last gas,reached YhBX s YHi u/\gas_step s u ev/\Y1D s u/\ Ya u(strlit "create_gas")gas/\spendable u ev+w2n gas=spendable s ev/\ evaluate(YHi,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M Act F E.
unfold YhBX in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Ybb(strlit "ev")64))as[v|]eqn:A in E;[|destruct F as[(v0& ->)|(v0& ->)];discriminate E].
destruct(YTj _ _ _ A)as([gl] & ->).
pose proof(YmE _ _ _ _(YdJ s _ ev 64 Act)A)as Reg.
set(x:=set_var(strlit "gl")(ValWord gl)s).
set(gas:=(gl-word_lsr gl 6)%w).
assert(G:Ya x(strlit "gl")gl)by(unfold x,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(B:eval x YhBV=Some(ValWord gas)).
{ unfold YhBV;cbn[eval extra.OPT_MMAP];rewrite !G;reflexivity. }
destruct(bool_decide _)in E;[|destruct F as[(v0& ->)|(v0& ->)];discriminate E].
lazymatch type of E with context[evaluate(Dec _ _ _ _,?st)]=>change st with x in E end.
destruct(evaluate(Dec(strlit "create_gas")One YhBV(Seq YhBW YHi),x))as[o z]eqn:D in E;injection E as -> <-.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;rewrite B in D.
set(y:=set_var(strlit "create_gas")(ValWord gas)x).
destruct(bool_decide _)in D;[|destruct F as[(v0& ->)|(v0& ->)];discriminate D].
lazymatch type of D with context[evaluate(Seq _ _,?st)]=>change st with y in D end.
destruct(evaluate(Seq YhBW YHi,y))as[o last]eqn:R in D;injection D as -> <-.
destruct(seq_split _ _ _ _ _ R)as[(u&Store&Run)|(Ne&Store)].
2:{
unfold YhBW in Store;rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store.
destruct(eval y _)as[[[ptr]| |]|]in Store;try(destruct F as[(v0& ->)|(v0& ->)];discriminate Store).
destruct(eval y _)in Store;try(destruct F as[(v0& ->)|(v0& ->)];discriminate Store).
destruct(mem_stores _ _ _ _)in Store;[injection Store as Eq _;congruence|destruct F as[(v0& ->)|(v0& ->)];discriminate Store]. }
exists u,last,gas.
assert(Y:Ya y(strlit "create_gas")gas)by(unfold y,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(X:Ya y(strlit "gl")gl)by(unfold y,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact G]).
split.
- unfold YhBX;refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Store)).
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact A|repeat constructor]]|eapply dec_run;[exact B|repeat constructor]].
- split;[exact(gas_store y u ev(YfH(strlit "ev")64) (Op asm.Sub[Var Local(strlit "gl");Var Local(strlit "create_gas")])eq_refl Act Store)|].
split.
+intros name I;rewrite(proj1(Ybm _ _ _ _ Store)).
unfold y,x,set_var;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
+split;[unfold Ya;rewrite(proj1(Ybm _ _ _ _ Store));exact Y|].
split;[|exact(conj Run eq_refl)].
assert(V:eval y(Op asm.Sub[Var Local(strlit "gl");Var Local(strlit "create_gas")])=Some(ValWord(gl-gas)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite X,Y;reflexivity. }
destruct(YbQ _ _ _ _ _ _(YdJ y _ ev 64 Act)V Store)as(_&Balance&Keep).
unfold spendable,Ybn,Yl;rewrite Balance,Reg,Keep by(intro Bad;apply YdC in Bad;change(dimword 64)with 18446744073709551616 in*;lia).
assert(L:w2n gas<=w2n gl).
{ unfold gas;rewrite word_sub_w2n;[lia|apply WORD_LS;rewrite w2n_lsr;change(w2n gl/64<=w2n gl);apply N.div_le_upper_bound;lia]. }
rewrite word_sub_w2n by(now apply WORD_LS);unfold y,x;cbn[set_var set_locals memory];lia.
Qed.
End QbuN.
Module QbuO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcC QFV QUx QT QaG QCS QQ Qbd QJ Qab QN QGM QbuN Qbs5 Qao Qf3 QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition creation_fee ev(p:prog 64):=forall(s t:S)r,mapped s ->YH ev ->YF s ev -> (r=None \/ (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(p,s)=(r,t) ->spendable t ev<=spendable s ev.
Lemma creation_charge ev args:creation_fee ev(panLang.Call(Some(None,None))(strlit "charge_state_gas")args).
Proof.
intros s t r M Fr Act F E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
destruct(clock s=?0)eqn:Tick in E;[(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "charge_state_gas")args b ls rt).
{ exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:Body in E.
pose proof(Yh6S s z ev _ args b ls rt o M Fr Act(or_intror eq_refl)Entry Body)as Bound.
destruct o as[[| | | |v|tag ex|evt]|];try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E).
- destruct(negb _)in E;[(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)|];injection E as _<-;exact(Bound Logic.I).
- injection E as<- <-;apply Bound.
destruct F as[Bad|[(z0&Bad)|(ex0&Eq)]];[discriminate Bad|discriminate Bad|injection Eq as ->_;reflexivity].
Qed.
Lemma YhBZ ev k e:creation_fee ev(Assign Local k e).
Proof.
intros s t r M Fr Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
repeat match type of E with context[if ?b then _ else _]=>destruct b eqn:? in E;try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)end.
injection E as<- <-;reflexivity.
Qed.
Lemma YhBa ev c k e args:creation_fee ev(If c(Seq(Assign Local k e)(panLang.Call(Some(None,None))(strlit "charge_state_gas")args))panLang.Skip).
Proof.
intros s t r M Fr Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[[[w]| |]|]in E;try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E).
destruct(negb _)in E.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;reflexivity. }
destruct(seq_split _ _ _ _ _ E)as[(u&A&B)|(N&A)].
- assert(Au:YF u ev).
{ rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(eval s e)in A;[|discriminate A].
repeat match type of A with context[if ?b then _ else _]=>destruct b eqn:? in A;try discriminate A end.
injection A as<-;exact Act. }
exact(N.le_trans _ _ _(creation_charge ev args u t r(YI _ _ _ _ A M)Fr Au F B) (YhBZ ev k e s u None M Fr Act(or_introl eq_refl)A)).
- exact(YhBZ ev k e s t r M Fr Act F A).
Qed.
Definition creation_charge_site:=match YU5 with|Dec _ _ _(Seq q _) =>q|_=>panLang.Skip end.
Lemma YhBb ev:YgZ2 ev creation_charge_site/\creation_fee ev creation_charge_site.
Proof.
split.
- apply gas_if,YgZ6;[apply YgZ4;unfold YgYz;intros[H|H];discriminate H|apply YgZ3].
- apply YhBa.
Qed.
Theorem YhBc(s t:S)ev r:mapped s ->YH ev ->YF s ev -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YU5,s)=(r,t) -> (gas_step s t ev/\spendable t ev<=spendable s ev) \/exists u last gas,reached YU5 s YHi u/\gas_step s u ev/\Y1D s u/\ Ya u(strlit "create_gas")gas/\spendable u ev+w2n gas<=spendable s ev/\ evaluate(YHi,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M Fr Act F E.
change(evaluate(Dec(strlit "new_account_charged")One(panLang.Const(n2w 0)) (Seq creation_charge_site YhBX),s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)in E;[|destruct F as[(v0& ->)|(v0& ->)];discriminate E].
set(x:=set_var(strlit "new_account_charged")(ValWord(n2w 0))s).
lazymatch type of E with context[evaluate(Seq _ _,?st)]=>change st with x in E end.
destruct(evaluate(Seq creation_charge_site YhBX,x))as[o z]eqn:R in E;injection E as -> <-.
destruct(YhBb ev)as[Steps Debit].
destruct(seq_split _ _ _ _ _ R)as[(y&A&B)|(N&A)].
- destruct(Steps x y None M Act(or_introl eq_refl)A)as(Move&Loc).
pose proof(Debit x y None M Fr Act(or_introl eq_refl)A)as Bound.
assert(Ay:YF y ev)by(unfold YF;rewrite(proj1 Move);exact Act).
destruct(YhBY y z ev r(YI _ _ _ _ A M)Ay F B)as(u&last&gas&Visit&Tail&Names&Arg&Credit&Run&End).
right;exists u,last,gas.
split.
+refine(reached_trans _ _ _ _ _ _ _ Visit).
refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ A)).
eapply reached_child;[apply reached_root|eapply dec_run;reflexivity].
+split;[exact(YgZ1 x y u ev Move Tail)|].
split.
*intros k H;rewrite(Names k H),(Loc eq_refl k H);destruct H as[->| ->];reflexivity.
*refine(conj Arg(conj _(conj Run End)));rewrite Credit;exact Bound.
- left;exact(conj(proj1(Steps x z r M Act(or_intror F)A))(Debit x z r M Fr Act(or_intror F)A)).
Qed.
End QbuO.
Module QbuP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbcR QFV QW6 QGM Qbbt Q7H QFa Qas QZ QU Qaa Qao QaE QQ Qac QJ Qab QY QaQ QN Qa6 QbuO Qf3 Qa3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
  Definition creation_frame(post u:S)ev(rec:word 64):Prop:=forall q,w2n rec<=w2n q ->(forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w) ->memory u q=memory post q.
Theorem YhBd post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgYv s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o -> (Live ev rec(ev+n2w 112)%w last/\creation_frame post last ev rec/\spendable last ev<=spendable post ev) \/exists u stop gas,reached after_sender post YHi u/\Ya u(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w u/\creation_frame post u ev rec/\ (exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\ Ya u(strlit "create_gas")gas/\spendable u ev+w2n gas<=spendable post ev/\ evaluate(YHi,u)=(o,stop) /\Yj last=Yj stop.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Same:spendable v ev=spendable post ev).
{ destruct Fr as(_&End&_);change(w2n ev+280<=2965299200)in End.
unfold spendable,Ybn,Yl;rewrite !High by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(YhBc v final ev o(path_mapped _ _ _ _ M At)Fr(proj1(proj1 St))F Run)as[(Step&Bound)|(u&stop&gas&Site&Move&Loc&Arg&Bound&Tail&End)].
- left.
assert(StepLast:gas_step v last ev)by(change(gas_step v(Yj last)ev);rewrite Exit;exact Step).
destruct(YgYy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v last Fr Gap Before After StepLast L)as(Next&Keep&_).
split;[exact Next|split].
+intros q H Away;rewrite Keep by assumption;exact(High q H).
+change(spendable(Yj last)ev<=spendable post ev);rewrite Exit,<-Same;exact Bound.
- right;exists u,stop,gas.
destruct(YgYy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&Keep&Hold).
rewrite Same in Bound.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj _(conj Arg(conj Bound(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+intros q H Away;rewrite Keep by assumption;exact(High q H).
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QbuP.
Module QbuQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QCi QW6 QbaF QbuP QbcY Qbcg QbcZ QGM Qbbr Q7H QbcB Qbck QDp Qbcn Qas QZ QT QU Qky QbW Qan Qaa Qao QaE QQ Qa9 QYK Qac Qai QJ Qab Qaj QY QaQ QN QG Qa3 Qf3 Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhBe input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->forall w fin gas,reached after_sender post YHi w ->Ya w(strlit "contract_address")ca ->Live ev rec(ev+n2w 112)%w w ->creation_frame post w ev rec -> (exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) ->Ya w(strlit "create_gas")gas ->spendable w ev+w2n gas<=spendable post ev ->evaluate(YHi,w)=(o,fin) ->Yj last=Yj fin ->exists v final,reached after_sender post gc_t2 v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\creation_frame post v ev rec/\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ Ya v(strlit "create_gas")gas/\spendable v ev+w2n gas<=spendable post ev/\ evaluate(gc_t2,v)=(o,final) /\Yj last=Yj final.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow w fin gas At Key L Rec(owns&R&Own)ArgGas Budget Run Exit.
destruct(YgZP w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkL s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgZN input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&FirstKeep&Rest&Done).
destruct Held as(group&Group&Field).
assert(Path:reached after_sender post deploy_checks x)by exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first group).
set(Ok:=fun u:S=>C u/\Hold u/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yj b=Yj a ->Ok a ->Ok b).
{ intros a b E(I&H&Keep).
refine(conj(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhO a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj Lx(conj Group(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
assert(Result:Ok exit).
{ destruct(YgZx _ _ _ _ _ _(reached_root _ _) (proj1 Mx)KeyX Rest)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&RootRead&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWy m bs tx msg fence first ca(ex_intro _ group(conj Rm Field))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res group Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La&Ra&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Root))U P Time Floor Before After Fr Gap Cls Layout La RootRead)as(Held&Hb&Lb).
exact(Move b exit Eb(conj Lb(conj(Held group Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit v Done Result)as(Lv&Rv&HighV).
assert(High:forall q,w2n rec<=w2n q ->memory v q=memory w q)by exact(fun q Q=>eq_trans(HighV q Q)(FirstKeep q Q)).
exists v,final.
refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj Lv(conj _(conj(ex_intro _ group(conj Rv Field))(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- intros q Q Away;rewrite High by exact Q;exact(Rec q Q Away).
- unfold Ya,v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact ArgGas.
- destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
unfold spendable,Ybn,Yl;rewrite !High by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);exact Budget.
Qed.
End Loss.
End QbuQ.
Module QbuR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD Qbf8 QbsH Qbbt Qy3 QbI6 Qbsn Qbso QbtA QZ Qsu QbW Qao QaI Qb9 Qam QbDs QQ QfO QuO QN Qa3 Qf3 QbDx Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example collision_shape:nonce_tail true=Seq(Yvo 184 "create_gas")(Seq Yqy YKe).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeY Yqy=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhBf(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->Yl t ev 32=Yl s ev 32/\spendable t ev<=spendable s ev.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Yvo 184 "create_gas",s)=(None,u) /\ evaluate(Yqy,u)=(None,v) /\evaluate(YKe,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaE(Yvo 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE Yqy _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YGX(Yvo 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGX _ _ u t ex(proj1(YI _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YI _ _ _ _ A M)as Mu.
pose proof(Ygg2 s u ev rec Fr Gap St A)as X.
pose proof(YgXK ev rec Fr Gap u v Mu(proj1(proj1 X))B)as Y.
pose proof(YI _ _ _ _ B Mu)as Mv.
assert(Keep:forall i,i<>184 ->i<=192 ->Yl u ev i=Yl s ev i).
{ intros i Ne Small.
pose proof(proj1(proj1 St))as Ev.
pose proof A as E;unfold Yvo in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:Addr;try discriminate E.
destruct(eval s(Op asm.Add[Ybb(strlit "ev")184;Var Local(strlit "create_gas")]))as[w|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:Write in E;try discriminate E.
destruct(YBC[184] (YfH(strlit "ev")184) (Op asm.Add[Ybb(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr w eq_refl Ev Addr V)as(j&scalar& [<-|[]] & -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ Addr V A))).
intro Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
split.
- refine(eq_trans(Yff1 YKe v t ev rec 2 r reject_push_effect Mv Fr Gap(proj1(proj1 Y))C _)_).
+destruct Flow as[(val& ->)|(ex& ->)];[exact Logic.I|reflexivity].
+rewrite(Yh7s u v ev Mu Fr(proj1(proj1(proj1(proj1 X))))B);apply Keep;lia.
- assert(Push:spendable t ev=spendable v ev).
{ destruct Flow as[(val& ->)|(ex& ->)].
- exact(Yh7p v t ev rec val Mv Fr(proj1(proj1(proj1 Y)))C).
- exact(Yh8l v t ev rec ex Mv Fr(proj1(proj1(proj1 Y)))C). }
rewrite Push.
refine(N.le_trans _ _ _(Yh6s u v ev Mu Fr(proj1(proj1(proj1(proj1 X))))B)_).
unfold spendable,Ybn;rewrite !Keep by lia;reflexivity.
Qed.
End QbuR.
Module QbuS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFV QGM Qy3 QZ Qky QaN QaI Qam QaG QCS QQ Qbd QJ Qab QN Qa3 Qf3 Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Lemma YhBg(s t:S)ev r:mapped s ->YF s ev -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(gc_t2,s)=(r,t) ->exists hit u last,reached gc_t2 s(YOG hit)u/\gas_step s u ev/\Y1D s u/\ FLOOKUP(locals u)(strlit "create_gas")=FLOOKUP(locals s)(strlit "create_gas") /\ spendable u ev=spendable s ev/\ evaluate(YOG hit,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M A F E.
destruct(Ygfw _ _ _ F E)as[(Site&Done)|(Site&Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj eq_refl(conj eq_refl(conj Done eq_refl))))));repeat split;intros;reflexivity. }
set(slot:=match Yc4 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match Yc4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YOG false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YOG false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s(Seq store(YOG false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:YgZ2 ev store)by(apply YgZ5;vm_compute;reflexivity).
assert(L:Y1D s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u&Write&Tail)|(Bad&Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step&Loc).
exists false,u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(conj _(conj _(conj Tail eq_refl)))))).
+intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
+change(evaluate(panLang.Store(YfH(strlit "ev")72)(panLang.Const(n2w 0)),x)=(None,u))in Write.
rewrite(proj1(Ybm _ _ _ _ Write));unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(YbQ _ _ _ _ _ _(YdJ x _ ev 72 A) (eq_refl:eval x(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))Write)as(_&_&Keep).
unfold spendable,Ybn,Yl;rewrite !Keep by(intro Bad;apply YdC in Bad;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0& ->)|(v0& ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0& ->)|(v0& ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
End QbuS.
Module QbuT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLN QCT Qbf3 QFV QW6 QbuP QbuS QzY Qy3 Q7H QbgM QdA Qb3 QDp Qas QZ QT QU Qky QbW Qan QaF Qaa Qao QaE QQ Qa9 Qac Qai QJ Qab Qaj QY QaQ QN Qkl Qdf QG Qa3 Qf3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhBh(post last:S)ev rec ca o gas:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Yct bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\ creation_frame post en ev rec/\ Ya after(strlit "create_gas")gas/\spendable en ev+w2n gas<=spendable post ev/\ (exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YhBi(x z last:S)ls rt val addr ev rec ca o gas:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Yct bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists p final,reached after_sender post gc_t2 p/\Ya p(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w p/\creation_frame post p ev rec/\ (exists owns,Y7 p bs tx msg fence first owns/\owns ca 24) /\ Ya p(strlit "create_gas")gas/\spendable p ev+w2n gas<=spendable post ev/\ evaluate(gc_t2,p)=(o,final) /\Yj last=Yj final) ->YhBh post last ev rec ca o gas.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&final&At&CA&L&Frame& (owns&R&Own) &Gas&Budget&Run&End).
pose proof(Ygfu x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(YhBg p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&GLoc&Paid&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(Ygfx u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgYy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymo bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj _(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros q Q Away;exact(eq_trans(proj2(proj2(proj2 G))q Away)(Frame q Q Away)).
- unfold Ya;rewrite Names,GLoc;exact Gas.
- change(spendable(Yj en)ev+w2n gas<=spendable post ev);rewrite Init;change(spendable u ev+w2n gas<=spendable post ev);now rewrite Paid.
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
Definition YhBj(post last:S)ev rec ca o gas(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\creation_frame post u ev rec/\ Ya after(strlit "create_gas")gas/\spendable after ev+w2n gas<=spendable post ev/\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaB after ev rec/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ Yn9 u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Yct bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YhBk input ctxt s0 k sys lower kb ev rec(post last d:S)ca o gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YhBh post last ev rec ca o gas ->exists hit,YhBj post last ev rec ca o gas hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Frame&Gas&Budget&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(Ygj2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&KeyU&Lu& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(Ygj3 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfc u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros q Q Away;exact(eq_trans(Hi q Q)(Frame q Q Away)).
- split;[exact Gas|split].
+assert(W:forall q,w2n rec<=w2n q ->memory after q=memory en q).
{ destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Q;rewrite(f_equal memory E:memory after=memory t).
exact(eq_trans(High q ltac:(lia))(Hi q Q)). }
destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
unfold spendable,Ybn,Yl;rewrite !W by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);exact Budget.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yef t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(YeA t after ev rec Data St)|].
split.
*destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgV t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yl st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgL u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End QbuT.
Module QbuU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbf8 QbcR QW6 QbuP QbuQ QbuR QbuT Q7H QdA QDp Qas QZ QT QU Qd5 Qgz Qub Ql9 QbW Qan QaF Qaa Qao QaE QQ Qa9 Qac Qai QJ Qab QY QN QG Qf3 Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YRs(post last:S)ev rec:Prop:=YdO post last ev rec/\Yl last ev 32=Yl post ev 32/\ spendable last ev<=spendable post ev.
Lemma YhBl(post u:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->creation_frame post u ev rec ->Yei post u ev rec/\Yl u ev 32=Yl post ev 32.
Proof.
intros(_&Roof&_)Gap Keep.
assert(Top:w2n ev+280<=dimword 64)by(change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
split.
- intros q(Watch&_);apply Keep.
+destruct Watch as[(i&I& ->)|Hi];[rewrite Yo by lia|];lia.
+intros i I;apply YUR;[exact(Ydz6 ev rec q Gap Watch)|exact Top|cbn in I;lia].
- apply Keep;[rewrite Yo by lia;lia|].
intros i I Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
Qed.
Theorem YhBm post last ev rec ca o gas:mapped post ->YH ev ->w2n rec+104<=w2n ev -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhBj s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas true ->YRs post last ev rec.
Proof.
intros M Fr Gap Flow(u&after&stop&addr&_&Keep&_&Bound&_&_&St&Hi&_&_&_&_&Next&Run&End).
pose proof(path_mapped _ _ _ _ M Next)as Ma.
destruct(YhBf after stop ev rec o Ma Fr Gap St Flow Run)as(Len&Debit).
pose proof(proj1(Ygg3 after stop ev rec o Ma Fr Gap St Flow Run))as Bank.
destruct(YhBl post after ev rec Fr Gap(fun q Q Away=>eq_trans(Hi q Q)(Keep q Q Away)))as(Obs&Size).
change(YRs post(Yj last)ev rec);rewrite End.
split.
- split;[exact(proj1 Bank)|intros q W;exact(eq_trans(proj2 Bank q W)(Obs q W))].
- split;[exact(eq_trans Len Size)|change(spendable stop ev<=spendable post ev);lia].
Qed.
Theorem YhBn input ctxt s0 k sys lower kb ev rec(x z last d:S)ca o ls rt val addr:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Yct bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgYv s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->YRs post last ev rec \/exists gas,YhBj s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false.
Proof.
intros C Ent A Key post D start main Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Alive.
destruct(YhBd s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap Before After Flow Alive)as[(L&Keep&Bound)|(w&fin&gas&Site&CA&LiveW&Frame&Own&Arg&Bound&Run&End)].
- left;destruct(YhBl post last ev rec Fr Gap Keep)as(Obs&Size).
exact(conj(conj(proj1(proj2(proj1(proj1 L))))Obs)(conj Size Bound)).
- pose proof(YhBe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb post last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Dispatch Body)U P Time Floor Order Before After Layout M Fr Gap St Al Flow w fin gas Site CA LiveW Frame Own Arg Bound Run End)as Account.
pose proof(YhBi s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls rt val addr ev rec ca o gas C Ent A Key M Fr Gap Before After Flow Account)as Entry.
destruct(YhBk s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec post last d ca o gas D Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Entry)as[[]Case].
+left;exact(YhBm post last ev rec ca o gas M Fr Gap Flow Case).
+right;exists gas;exact Case.
Qed.
End Loss.
End QbuU.
Module QbuV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgL QbfG QbfK QwQ QJn QbfC Qyp QbfB QbfW QbgP Qb3 QbfY QDp Qez Qas QZ QT QU Qan QaF QEJ Qzm QaE QQ Qa9 Qac Qai QJ QaV Qab QY QN Qat Qdf QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
  Theorem YhBo input ctxt s0 k d kb(entry result:S)m ca o lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_start_child)entry ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped entry ->Tables entry ->Key entry ca ->Ya entry(strlit "cm")m ->Ya entry(strlit "kind")(n2w 2) ->Yl entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->Yq7 o ->evaluate(Yh guestFn_start_child,entry)=(o,result) ->exists z last,Yj result=Yj last/\Y9N entry z/\Y1g entry z/\ (forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\ Tables z/\Key z ca/\Ycb entry z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory entry a) /\ reached(Yh guestFn_start_child)entry YVg z/\evaluate(YVg,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(Ygh2 entry result m ca o(proj1 M)Cm Kind Cell Flow EntryRun)as(z&last&Loc& (a&b&c&mid&e&f&A& (Del&_&rv&Done) &B& (MarkSite&AddrC&markval&Mark) &E& (VisitE&Arg&ret&Run) &F) &Guard&Tail&Exit).
destruct(YNT bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta&Ka).
destruct(YggW input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv D Site(reached_trans _ _ _ _ _ _ Route Del)Eq Layout(path_mapped _ _ _ _ M Del)Ta Ka SK Before After Done)as(Tb&Kb&Step&HighB&MsgB).
destruct(YNT bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc0).
pose proof(path_mapped _ _ _ _ M MarkSite)as Mc.
destruct(YUF c mid bs pl rows n bo arr tx log builder msg fence first ca markval Mc Tc AddrC Kc0 Mark)as(Tv&KeepV&HiV&WordsV).
pose proof(Yci c mid bs tx msg fence first ca KeepV Kc0)as Kv.
destruct(YNT bs pl rows n bo arr tx log buf msg fence first mid e ca E Tv Kv)as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Route VisitE)as At.
pose proof(path_mapped _ _ _ _ M VisitE)as Me.
assert(Keys:Y1g entry e).
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals mid), (YggK c mid guestFn_mark_account_created markval(proj1 Mc) (or_intror(or_introl eq_refl))Mark k0 Mem), (f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals entry).
exact(YggK a b guestFn_destroy_storage rv(proj1(path_mapped _ _ _ _ M Del)) (or_introl eq_refl)Done k0 Mem). }
assert(Pass:Ycb entry e bs tx msg fence first).
{ intros X H;exact(Ya4 mid e _ _ _ _ _ E X(KeepV X(Ya4 b c _ _ _ _ _ B X(proj1(proj2 Step X(Ya4 entry a _ _ _ _ _ A X H)))))). }
assert(High:forall q,scratchStart<=w2n q ->memory e q=memory entry q).
{ intros q H;rewrite(f_equal memory E:memory e=memory mid),HiV,(f_equal memory B:memory c=memory b),HighB,(f_equal memory A:memory a=memory entry);auto. }
assert(Msg:forall q,YC msg 176 q ->memory e q=memory entry q).
{ intros q H;rewrite(f_equal memory E:memory e=memory mid),WordsV,(f_equal memory B:memory c=memory b),MsgB,(f_equal memory A:memory a=memory entry);auto. }
pose proof(YaP _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(YggV input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret D(reached_trans _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))as(en&fin&v&Visit&Addr& (R&Ix&Order&Links) &Kc&Own&Message&Scratch&Body&End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(heap&old&fresh&warm&_&_&_&_&_&_&_&_&BlockKey&_).
destruct(Yk1 input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite BlockKey in BG;injection BG as<-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
destruct(YggP en fin bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)as(New&Idx&Fields&All&Keep&Hi&Words).
pose proof(eq_trans F End)as Final.
destruct(YNT bs pl rows n bo arr tx log buf msg fence first fin z ca Final(conj New(conj Idx(conj Fields All))) (Yci en fin _ _ _ _ _ _ Keep Kc))as(Tz&Kz).
exists z,last;split;[exact Exit|split;[exact Loc|]].
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Keys;[exact Ptr|cbn[frame_keys List.map List.In];auto 8]).
split.
{ intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(YggK en fin guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ Me Visit)) (or_intror(or_intror eq_refl))Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch m Gm)q Low Above);exact(High q Low). }
refine(conj Tz(conj Kz(conj _(conj _(conj Guard Tail))))).
- intros X H;exact(Ya4 fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros q In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption||reflexivity.
Qed.
End Entry.
End QbuV.
Module QbuW.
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
Import QS8 QbtJ Qyp QKp Qy3 Qu7 Qk9 Qql QZ QT QU QQ Qax Qbd Qac QJ Qab QY QN Qn2.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Theorem YhBp(s t:S)sp fp ca sender r gas:mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya s(strlit "contract_address")ca ->Ya s(strlit "sender_address")sender ->Ya s(strlit "create_gas")gas ->Yq7 r ->evaluate(nonce_tail false,s)=(r,t) ->exists x z,reached(nonce_tail false)s Y7C x/\Yj x=Yj s/\ Ya x(strlit "contract_address")ca/\Ya x(strlit "sender_address")sender/\ Ya x(strlit "child_mark")sp/\Ya x(strlit "child_mem_mark")fp/\ Ya x(strlit "create_gas")gas/\evaluate(Y7C,x)=(r,z) /\Yj t=Yj z.
Proof.
intros M Sp Fp Ca Sender Gas Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(YggD s t(strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr")_ _(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Run)as(a&u&last&At&Read& -> &Body&End).
rewrite Sp in Read;injection Read as<-.
destruct(YggD _ last(strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr")_ _(proj1(path_mapped _ _ _ _ M At))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Body)as(b&x&z&Next&Get& -> &Tail&Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as<-.
eexists;exists z;split;[exact(reached_trans _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]]].
all:unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Lemma YhBq {F}(s:state 64 F)vs ls rt gas:Ya s(strlit "create_gas")gas ->extra.OPT_MMAP(eval s)YggB=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock s))(strlit "gas")gas.
Proof.
intros Arg Args Look.
cbn[YggB extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem YhBr(x z:S)ev sp fp ca sender r forwarded:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->Ya x(strlit "create_gas")forwarded ->Yq7 r ->evaluate(Y7C,x)=(r,z) ->exists m site last bank,reached Y7C x YWV site/\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ memaddrs x m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\ globals site=globals x|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 16=panSem.Word sender/\Yl site m 32=panSem.Word ca/\ Yl site m 152=Yl x ev 168/\Yl site m 160=Yl x ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\ Yl site m 40=panSem.Word forwarded/\Yl site m 48=panSem.Word bank/\ evaluate(YWV,site)=(r,last) /\Yj z=Yj last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Arg Flow Run.
destruct(YggA x z _ _(strlit "child_message")YggB YWV r(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)as(b&ls&rt&t&val&last&Entry&Body&Shape&Ty&Tail&End).
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKJ(dec_clock x)vs b ls rt Fn)as(-> &gas&bank&Typed).
destruct(Yggd x vs ls rt sender ca Args Fn Sender Ca)as(Caller&To).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yd3j en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)as(m& -> &Valid&Low&High&A&B).
pose proof(YhBq x vs ls rt forwarded Arg Args Fn)as Input.
pose proof(proj1(proj2 Typed))as Value.
fold en in Input;unfold Ya in Input,Value;rewrite Input in Value;injection Value as<-.
destruct(Yh92 en t fp sp forwarded bank(ValWord m) (proj1 M)Sp Fp Ord Typed Body)as(m' & [= <-] &Debit&Bank).
destruct(YgLk en t fp sp forwarded bank sender ca(ValWord m) (proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] &From&Dest).
destruct(YSt en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] &_&_&Globals).
destruct(YX6 en t fp sp forwarded bank(ValWord m) (proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last,bank.
split;[exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Debit(conj Bank(conj Tail End)))))))))))).
intros a H;apply Outside;unfold Yye;lia.
Qed.
End QbuW.
Module QbuX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QW6 QbuU Qyp QbuW QbuT Qy3 Q7H QdA Qas QZ QU Qgz QbW Qaa Qao QQ Qac QJ Qab QY QaQ QN Qkl Qdf Qa3 Qf3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhBs post last ev rec ca o gas:mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yq7 o ->YhBj s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->exists a site final m sp fp sender bank,reached after_sender post(nonce_tail false)a/\ reached(nonce_tail false)a YWV site/\evaluate(YWV,site)=(o,final) /\ Yj last=Yj final/\YaB a ev rec/\ Ybu a bs pl rows n bo arr tx log builder msg fence first/\ Yct bs tx msg fence first a sender/\ (exists owns,Y7 a bs tx msg fence first owns/\owns ca 24) /\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ globals site=globals a|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 16=panSem.Word sender/\Yl site m 32=panSem.Word ca/\ Yl site m 152=Yl a ev 168/\Yl site m 160=Yl a ev 176/\ (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) /\ Yl site m 40=panSem.Word gas/\Yl site m 48=panSem.Word bank/\ Yei post site ev rec/\Yl site ev 32=Yl post ev 32/\ spendable site ev+w2n gas<=spendable post ev.
Proof.
intros M Fr Gap Flow(u&a&stop&sender&_&Keep&Arg&Bound&Held&Tables&Stack&Hi&_&Ca&Sender&Key&Path&Run&Result).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Yfq a ev rec Stack)as(ptr&Ptr&_&Cap).
rewrite Sp in Ptr;injection Ptr as<-.
destruct(YhBp a stop sp fp ca sender o gas Ma Sp Fp Ca Sender Arg Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Gx&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YhBr x z ev sp fp ca sender o gas Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Gx Flow Body)as(m&site&final&bank&Visit&Cm&Cs&Ms&Fs&_&Fits&Room&Gl&From&To&A&B&Outside&Gas&Bank&Tail&Exit).
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
exists a,site,final,m,sp,fp,sender,bank.
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact Tail|]]].
split;[exact(eq_trans Result(eq_trans End Exit))|].
refine(conj Stack(conj Tables(conj Key(conj Held(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Fits(conj Room(conj Cap(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Gas(conj Bank _))).
destruct(YhBl post site ev rec Fr Gap(fun q Q Away=>eq_trans(Outside q(or_intror(N.le_trans _ _ _ Cap Q)))(eq_trans(Hi q Q)(Keep q Q Away))))as(Obs&Size).
split;[exact Obs|split;[exact Size|]].
unfold spendable,Ybn,Yl;rewrite !Outside by(right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);exact Bound.
Qed.
End Loss.
End QbuX.
Module QbuY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QW6 QbuU Qyp QbuW QbuT Qy3 Q7H QdA Qas QZ QU Qgz QbW Qao QQ Qac QJ Qab QY QaQ QN Qdf Qa3 Qf3 QbuX QbfP QT Qhh.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhBt post last ev rec ca o gas:mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yq7 o ->YhBj s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->exists a site final m sp fp sender bank r,reached after_sender post(nonce_tail false)a/\ reached(nonce_tail false)a(Yh guestFn_start_child)site/\ evaluate(Yh guestFn_start_child,site)=(r,final) /\ ((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\ Ya site(strlit "kind")(n2w 2) /\YiW site YfT/\ Ya site(strlit "out_start")(n2w 0) /\Ya site(strlit "out_size")(n2w 0) /\ Yj last=Yj final/\YaB a ev rec/\ Ybu a bs pl rows n bo arr tx log builder msg fence first/\ Yct bs tx msg fence first a sender/\ (exists owns,Y7 a bs tx msg fence first owns/\owns ca 24) /\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ globals site=globals a|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 16=panSem.Word sender/\Yl site m 32=panSem.Word ca/\ Yl site m 152=Yl a ev 168/\Yl site m 160=Yl a ev 176/\ (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) /\ Yl site m 40=panSem.Word gas/\Yl site m 48=panSem.Word bank/\ Yei post site ev rec/\Yl site ev 32=Yl post ev 32/\ spendable site ev+w2n gas<=spendable post ev.
Proof.
intros M Fr Gap Flow Nonce.
destruct(YhBs s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas M Fr Gap Flow Nonce)as(a&caller&stop&m&sp&fp&sender&bank&Path&Next&Run&Exit&St&Tables&Key&Held&Cm&Ca&Ms&Fs&Low&Fits&Room&Cap&G&From&To&A&B&Outside&Gas&Bank&Obs&Len&Budget).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Mc.
destruct(Yggg caller stop m sp fp ca o(proj1 Mc)Cm Ms Fs Ca Flow Run)as(site&final&r&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Body&End&Result).
exists a,site,final,m,sp,fp,sender,bank,r.
refine(conj Path(conj(reached_trans _ _ _ _ _ _ Next At)(conj Body(conj Result(conj Kind(conj Scalar(conj Start(conj Size _)))))))).
refine(conj(eq_trans Exit End)(conj St(conj Tables(conj Key(conj Held _))))).
refine(conj Msg(conj Contract(conj Mark(conj Mem(conj Low(conj Fits(conj Room(conj Cap _)))))))).
rewrite(f_equal globals Eq:globals site=globals caller).
unfold Yei,spendable,Ybn,Yl;rewrite(f_equal memory Eq:memory site=memory caller).
exact(conj G(conj From(conj To(conj A(conj B(conj Outside(conj Gas(conj Bank(conj Obs(conj Len Budget)))))))))).
Qed.
End Loss.
End QbuY.
Module QbuZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QW6 QgL QbfD QbuV Qyp QbuT QbuY QHA QzY Qbrs QdA QDp Qas QZ Qhh QU Qgz Qan Qem QaF Qaa QbK Qao Qbj QEJ QaG QaE QQ Qa9 Qac Qai QzQ QJ Qab QY Qnl QN Qdf QG Qa3 Qf3 Qba Qb3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem YhBu input ctxt s0 k d kb post last ev rec ca o gas lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YdK post ev ->aligned 3 ca ->w2n msg+176<=w2n ca ->Yq7 o ->YhBj s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false -> (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yr0 post last ev rec) \/exists z final m bank rv sender sp,o=Some(panSem.Return(ValWord(n2w 1))) /\ reached Yz d Yfi z/\evaluate(Yfi,z)=(Some(panSem.Return rv),final) /\ Yj last=Yj final/\Tables z/\Key z ca/\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiW z(strlit "csnap"::YfT) /\ Ya z(strlit "child_mark")sp/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\Yl z m 32=panSem.Word ca/\ Yl z m 16=panSem.Word sender/\Yct bs tx msg fence first z sender/\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ scratchStart<=w2n m/\w2n m+176<=w2n rec/\ Yl z m 40=panSem.Word gas/\Yl z m 48=panSem.Word bank/\ YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ empty_word z/\Yei post z ev rec/\YdK z ev/\ spendable z ev+w2n gas<=spendable post ev.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce.
destruct(YhBt s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas M Fr Gap Flow Nonce)as(a&entry&result&m&sp&fp&sender&bank&r&Path&Next&Run&Outcome&Kind&Scalars&Start&Size&Back&St&T&KeyA&Held&Cm&Ca&Ms&Fs&Low&Fits&Room&Cap&Gl&From&To&A&B&Outside&Gas&Bank&Obs&Length&Budget).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as At.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Yggi a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:Ycb a entry bs tx msg fence first).
{ intros owns R.
refine(Yje a entry bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(Yci a entry bs tx msg fence first ca Pass(conj Al(conj CaLow Held)))as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:Yq7 r)by(destruct Outcome as[(_&Ret)|(ex& -> & ->)];[now left|right;exists ex;reflexivity]).
pose proof(reached_trans _ _ _ _ _ _ Route At)as Dispatch.
destruct(YhBo s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb entry result m ca r lower D Site Dispatch U P Time Floor Eq Layout SK Before After Me Te K Cm Kind To Ptr Rflow Run)as(z&final&Exit&Loc&Keys&Hi&Tz&Kz&Hold&Words&Guard&Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->Yl z ev i=Yl entry ev i)by(intros;apply High;rewrite Yo by lia;lia).
pose proof(proj1 St)as(Ev&Cur& (w&Empty) &_).
assert(Active:YF z ev)by(unfold YF;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:empty_word z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:Yei post z ev rec).
{ intros q I;rewrite High;[exact(Obs q I)|].
destruct I as([(i&Small& ->)|Big] &_);[rewrite Yo by lia|];lia. }
assert(Le:YdK z ev)by(exact(YsK post z ev Len(eq_trans(Fields 32 ltac:(lia))Length))).
assert(Paid:spendable z ev+w2n gas<=spendable post ev)by(unfold spendable,Ybn;rewrite !Fields by lia;exact Budget).
destruct(YggJ entry z final m r(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Rflow Tail)as[(ex&Err&Same)|(rv&dep&Ret&Cell&Depth&Open&Body)].
- left;exists ex.
destruct Outcome as[(_&val&V)|(_&_&V)];[rewrite Err in V;discriminate V|].
split;[now rewrite<-V|].
change(Yr0 post(Yj last)ev rec);rewrite Back,Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le(N.le_trans _ _ _(N.le_add_r _ _)Paid)))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One&_)|(ex&Err&V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(reached_trans _ _ _ _ _ _ Dispatch(reached_trans _ _ _ _ _ _ Guard Open))(conj Body(conj(eq_trans Back Exit)(conj Tz(conj Kz _)))))).
destruct Loc as(Snap&Names).
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w0&H);exists w0;unfold Ya;rewrite Names by auto;exact H. }
split;[unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfT List.map List.In];auto 8);exact Start|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfT List.map List.In];auto 8);exact Size|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfT List.map List.In];auto 8);exact Ca|].
split;[unfold Yl;rewrite High;[exact To|rewrite Yo by lia;lia]|].
split;[unfold Yl;rewrite High;[exact From|rewrite Yo by lia;lia]|].
split.
{ refine(YgL entry z bs tx msg fence first sender Hold _).
exact(YgL a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold Yl;rewrite High;[exact Gas|rewrite Yo by lia;lia]|].
split;[unfold Yl;rewrite High;[exact Bank|rewrite Yo by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End QbuZ.
Module Qbua.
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
Import QZ QT QU Qcl Qc5 Qaa QaiZ QbK Qao QQ QXQ QgM Qp2 Qm4 Qju Qk6 QN Qa3 Qf3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhBv(s opened entry:S)m ca ev rec child cr gas bank:mapped s ->YZ s ->empty_word s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yl s m 32=panSem.Word ca ->Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) -> (forall a,~YKi cr a ->memory entry a=memory opened a) ->Yl s m 40=panSem.Word gas ->Yl s m 48=panSem.Word bank ->Yl entry child 32=panSem.Word(n2w 0) /\spendable entry child=w2n gas.
Proof.
intros M A Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep Gas Bank.
pose proof A as(hp&fp&sp& (Hp&Fp&Sp) &Ord).
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaI s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:Yq6 s)by(exists rec;exact Prev).
pose proof(YHC s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)Open)as CodeRoom.
destruct(YdZW s opened ev(n2w 2)m _ M A Ev Cont Kind Msg Open)as(ch& [= <-] &_&Fc&Zero&_).
destruct(YaxD s opened ev(n2w 2)m fp m _ gas bank _ M Ev Cont Kind Msg Fp Ptr Low(N.le_refl _)Room(Ybt s m 120)CodeRoom Gas Bank Open)as(ch&_& [= <-] &_&Cut&_&Charge&_).
destruct(YazG s opened ev(n2w 2)m fp m _ gas bank _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)CodeRoom Gas Bank Open)as(ch& [= <-] &_&_&_&Spill).
pose proof(YH2 s opened _ M A Open Logic.I)as Post.
destruct(YVO s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)CodeRoom Open Post)as(cc&rc& [= <-] &_&Cur&Bottom&Gap&_).
rewrite G,Cur in C;injection C as<-.
assert(Fields:forall i,i<280 ->Yl entry child i=Yl opened child i).
{ intros i I;apply Keep;intros(j&Small&Eq);apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
split;[rewrite Fields by lia;exact Zero|].
unfold spendable,Ybn;rewrite !Fields by lia;rewrite Charge,Spill;change(w2n gas+0=w2n gas);lia.
Qed.
End Qbua.
Module Qbub.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbrr QZ QdZ Qgz Qem Qc5 Qaa Qao QaG Qm3 Qaj QN Qa3 Qf3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhBw(s en head last fin:S)ev rec m c r kind:YH ev ->w2n rec+104<=w2n ev ->w2n m+176<=w2n rec ->YH c ->w2n r+104<=w2n c ->w2n c+280<=w2n m ->kind<>n2w 0 ->Yjk head r ev rec kind m ->Yl head c 32=panSem.Word(n2w 0) -> (forall a,w2n m<=w2n a ->memory head a=memory en a) ->Yx fin=Yx last ->Yei s en ev rec ->YdK en ev ->spendable en ev+spendable head c+2<=spendable s ev -> (YF last c/\FLOOKUP(globals last)(strlit "cur_cont")=Some(ValWord r) /\ spendable last c<=spendable head c/\ (forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c<=w2n a) ->Yg3r c a ->Ye9 c r a ->memory last a=memory head a)) ->Yms s fin ev rec.
Proof.
intros Fr Gap Below Fc Sep EndC Kind Link Zero High End Obs Len Credit(Al&Cl&Paid&Protect).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(Ext:forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c+280<=w2n a \/a=(c+n2w 32)%w) ->a<>(r+n2w 32)%w ->memory fin a=memory head a).
{ intros a A Place Apart;rewrite(f_equal fst End:memory fin=memory last).
apply Protect;[exact A| | |].
- destruct Place as[L|[H| ->]];[auto|right;lia|right;rewrite Yo by lia;lia].
- destruct Place as[L|[H|Eq]];[left;left;left;lia|left;left;auto|right;exists 32;auto].
- split;[|exact Apart].
intros i I Eq;assert(B:i<280/\i<>32)by(cbn in I;intuition lia).
destruct Place as[L|[H| ->]].
+rewrite Eq,Yo in L by lia;lia.
+rewrite Eq,Yo in H by lia;lia.
+apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
assert(Above:forall a,w2n m<=w2n a ->memory fin a=memory en a).
{ intros a B;rewrite Ext;[apply High;exact B|lia|right;left;lia|intros ->;rewrite Yo in B by lia;lia]. }
assert(Fields:forall i,i<280 ->Yl fin ev i=Yl en ev i).
{ intros i I;apply Above;rewrite Yo by lia;lia. }
split.
- intros a H;rewrite Above;[exact(Obs a H)|].
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Yo by lia;lia|lia].
- split;[apply(YsK en fin ev Len);exact(Fields 32 ltac:(lia))|].
right;exists c,r,kind,m.
unfold YF;rewrite(f_equal snd End:globals fin=globals last).
split;[exact Al|split;[exact Cl|split;[exact Fc|split;[exact Sep|split;[lia|split;[exact Kind|]]]]]].
split.
+assert(K:forall i,i<104 ->i<>32 ->Yl fin r i=Yl head r i).
{ intros i I Ne;apply Ext;[rewrite Yo by lia;lia|left;rewrite Yo by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
unfold Yjk;rewrite !K by lia;rewrite Ext;[exact Link|lia|left;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia].
+split.
*apply YdGp;unfold Yl;rewrite Ext;[exact Zero|rewrite Yo by lia;lia|auto|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
*assert(Parent:spendable fin ev=spendable en ev)by(unfold spendable,Ybn;rewrite !Fields by lia;reflexivity).
assert(Same:spendable fin c=spendable last c)by(unfold spendable,Ybn,Yl;rewrite(f_equal fst End:memory fin=memory last);reflexivity).
lia.
Qed.
End Qbub.
Module Qbuc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QW6 QgL QbuZ QwQ QHh Qyp QbuT Qbff Qbua QHj Qbfe QzY Qbrs Qbrr Qbub QbtZ QbgP Qbg6 QdA Qb3 QDp Qez Qas QZ Qgz Qan Qem QaF Qaa QbK Qao Qbj Qah QaE QbJ QQ Qa9 Qac Qai QJ QaV Qab Qaj QY QN Qdf QG Qf3 Qba Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem YhBx input ctxt s0 k d kb post last ev rec ca o gas lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YdK post ev ->aligned 3 ca ->w2n msg+176<=w2n ca ->Yq7 o ->YhBj s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->Yei s post ev rec ->spendable post ev+2<=spendable s ev -> (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yr0 s last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yms s last ev rec).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce Prior Credit.
destruct(YhBu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb post last ev rec ca o gas lower D Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce)as[(ex&Err&Ev&Cur&Em&Obs&Length&Debit)| (z&done&m&bank&rv&sender&sp&Ret&Reach&Eval&Back&Tbl&K&Cm&Kind&Sc&Sp&Room&Cap&Off&Size&Ca&Target&From&Sender&Ptr&Low&Below&Gas&Bank&Ez&Cz&Empty&Obs&Length&Budget)].
{ left;exists ex;refine(conj Err(conj Ev(conj Cur(conj Em(conj _(conj Length _)))))).
- intros q Q;exact(eq_trans(Obs q Q)(Prior q Q)).
- lia. }
right;split;[exact Ret|].
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Top Site)Reach)as Mz.
destruct(YghB Yz d z done m ca ev rec sp rv Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZz input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt ev);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Sep&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower.
destruct(YNT bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
destruct(YhBv op opened entry m ca ev rec child cr gas bank Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other ltac:(unfold Yl;rewrite Me;exact Gas)ltac:(unfold Yl;rewrite Me;exact Bank))as(Zero&Total).
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ refine(YgL z entry bs tx msg fence first sender _ Sender).
intros owns Rt;exact(proj1 Switch owns(Ya4 z op bs tx msg fence first E owns Rt)). }
assert(Start:YzG entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D Visit ltac:(cbn;auto))as Em.
pose proof(Yh9a input ctxt s0 k lower entry final child cr out m D Top Visit Em Act C Fc Sep Bottom Link Start U P TimeE Call)as Paid.
refine(YhBw s z entry final last ev rec m child cr(n2w 2)Fr Gap Below Fc Sep Cut ltac:(discriminate)Record Zero Upper(eq_trans(f_equal(@Yx _)Back)End)_ Length _ Paid).
- intros q Q;exact(eq_trans(Obs q Q)(Prior q Q)).
- rewrite Total;lia.
Qed.
End Entry.
End Qbuc.
Module Qbud.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbcR Qbc9 QW6 QUx QbuU Qbuc Qbrs Qbrr Qbbt Q7H QbI6 QdA Qbsn QDp QbtA Qas QZ QT QU Qgz QbW Qan Qem QaF Qao QbDs QaE Qbn QQ Qa9 Qai QJ QaV Qab Qbu Qadw QY QaQ QN QG Qf3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhBy(initial t:S)ev rec r:mapped initial ->YH ev ->w2n rec+104<=w2n ev ->YaB initial ev rec -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,initial)=(r,t) ->YRs initial t ev rec \/YgYI initial t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(YgYJ _ _ _ M Flow Run)as[(u&last&Eq&Rej&Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code initial), (f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs initial);exact M).
pose proof(YLd ev rec initial u Eq St)as A.
change(evaluate(YKe,u)=(r,last))in Rej.
assert(Fl:YaZ r)by(destruct Flow as[(v& ->)|(v& ->)];[exact Logic.I|reflexivity]).
pose proof(YgXH ev rec Fr Gap _ u last 2 _ reject_push_effect Mu(proj1(proj1 A))Rej Fl)as B.
pose proof(Yff1 _ u last ev rec 2 r reject_push_effect Mu Fr Gap(proj1(proj1 A))Rej Fl)as Len.
split;[exact(proj1(YxD ev rec initial u t A(YxD ev rec u last t B(YLd ev rec last t Exit(proj1(proj1 B))))))|].
change(Yl(Yj t)ev 32=Yl(Yj initial)ev 32/\spendable(Yj t)ev<=spendable(Yj initial)ev).
rewrite Exit,<-Eq;split;[exact Len|].
change(spendable last ev<=spendable u ev).
destruct Flow as[(v& ->)|(ex& ->)].
- rewrite(Yh7p u last ev rec v Mu Fr(proj1(proj1(proj1 A)))Rej);reflexivity.
- rewrite(Yh8l u last ev rec ex Mu Fr(proj1(proj1(proj1 A)))Rej);reflexivity.
Qed.
Theorem YhBz input ctxt s0 k sys lower kb ev rec(x z last d:S)ca o ls rt val addr:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Yct bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Yj d=Yj s ->w2n msg+176<=w2n ca ->Ya post(strlit "contract_address")ca ->Yx5 post(Y8(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> (exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->YdK post ev ->Yei s post ev rec ->spendable post ev+2<=spendable s ev ->evaluate(after_sender,post)=(o,last) ->YRs post last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yr0 s last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yms s last ev rec).
Proof.
intros C Ent A Key post D start main Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Eq CaLow LocalKey Safe L Held Len Prior Credit Run.
destruct(YhBy post last ev rec o M Fr Gap(proj1(proj2(proj1(proj1 L))))Flow Run)as[Bad|Warm];[now left|].
pose proof(YgYw s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb post last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Dispatch Body)U P Time Floor Order Before After Layout M Fr Gap St Al Flow(YgYX s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St Before After LocalKey Safe L Flow Held Warm))as Alive.
destruct(YhBn s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x z last d ca o ls rt val addr C Ent A Key D Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Alive)as[Bad|(gas&Nonce)];[now left|].
right;exact(YhBx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb post last ev rec ca o gas lower D(reached_trans _ _ _ _ _ _ Sys Dispatch)Body U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Dispatch))Floor Eq Layout Order Before After M Fr Gap Len Al CaLow Flow Nonce Prior Credit).
Qed.
End Loss.
End Qbud.
Module Qbue.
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
Import QbuU QbfL Qyp Qbrs Qbrr QbI6 Qbso Qbu3 QfX QU Qgz Qem Qao QFI Qbn QQ QzB Qff Qab QN Qf3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhC0(s post last:S)ev rec r:Yq7 r ->Yei s post ev rec ->YdK post ev ->spendable post ev<=spendable s ev ->YRs post last ev rec ->YWr s last ev rec r.
Proof.
intros Flow Prior Len Credit((Stack&Obs) &Size&Debit).
pose proof(proj1 Stack)as(Ev&Cur&Em&_).
assert(Seen:Yei s last ev rec)by exact(fun q Q=>eq_trans(Obs q Q)(Prior q Q)).
pose proof(YsK post last ev Len Size)as Align.
destruct Flow as[(v& ->)|(ex& ->)].
- change(Yms s last ev rec);split;[exact Seen|split;[exact Align|left;split;[exact Ev|split;[exact Cur|lia]]]].
- change(Yr0 s last ev rec);refine(conj Ev(conj Cur(conj Em(conj Seen(conj Align _)))));lia.
Qed.
Lemma YhC1(s post last u mid t:S)ev rec v r:mapped mid ->YH ev ->w2n rec+104<=w2n ev ->Yq7 r ->Yei s post ev rec ->YdK post ev ->spendable post ev<=spendable s ev ->Yj mid=Yj last ->evaluate(QFI.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,t) -> (YRs post last ev rec \/ (v=ValWord(n2w 1) /\Yms s last ev rec)) ->YWr s t ev rec r.
Proof.
intros M Fr Gap Flow Prior Len Credit Frame Tail[Reject|[->Success]].
- apply(YhC0 s post t ev rec r Flow Prior Len Credit).
set(x:=set_var(strlit "started")v(set_locals(locals u)mid))in*.
assert(Mx:mapped x)by exact M.
assert(Fl:YaZ r)by(destruct Flow as[(w& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
assert(Rx:YRs post x ev rec)by(change(YRs post(Yj mid)ev rec);rewrite Frame;exact Reject).
destruct Rx as(B&Size&Bound).
split;[exact(Yh7v x t post ev rec r Mx Fr Gap B Tail Fl)|].
split;[exact(eq_trans(Yff1 _ _ _ _ _ _ _ started_tail_checked Mx Fr Gap(proj1 B)Tail Fl)Size)|].
assert(Static:Yeh(effect_function YAl 1)QFI.after_started=true)by reflexivity.
rewrite(proj2(YfJv _ _ _ ev rec _ _ Static Mx Fr(proj1(proj1 B))Tail Fl));exact Bound.
- destruct(YggY(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid))t r ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(Exit&w& ->).
change(Yms s(Yj t)ev rec);rewrite Exit.
change(Yms s(Yj mid)ev rec);rewrite Frame;exact Success.
Qed.
End Qbue.
Module Qbuf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbcs QB3 QbdO QXM QbdQ QgL QbuM Qyp Qbud Qbue Q7H QbgF QbgL Qbfz Qbfu QdA QDp Qbu3 Qas QZ QT Qky Qaw Qgz QbW Qv8 Qan Qem QaF QaG Qah QaE QbEx Qcr Q49 QaM QQ Qa9 Qac Qai QJ Qab QY QaQ QN QG Qf3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(Yghy bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Ye2 bs tx msg fence first).
Theorem YhC2 input ctxt s0 k sys lower kb(d h pre u mid t:S)second r ls rt o ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->Yj h=Yj s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Launch s ->YaB s ev rec ->Yq7 r ->let en:=set_locals ls(dec_clock u)in evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjF(YDm second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt ->reached(creation_body second)h YbU en ->Y3m u en mid t r ->Ready s h pre second ->evaluate(YbU,en)=(o,mid) ->Yq7 o ->Ygim en mid ev bs tx msg fence first o ->Yei s pre ev rec ->YdK pre ev ->spendable pre ev+2<=spendable s ev ->YWr s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl en Exec Eq Origin Entry At Out Setup Body Flow Get Prior Len Budget.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as Handler.
destruct Setup as(ev0&rec0&Fr&Gap&Stack0&PreStack&Slot&_&_&_& (Current&_) &_&_&LivePre&Early&_).
pose proof(proj1 Stack0)as(E0&C0&_);pose proof(proj1 Stack)as(Ev&Cur&_).
unfold YF in E0,Ev;rewrite Ev in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
destruct Get as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A& (Key&pm&Ptr&MsgAt) &Read&Post&Tail&Exit).
assert(OriginKey:Yct bs tx msg fence first s addr).
{ destruct(proj1 Initial ev(proj1(proj1 Stack)))as(pm0&addr0&P0&A0&K0&_).
destruct Current as(pm1&addr1&P1&_&A1&B1&_).
unfold Yl in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
rewrite P0 in P1;injection P1 as<-.
rewrite A0 in A1;injection A1 as<-.
rewrite B1 in MsgAt;now injection MsgAt as<-. }
destruct(Ygj1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
destruct(YhBU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(Obs&Size&Debit).
set(post:=set_var(strlit "sender")val(set_locals(locals x)z))in*.
assert(Seen:Yei s post ev rec)by exact(fun q Q=>eq_trans(Obs q Q)(Prior q Q)).
pose proof(YsK pre post ev Len Size)as AlignPost.
assert(Credit:spendable post ev+2<=spendable s ev)by(rewrite Debit;exact Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
destruct(YgaB h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydf prior ca q Hp Q)as Equal;subst q.
pose proof BeforeAlloc as((_&_& (((RM&_) &_) &_) &_) &_).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M0 Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Dispatch))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(Ygbk h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(Ygbo h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(ex_intro _ more(conj Rp(Ext ca 24 Own)):exists owns,Y7 post bs tx msg fence first owns/\owns ca 24)as Held.
pose proof(YgU7 prior post bs tx msg fence first ca pl rows n bo arr log builder RM Hp Align Held)as Known.
pose proof(path_mapped _ _ _ _ Me Xsite)as Mx.
pose proof(YhBz s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x z last d ca o ls' rt' val addr(proj1 Mx)Xentry A OriginKey D Sys Dispatch(reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow State(proj1(proj2 Known))LocalKey(Transfer ca Safe)L Held AlignPost Seen Credit Tail)as Result.
destruct Out as[(ex& -> &Err&Back)|(v&w&Return&Started&Back)].
- rewrite Body in Err;injection Err as ->.
change(YWr s(Yj t)ev rec(Some(Exception(strlit "EvmErr")ex)));rewrite Back,Exit.
destruct Result as[Reject|[(ex0&_&Fault)|(Bad&_)]];[|exact Fault|discriminate Bad].
exact(YhC0 s post last ev rec _ Flow Seen AlignPost ltac:(lia)Reject).
- rewrite Body in Return;injection Return as ->.
change(YWr s(Yj t)ev rec r);rewrite Back.
refine(YhC1 s post last u mid w ev rec v r(YI _ _ _ _ Body Me)Fr Gap Fl Seen AlignPost ltac:(lia)Exit Started _).
destruct Result as[Reject|[(ex&Bad&_)|(Ok&Good)]];[now left|discriminate Bad|].
injection Ok as ->;now right.
Qed.
End Loss.
End Qbuf.
Module Qbug.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbc5 QB3 QXM Qbuf Qyp Qbrs Q7H QbgF Qbfz Qbfu QDp Qbu3 Qas QT Qky Qgz QbW Qan Qem QaF QbK QaG Qah QaE Q49 QaM QQ Qa9 Qac Qai QJ Qab QY QN QG Qf3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(Yghy bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Ye2 bs tx msg fence first).
Theorem YhC3 input ctxt s0 k sys lower kb(d h pre u mid t:S)second r ls rt ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->Yj h=Yj s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Launch s ->YaB s ev rec ->Yq7 r ->let en:=set_locals ls(dec_clock u)in evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjF(YDm second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt ->reached(creation_body second)h YbU en ->Y3m u en mid t r ->Ready s h pre second ->Yei s pre ev rec ->YdK pre ev ->spendable pre ev+2<=spendable s ev ->YWr s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl en Exec Eq Origin Entry At Out Setup Prior Len Budget.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Via)))as M.
pose proof Setup as(ev0&rec0&Fr&_&Stack0& ((Ev&Cur&Emp&_) &_) &_&_&_&Good&_&_& (tail&root&stack&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(proj1 Stack0)as(E0&C0&_);pose proof(proj1 Stack)as(Ev0&Cur0&_).
unfold YF in E0,Ev0;rewrite Ev0 in E0;injection E0 as<-;rewrite Cur0 in C0;injection C0 as<-.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Yog bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY5 en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- pose proof(eq_trans(eq_trans(Throw ex Fail)Back)(eq_sym Eq))as Same.
assert(R:r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Out as[(e& -> &Err&_)|(v&w&Ok&_)];rewrite Fail in Body;[rewrite Body in Err;injection Err as Equal;now rewrite Equal|rewrite Body in Ok;discriminate Ok]. }
subst r;change(Yr0 s(Yj t)ev rec);rewrite Same.
refine(conj Ev(conj Cur(conj Emp(conj Prior(conj Len _))))). exact(N.le_trans _ _ _(N.le_add_r _ _)Budget).
- exact(YhC2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb d h pre u mid t second r ls rt o ev rec D Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Exec Eq Origin Entry At Out Setup Body Flow(Ygin en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run)Prior Len Budget). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Loss.
End Qbug.
Module Qbuh.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc Qbsv QzC QNz QBj QT Qem Qao Qbn Qqh QAe QQ Qff Qac QJ Qaj QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qbsw Qbst Qbsu QDD QgY QlM Q2k QaG Qf3 Qa3 QZ Qko.
Definition YhC4 f:=arithmetic_reader 5 f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "stack_pop").
Lemma YhC5 {F}(h t:state 64 F)stmt ev r:Yjp(fun _=>false)(effect_function YhC4 5)stmt=true ->mapped h ->YH ev ->YF h ev ->evaluate(stmt,h)=(r,t) ->YaZ r ->spendable t ev<=spendable h ev.
Proof.
intros Kind M Fr Ev Run Flow.
set(Q:=fun x:state 64 F=>YF x ev/\spendable x ev<=spendable h ev).
assert(Same:forall x y,Yx y=Yx x ->Q x ->Q y).
{ intros x y E;unfold Q,YF,spendable,Ybn,Yl;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x);auto. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(Same x z E)).
refine(proj2(YBB _ h Q T _(YpZ _ _ Q T YhC4 _ M 5)M(fun _=>false)_ _ Kind h r t(reached_root _ _)(conj Ev(N.le_refl _))Run Flow)).
- intros site f args B Here x p ls rt rr z At(E&I)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(reached_child _ _ _ _ _ _ At(call_child site x f args p ls rt Here Enter))as Hit.
unfold YhC4 in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ h Q f Ar T M site args Here x p ls rt rr z At(conj E I)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh8G ev _ h M Fr x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Fn)as ->.
exact(Same x z(YbNh(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+apply bool_decide_spec in Pop;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh8I _ h ev(strlit "stack_pop")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter QDD.YeVe)as ->.
exact(Same x z(YQX(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
- intros;discriminate.
Qed.
Lemma YhC6 {F} stmt(e y o:state 64 F)ev rec r:Yjp(fun _=>false)(effect_function YhC4 5)stmt=true ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YmP o ev rec e ->evaluate(stmt,e)=(r,y) ->YaZ r ->YmP o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=YmP o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _(I&L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(YsK x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(YBB _ e Q T _(YpZ _ _ Q T YhC4 _ M 5)M(fun _=>false)_ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YhC4 in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkT _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(Yff6 _ e ev rec M Fe Gap site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkT _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(Yff6 _ e ev rec M Fe Gap site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
- intros;discriminate.
Qed.
End Qbuh.
Module Qbui.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsv Qbsw Qbrs Q7H QPb Qbt0 QbYd QSu QbuB Qbtm Qbts Qas QBj QT Qem Qao Qbo QaM QQ QfO Qff QJ Qab Qaj QN Qf3 QSE.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qbuh QB3 QbuL QXM Q49 Qbcq Qac.
Import QbuK QRA.
Definition YhC7 second:=before_mark YjF(YhBS second).
Definition YhC8 second:=before_mark YhBJ(creation_prefix second).
Lemma YhC9 second:prefix_target YhBJ[] (creation_prefix second)=Some(YhC7 second).
Proof. destruct second;reflexivity. Qed.
Lemma YhCA second:Yjp(fun _=>false)(effect_function YhC4 5)(YhC8 second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.
Lemma YhCB second:evm_free YeY(YhC7 second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.
Theorem YhCC {F}(s h t:state 64 F)second ev rec err:Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmP s ev rec s ->evaluate(creation_prefix second,h)=(Some(Exception evm_tag err),t) ->Yr0 s t ev rec.
Proof.
intros H M Fr Gap View Run.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
pose proof(YIY s s h ev rec(f_equal(@Yx _)H)View)as Start.
destruct(YEL _ _ _(YhC9 second)_ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- pose proof(YhC6 _ h t s ev rec _(YhCA second)Mh Fr Gap Start Early eq_refl)as(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al).
pose proof(YhC5 h t _ ev _(YhCA second)Mh Fr(proj1(proj1(proj1(proj1(proj1 Start)))))Early eq_refl)as Pay.
change(spendable t ev<=spendable(Yj h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))).
- exfalso;exact(Yj1(YhC7 second,v)(proj1(path_mapped _ _ _ _ Mh Site))(YhCB second)_ _ Body err eq_refl).
Qed.
Lemma YhCD {F}(s h next:state 64 F)second ev rec:Yj h=Yj s ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YmP s ev rec s ->caller_path YhBJ(YhBS second)next(creation_body second)h ->YmP s ev rec next.
Proof.
intros H M Fr Gap View To.
destruct(YAD _ _ _ _ _ To)as(z&Exec&Same).
assert(Id:before_mark YhBJ(creation_body second)=YhC8 second)by(destruct second;reflexivity).
rewrite Id in Exec.
pose proof(YIY s s h ev rec(f_equal(@Yx _)H)View)as Start.
exact(YIY s z next ev rec(f_equal(@Yx _)(eq_sym Same)) (YhC6 _ h z s ev rec None(YhCA second)M Fr Gap Start Exec Logic.I)).
Qed.
End Qbui.
Module Qbuj.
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
Import Qbsw QTy Qbbr Qem Qao QN Qa3 Qf3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhCE(s x z:S)hp stop ev rec:fresh_output x z hp stop ->YH ev ->w2n rec+104<=w2n ev ->YmP s ev rec x ->YmP s ev rec z/\spendable z ev=spendable x ev.
Proof.
intros Out Fr Gap(((St&Obs) &Buf&Arena) &Len).
destruct(YkL x ev rec 112 Fr Gap St eq_refl)as(_&_&_&Level&Cell).
destruct(YgZE x z hp stop ev rec Out Fr Gap x _ Level Cell Buf Arena)as((Sz&_) &Bz&Az&Rec).
pose proof(YgZD x z hp stop ev rec Out Fr Gap)as Slots.
split.
2:{ unfold spendable,Qa3.Ybn;rewrite !Slots by lia;reflexivity. }
refine(conj(conj(conj Sz _)(conj Bz Az))(YsK x z ev Len(Slots 32 ltac:(lia)))).
intros a W;rewrite<-(Obs a W);destruct W as[[(i&I& ->)|Hi]_].
- exact(Rec i ltac:(lia)).
- apply(fresh_high _ _ _ _ Out);destruct Fr as(L&_);change(scratchStart<=w2n ev)in L;lia.
Qed.
End Qbuj.
Module Qbuk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbcp Qbsq QT QU Q2a QaM QQ Qac QJ Qaj QN Qae QaA Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi.
Lemma YhCF(x u:S)mark target k size f args tail:mapped x ->fills_output k size f args=true ->mark(output_pair k size f args tail)=false ->mark(Seq(panLang.Call(Some(None,None))f args)tail)=false ->caller_path mark target u(output_pair k size f args tail)x ->exists hp en b ls rt val z mid,Yn x hp/\w2n(Yab hp size)<=w2n Yy/\ (w2n hp<=w2n Yy ->w2n hp+w2n size<=w2n(Yab hp size)) /\ memory en=memory x/\globals en=globals x|+(strlit "heap_ptr",ValWord(Yab hp size)) /\ memaddrs en=memaddrs x/\be en=be x/\Ya en k hp/\ mapped en/\QJ.entry_call en f args b ls rt/\ evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) /\ Yx mid=Yx z/\ reached(output_pair k size f args tail)x(panLang.Call(Some(None,None))f args)en/\ reached(output_pair k size f args tail)x tail mid/\ caller_path mark target u tail mid.
Proof.
intros M Fill Off1 Off2 Path.
destruct(Yh89 mark target u x k One(strlit "alloc")[panLang.Const size]_ Off1 Path)as(b&ls&rt&v&y& (vs&A&L&_) &B&More&Visit).
injection A as<-.
assert(Fd:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdX st y size v(proj1 M)eq_refl B)as(hp&Ptr&Room&Limit& -> &Mem&G)end.
destruct(evaluate_invariants _ _ _ _ B)as(D&_&Byte&_).
set(en:=set_var k(ValWord hp)(set_locals(locals x)y))in*.
destruct(Y3f _ _ _ _ _ _ More Off2)as(mid&Write&Rest).
destruct(YbM _ _ _ _ _ Write Logic.I)as(ws&p&l&sh&val&z&Args&Look&Run&_&End).
assert(Tick:clock en<>0).
{ intro Z;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Args,Look,Z in Write;discriminate Write. }
exists hp,en,p,l,sh,val,z,mid.
refine(conj Ptr(conj Limit(conj Room(conj Mem(conj G(conj D(conj Byte(conj _(conj(path_mapped _ _ _ _ M Visit)(conj _(conj Run(conj _(conj _(conj _ Rest)))))))))))))).
- unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- exists ws;auto.
- rewrite End;reflexivity.
- exact(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Write)).
Qed.
End Qbuk.
Module Qbul.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsw QbdK QbdJ Qbcp Qbuj Qbuk QTy Qbcv QZ Qv8 Qan Qao Qcr QaM QQ QJ QN Qa3 Qf3 Qae Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi.
Import alignment.
Local Abbreviation Scratch:=(fun x:S=>Yb6 x Yc1 Yc0 YG).
Lemma YhCG(s x u:S)mark target k size f args tail ev rec:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YmP s ev rec x ->fills_output k size f args=true -> (size=n2w 24 ->Scratch x/\forall hp,Yn x hp ->w2n YG<=w2n hp) ->mark(output_pair k size f args tail)=false ->mark(Seq(panLang.Call(Some(None,None))f args)tail)=false ->caller_path mark target u(output_pair k size f args tail)x ->exists mid,reached(output_pair k size f args tail)x tail mid/\ caller_path mark target u tail mid/\YmP s ev rec mid/\spendable mid ev=spendable x ev.
Proof.
intros M Fr Gap View Fill Floor Off1 Off2 Path.
destruct(YhCF x u mark target k size f args tail M Fill Off1 Off2 Path)as(hp&en&b&ls&rt&val&z&mid&P&Cap&Fit&Mem&Gl&D&B&Key&Me&Enter&Run&Same&At&Visit&Rest).
destruct(proj2(proj2(proj1 View)))as(q&fp&sp& (H&_) &_&Top&_).
pose proof(Ydf x hp q P H)as Eq;subst q.
pose proof(Fit Top)as Room.
assert(Out:fresh_output x z hp(Yab hp size)).
{ destruct(YgaI en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(YgaG x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn e(Yab hp size)).
{ change(Yn en(Yab hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgaH e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- destruct(Floor eq_refl)as(Scr&Low).
refine(YgbU e z hp(Yab hp(n2w 24))val Me _ Ptr ltac:(unfold Yab;apply aligned_align) (Low hp P)Room Cap Dest Run).
change(Scratch en);unfold Yb6;rewrite Gl,!FLOOKUP_UPDATE;exact Scr.
- destruct(Floor eq_refl)as(Scr&Low).
refine(YgbW e z hp(Yab hp(n2w 24))val Me _ Ptr ltac:(unfold Yab;apply aligned_align) (Low hp P)Room Cap Dest Run).
change(Scratch en);unfold Yb6;rewrite Gl,!FLOOKUP_UPDATE;exact Scr. }
destruct(YhCE s x z hp _ ev rec Out Fr Gap View)as(V&Debit).
exists mid;refine(conj Visit(conj Rest(conj(YIY s z mid ev rec Same V)_))).
unfold spendable,Qa3.Ybn,Yl;rewrite(f_equal fst Same:memory mid=memory z);exact Debit.
Qed.
End Qbul.
Module Qbum.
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
Import Qbsw QzC Qao QaY QaM QQ Qbd Qac QJ QN SiteEm QG Qf3.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbul Qbt4 QbuL QXM Qbcs Qbcq QY Q2a.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhCH(second:bool) :prog 64:=match YhBS second with|DecCall _ _ _ _(Seq _(Seq _ tail))=>tail|Seq _ tail=>tail|_=>panLang.Skip end.
Definition YhCI second:=Seq(discard "extend_memory"[RField 1(Var Local(strlit "x"))])(YhCH second).
Definition YhCJ:list(exp 64):=[Var Local(strlit "saltv");Var Local(strlit "salt")].
Lemma YhCK(s x u:S)second ev rec:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YmP s ev rec x ->caller_path YNr(YWH second)u(YhBS second)x ->exists mid,reached(YhBS second)x(YhCI second)mid/\ caller_path YNr(YWH second)u(YhCI second)mid/\ YmP s ev rec mid/\spendable mid ev=spendable x ev.
Proof.
intros M Fr Gap View Path;destruct second.
- exact(YhCG s x u YNr(YWH true)(strlit "salt")(n2w 32)(strlit "u256_to_be32")YhCJ(YhCI true)ev rec M Fr Gap View eq_refl ltac:(discriminate)eq_refl eq_refl Path).
- exists x;exact(conj(reached_root _ _)(conj Path(conj View eq_refl))).
Qed.
Theorem YhCL(start s x u:S)second ev rec:mapped start ->reached QG.entry_call start(YhBS second)x ->YH ev ->w2n rec+104<=w2n ev ->YmP s ev rec x ->caller_path YNr(YWH second)u(YhBS second)x ->exists mid,reached(YhBS second)x(YhCH second)mid/\ caller_path YNr(YWH second)u(YhCH second)mid/\ YmP s ev rec mid/\spendable mid ev<=spendable x ev.
Proof.
intros M At Fr Gap View Path.
destruct(YhCK s x u second ev rec(path_mapped _ _ _ _ M At)Fr Gap View Path)as(y&Visit&Tail&V&Pay).
destruct(Y3f _ _ _ _ _ _ Tail eq_refl)as(mid&Expand&Rest).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Hit.
destruct(Yh8c start y mid s ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))Fr Gap V Expand)as(_&W&Low).
rewrite Pay in Low.
exists mid;exact(conj(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Expand))(conj Rest(conj W Low))).
Qed.
End Qbum.
Module Qbun.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsw Qbcp Qbuj Qbuk QTy QZ Qv8 Qan Qao Qcr Q49 QaM QQ QJ QN Qa3 Qf3 Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qaj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi.
Import alignment.
Local Abbreviation Scratch:=(fun x:S=>Yb6 x Yc1 Yc0 YG).
Import Qbul Qbcs QXM Qac QawU Qbc Qbsq Q49.
Definition YhCM(q:prog 64):=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "mstart")]q.
Lemma YhCN(x y:S)mark tail:mapped x ->mark(YhCM tail)=false ->mark tail=true ->caller_path mark tail y(YhCM tail)x ->Yx y=Yx x.
Proof.
intros M Off Stop Path.
destruct(Yh89 mark tail y x(strlit "s")One(strlit "sat_word")[Var Local(strlit "mstart")]tail Off Path)as(b&ls&rt&val&mid& (vs&Args&Look&_) &Run&More&Visit).
pose proof(Y07 _ _ _ _ _ _ More(at_mark _ _ _ Stop))as ->.
rewrite(proj1 M)in Look.
exact(Yb3 5(strlit "sat_word")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))mid _(proj1 M)Run).
Qed.
Definition YhCO second:=match YWH second with|DecCall _ _ _ _(Seq(panLang.Call _ _ args)_)=>args|_=>[]end.
Definition address_tail second:=if second:bool then YDm true else YhCM(YDm false).
Definition YhCP(second:bool):=if second then strlit "compute_create2_contract_address" else strlit "compute_contract_address".
Theorem YhCQ(s x u:S)second ev rec:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YmP s ev rec x ->Scratch x ->(forall hp,Yn x hp ->w2n YG<=w2n hp) ->caller_path YjF(YDm second)u(YWH second)x ->YmP s ev rec u/\spendable u ev=spendable x ev.
Proof.
intros M Fr Gap View Layout Floor Path.
assert(Shape:YWH second=output_pair(strlit "ca")(n2w 24)(YhCP second)(YhCO second)(address_tail second))by(destruct second;reflexivity).
rewrite Shape in Path.
destruct(YhCG s x u YjF(YDm second)(strlit "ca")(n2w 24) (YhCP second)(YhCO second)(address_tail second)ev rec M Fr Gap View ltac:(destruct second;reflexivity)(fun _=>conj Layout Floor)eq_refl eq_refl Path)as(mid&Visit&Tail&V&Pay).
assert(Same:Yx u=Yx mid).
{ destruct second.
- pose proof(Y07 _ _ _ _ _ _ Tail(at_mark YjF(YDm true)mid eq_refl))as ->;reflexivity.
- exact(YhCN mid u YjF(YDm false) (path_mapped _ _ _ _ M Visit)eq_refl eq_refl Tail). }
split;[exact(YIY s mid u ev rec Same V)|].
unfold spendable,Qa3.Ybn,Yl;rewrite(f_equal fst Same:memory u=memory mid);exact Pay.
Qed.
End Qbun.
Module Qbuo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbc5 QB3 QXM Qbuf Qyp Q7H QbgF Qbfz Qbfu Qbu3 Qas QT Qgz QbW Qan Qem QaG Q49 QaM QQ Qac QJ Qab QY QN QG Qf3 Qbug Qbsw QbuL Qao QRA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QbuK Qbum Qbun Qbcs Qbcq Qbss QawU QR3 Qbo QlY Qag Qcr Qae QbdC Qv8 QUD QbdE Qbuj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb6 x Yc1 Yc0 YG).
Definition YhCR(s h:S)second ev rec:Prop:=forall next x,caller_path YhBJ(YhBS second)next(creation_body second)h ->caller_path YNr(YWH second)x(creation_body second)h ->caller_path YNr(YWH second)x(YhBS second)next ->YmP s ev rec next ->YmP s ev rec x/\spendable x ev<=spendable next ev.
Import Q6Y Qaj QZ.
Lemma YhCS(start s h:S)ev rec:mapped start ->reached QG.entry_call start(creation_body true)h ->YH ev ->w2n rec+104<=w2n ev ->YhCR s h true ev rec.
Proof.
intros M At Fr Gap next x Early To More View.
pose proof(cut_path_reaches _ _ _ _ _ Early)as First.
destruct(YhCL start s next x true ev rec M(reached_trans _ _ _ _ _ _ At First)Fr Gap View More)as(mid&Visit&Tail&Vm&Paid).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ First Visit)))as Mm.
destruct(YWJ _ _ _ _ _ _ _ _ Tail eq_refl)as(v&Val&Path).
pose proof(YhCN(set_var(strlit "msg")v mid)x YNr(YWH true)Mm eq_refl eq_refl Path)as E.
change(Yx x=Yx mid)in E.
split;[exact(YIY s mid x ev rec E Vm)|].
unfold spendable,Qa3.Ybn,Yl;rewrite(f_equal fst E:memory x=memory mid);exact Paid.
Qed.
Theorem YhCT(start s h u next pre:S)second ev rec bs pl rows n bo arr tx log buf address msg fence first lo:mapped start ->reached QG.entry_call start(creation_body second)h ->Scratch h ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->caller_path YjF(YDm second)u(creation_body second)h ->caller_path YhBJ(YhBS second)next(creation_body second)h ->YmP s ev rec next ->evaluate(creation_prefix second,h)=(None,pre) ->Yghy bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->YhCR s h second ev rec ->Yei s pre ev rec/\YdK pre ev/\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Floor Fr Gap Stack Path Early View Exec Ready Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target(fun p=>YjF p||YNr p) [] (creation_body second)=Some(YWH second))by(destruct second;reflexivity).
destruct(YWk _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x&To&Rest).
assert(Cut2:prefix_target(fun p=>YNr p||YhBJ p) [] (creation_body second)=Some(YhBS second))by(destruct second;reflexivity).
destruct(YWk _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y&To2&More).
pose proof(Y07 _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).
{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
assert(Q:keeps_key(strlit "keccak_st")YU6(creation_body second)=true/\ keeps_key(strlit "keccak_pad")YU6(creation_body second)=true)by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yai _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(Yai _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold Yb6;rewrite A,B;exact ScratchH. }
destruct(YAD _ _ _ _ _ To)as(prior&Prior&Same).
assert(Id:before_mark YNr(creation_body second)=creation_cut true second)by(destruct second;reflexivity).
rewrite Id in Prior.
destruct Ready as(ev0&rec0&_&_&Stack0&_&_&_&_&_&_&_&_&_&PriorLive&_).
pose proof(proj1 Stack0)as(E0&C0&_);pose proof(proj1 Stack)as(Ev&Cur&_).
unfold YF in E0,Ev;rewrite Ev in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
assert(Low:forall hp,Yn x hp ->w2n YG<=w2n hp).
{ intros hp P.
pose proof(PriorLive prior Prior)as((_&_& (Ix&_) &_) &_).
destruct(YB4 prior _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(q&old&fresh&warm& (H&_&_&T&F&A&Top&FH&_) &_).
unfold Yn in H;rewrite(f_equal globals Same:globals prior=globals x)in H.
pose proof(Ydf x hp q P H)as Eq;subst q;clear - Floor T F A Top FH;lia. }
destruct(YhCQ s x u second ev rec(path_mapped _ _ _ _ Mh Site)Fr Gap Vx Layout Low Rest)as((((_&Obs) &_) &Al) &Cost).
destruct(YAD _ _ _ _ _ Path)as(z&Normal&End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
change(Yei s(Yj pre)ev rec/\YdK(Yj pre)ev/\ spendable(Yj pre)ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End Qbuo.
Module Qbup.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdE Qbdo QbdC QB3 Qbc4 QbeM QbdD Q3q Q7H QbcB QPb Qbcq Qbfw QdA QFa Qbc3 QbYd QSu QDp Q4l Qas QZ Q6Y QT QbW Qan Qaa Qao QbE Qah QaE Qfs Qml QQ Qa9 Qai QJ Qab QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbtk Qbfx QaM Qa6 QbuG QbuH Qbcs QXM Q3q Qbcq Qbc4 QR3 Qbbr QbuI QbuL QbuK Qbuo Qbss Qbt4 QawU Qbsq Q2a Qem QZ Qa3 Qf3 Q6Y.
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCU input ctxt s0 k sys h ev rec lower kb:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->YkN bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yae s ev ->YZ s ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->YhCR s h false ev rec.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack Buffer Arena Init next x Early To More View.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as At.
assert(Cut:prefix_target(fun p=>YNr p||account_mark p) [] (creation_body false)=Some YhBE)by reflexivity.
destruct(YWk _ _ _ _ _ _ _ To Cut eq_refl)as(y&ToY&Bind).
assert(First:prefix_target(fun p=>account_mark p||YhBJ p) [] (creation_body false)=Some(YhBS false))by reflexivity.
destruct(YWk _ _ _ _ _ _ _ ToY First eq_refl)as(z&ToZ&Rest).
pose proof(Y07 _ _ _ _ _ _ ToZ Early)as ->.
destruct(Y3f _ _ _ _ _ _ Rest eq_refl)as(mid&Extend&DecMsg).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(Yh8c start next mid s ev rec[RField 1(Var Local(strlit "x"))]M0(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))Fr Gap View Extend)as(Mm&Vm&Paid).
destruct(YWJ _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v&ReadMsg&Last).
pose proof(Y07 _ _ _ _ _ _ Last(at_mark account_mark YhBE(set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(Yh89 YNr(YWH false)x y(strlit "a")One(strlit "get_account")[YVv](YWH false)eq_refl Bind)as(p&ls&rt&val&out&Entry&Run&Final&_).
pose proof(Y07 _ _ _ _ _ _ Final(at_mark YNr(YWH false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(YhBG s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack Buffer Arena Init y p ls rt val out ToY Entry Run)as(LiveOut&Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->Yl x ev i=Yl mid ev i).
{ intros i Bound;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,Qa3.Ybn;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St&Obs) &Bf&Ga) &Len).
refine(conj(conj(conj _ _)_)(YsK mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj2(proj1(proj1 LiveOut)))).
- intros q W;rewrite<-(Obs q W);apply High;destruct W as[[(i&I& ->)|Hi]_];[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End Loss.
End Qbup.
Module Qbuq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbc5 QB3 QXM Qbuf Qyp Q7H QbgF Qbfz Qbfu QDp Qbu3 Qas QT Qgz QbW Qan Qem QaF QaG Qah QaE Q49 QaM QQ Qa9 Qac Qai QJ Qab QY QN QG Qf3 Qbug Qbui Qbsw QbuL Qao QRA QbFA Qbuo Qcr QbEx Qaw.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(Yghy bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Ye2 bs tx msg fence first).
Theorem YhCV input ctxt s0 k sys lower kb(d h t:S)second r ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->Yj h=Yj s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Launch s ->YaB s ev rec ->Yq7 r ->YH ev ->w2n rec+104<=w2n ev ->YmP s ev rec s -> (forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Ready s h pre second) -> (second=false ->YhCR s h false ev rec) ->evaluate(creation_body second,h)=(r,t) ->YWr s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Fr Gap View Setup Suffix Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Via)))as M.
destruct(YRt h t second r M Fl Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&_&Path&Entry&At&Out)].
- destruct Fl as[(v& ->)|(e& ->)].
+assert(Cut:prefix_target YjF[] (creation_body second)=Some(YDm second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yhc _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(YAD _ _ _ _ _ Path)as(z&Normal&_).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-E;exact M).
exact(YhCC s h t second ev rec ex E Ms Fr Gap View Early).
- destruct(YAD _ _ _ _ _ Path)as(z&Normal&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
assert(Act:YF h ev)by(change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(creation_charge_site h u second ev M Fr Path Act)as(next&Tail&Early&Visit&V&Pay).
pose proof(Setup pre Exec)as Ready0.
pose proof(YhCD s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M0 Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Dispatch))as Scratch.
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Via))as AtH.
assert(Middle:YhCR s h second ev rec).
{ destruct second;[exact(YhCS start s h ev rec M0 AtH Fr Gap)|exact(Suffix eq_refl)]. }
destruct(YhCT start s h u next pre second ev rec bs pl rows n bo arr tx log buf address msg fence first lo M0 AtH ScratchH Floor Fr Gap Stack Path Early Start Exec Ready0 Middle)as(Seen&Len&Cost).
change(spendable next ev+12000<=spendable(Yj h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(YhC3 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb d h pre u mid t second r ls rt ev rec D Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Exec Eq Path Entry At Out Ready0 Seen Len Budget).
Qed.
End Loss.
End Qbuq.
Module Qbur.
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
Import Qnd Qbrx Qbrn Qbrs Qbsj Qbrr QnK QbWX QPb QzT Qbti QbuF Qbfu QDp QcI Qas QT Qan QaF FrameIterationWork Qa4 QaG Qcm QaE Qos Qbq Qml QaR QQ QaH Qa9 Qb6 Qac Qai QJ Qab QY QN QG Qay Qar.
Import Qbup Qbuq Qbfz QbWT Qyp Qbu3 QXM Qbuo Qfo QmI QbW QbE Qem.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhCW lower input ctxt s0 k sys x kb en ev rec(b:word 8)h z r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbZ start x ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YZ x ->List.In(w2n b)[240;241;242;244;245;250] ->reached YR(dec_clock x)Yz en ->Yae x ev ->Yj en=Yj x ->YaB x ev rec ->YdK x ev ->reached Yz en(Yh(Yax(w2n b)))h ->Yj h=Yj en ->evaluate(Yh(Yax(w2n b)),h)=(r,z) ->match r with|Some(panSem.Return _) =>Yms en z ev rec|Some(Exception tag _) =>tag=strlit "EvmErr" ->Yr0 en z ev rec|_=>True end.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Old Layout Arena Bytes Inside Buffer Frame Live Aligned Hit H Body.
destruct(Yfe x On)as(w&Guard&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
destruct(YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)x eq_refl Joint)as(Ix& (child&cur&aa&ak&Fr&Small&Gap& (E' &R' &_) &L) &_).
pose proof(proj1 Live)as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(ex_intro _ aa(ex_intro _ ak L):YkA x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj(proj2(proj1(proj2 Gx)))(proj1(proj2 Read))):YkN bs pl rows n bo arr tx log buf msg fence first x)as Seed.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in Sys,U,P,Layout.
destruct(List.in_dec N.eq_dec(w2n b)[241;242;244;250])as[Kind|Other].
2:{ assert(Cre:exists second,Yax(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ cbn[List.In]in Bytes,Other.
assert(Two:w2n b=240 \/w2n b=245)by intuition congruence.
destruct Two as[->| ->].
- exists false;reflexivity.
- exists true;reflexivity. }
destruct Cre as(second&Op).
rewrite Op in Hit,Body.
rewrite Equal in Sep,Bank.
pose proof(Yog bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(YjO _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(Ygi0 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Old)))as Setup.
pose proof(reached_trans _ _ _ _ _ _ Iter Inside)as Disp.
assert(Out:Yq7 r ->YWr(dec_clock x)z ev rec r).
{ intro Flow.
refine(YhCV(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower kb en h z second r ev rec D Sys Disp Hit Frame(eq_trans H Frame)U P Time ltac:(lia)Order Before After TickLayout TickRead Live Flow Fr Gap(conj(conj(conj Live(fun _ _=>eq_refl))(conj Buffer Arena))Aligned) (fun pre Exec=>Setup en second h pre None Inside Frame Hit(eq_trans H Frame)Exec Logic.I)_ Body).
intro Is;subst second.
exact(YhCU x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys h ev rec lower kb D Sys(reached_trans _ _ _ _ _ _ Disp Hit)U P Time ltac:(lia)Order Before After Layout(path_mapped _ _ _ _(Mx:mapped(dec_clock x)) (reached_trans _ _ _ _ _ _ Inside Hit)) (eq_trans H Frame)Seed(proj1 Read ev E)Fr Gap Live Buffer Arena Init). }
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(Yms(Yj en)z ev rec);rewrite Frame;exact(Out(or_introl(ex_intro _ value eq_refl))).
- intro Tag;subst tag;change(Yr0(Yj en)z ev rec);rewrite Frame;exact(Out(or_intror(ex_intro _ err eq_refl))). }
cbn[List.In]in Kind.
destruct(List.in_dec N.eq_dec(w2n b)[241;242])as[Value|Quiet].
{ cbn[List.In]in Value.
pose proof(YhB8 x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower h(w2n b)ev rec kb z r D Sys(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Inside Hit))U P Time ltac:(lia)Order ltac:(intuition congruence) (eq_trans H Frame)Before After Buffer Arena Fr Gap Live Layout Init Seed(proj1 Read ev E)KeyGap Aligned Body)as Out.
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(Yms(Yj en)z ev rec);rewrite Frame;exact(Out(or_introl(ex_intro _ value eq_refl))).
- intro Tag;subst tag;change(Yr0(Yj en)z ev rec);rewrite Frame;exact(Out(or_intror(ex_intro _ err eq_refl))). }
cbn[List.In]in Quiet.
pose proof(Yh9n x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower h(w2n b)z r ev rec kb D Sys(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Inside Hit))U P Time ltac:(lia)KeyGap Order ltac:(intuition congruence) (eq_trans H Frame)Body Before After Buffer Arena Mx Fr Gap Live Layout Init Seed Aligned)as Out.
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(Yms(Yj en)z ev rec);rewrite Frame;exact Out.
- intro Tag;change(Yr0(Yj en)z ev rec);rewrite Frame;exact(Out Tag).
Qed.
End Cleanup.
End Qbur.
Module Qbus.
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
Import Qbrt Qnd Qbrx Qbrn Qbsj QnK QbWX QeQ QPb QzT Qbti QbuF Qbfu QDp Qas QT Qan FrameIterationWork Qa4 Qcm QaE Qbq QaR QQ QaH Qa9 Qb6 Qai QJ Qab QY QN QG Qay.
Import Qbup Qbuq Qbfz QbWT Qyp Qbu3 QXM Qbuo QmI Qbur.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition YhCX(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yrc head cut ->Yh6E start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\ (Yh6E start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->Yh5v start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yh5t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).
Theorem YhCY(Extra:S->Prop)lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (forall x,Extra x ->G x/\Ye2 bs tx msg fence first x/\ YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb) ->YhCX Extra lower ->Yh7h start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;pose proof(Next Seen)as Rest;split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(Yfe x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as(Sep&_&Joint).
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx&Read&Old&kb&Layout).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr))as Visit.
refine(Yh68 start x y base credit j pc b M(reached_trans _ _ _ _ _ _ Sys Visit)On Run Bank Arena Meter Limit Work NC Pc Fetch Bytes _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
exact(YhCW start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x kb en ev rec b h z r D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Old Layout Arena Bytes Inside Buffer Frame Live Aligned Hit H Body).
Qed.
End Cleanup.
End Qbus.
Module Qbut.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbrn Qqq QbWY QbWW QbWX QpR Qgx Qep QmI QbRt QpU Ql6 QcI QZ QaF Qcp FrameIterationWork Qa4 QbT Qam QbN Qbq QaR Qb6 Qbd QhM Qaz Qb5 Qma QN Qat Qgp Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhCZ(s:S):Prop:=exists ev rec tail,YaH s ev rec tail/\exists l data cap p r b len,Yl s ev 88=panSem.Word l/\Yl s l 0=panSem.Word data/\ Yl s l 16=panSem.Word(n2w cap) /\cap<dimword 64/\w2n data<scratchStart/\ List.In(p,r)tail/\YeO s p b len/\~YU data(8*cap)b len.
Definition YhCa(s t:S)j:Prop:=log_pending s t j bs tx \/ (~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ ~YsF s b/\~Yss s b/\160<=w2n b<=164/\YhCZ s).
Lemma YhCb(s t:S)j:Good s ->Head s ->YgEJ s t j -> ~Yh5u s t j bs pl rows n bo arr tx log buf address msg fence first lo -> ~Yh5X s t j bs tx ->YhCa s t j.
Proof.
intros Logs(_&_&Tail) [Done|(NC&pc&b&Pc&Fetch&NE&NS&W)]NoLog NoAct.
{ left;now left. }
destruct(classical_dec(160<=w2n b<=164))as[Range|Off].
- right;refine(conj NC(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch(conj NE(conj NS(conj Range _)))))))).
destruct(classical_dec(YhCZ s))as[C|C];[exact C|].
exfalso;apply NoLog;split;[exact NC|exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact Range|right]]]].
set(en:=Ybj(YaX s)pc).
apply(YgLS en bs pl rows n bo arr tx log buf address msg fence first lo(proj1(Ywx bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Logs))).
intros ev rec tail(E&K&Ch).
assert(Chain:YaH s ev rec tail)by exact(conj E(conj K(YhF en s _ _ _ eq_refl Ch))).
split.
+change(YVH s ev tail).
intros l data cap Slot Data Cap Small Low p r base len In Rel.
destruct(classical_dec(YU data(8*cap)base len))as[A|A];[exact A|].
exfalso;apply C;exists ev,rec,tail;split;[exact Chain|].
exists l,data,cap,p,r,base,len;exact(conj Slot(conj Data(conj Cap(conj Small(conj Low(conj In(conj Rel A))))))).
+exact(Yg99 s en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Tail ev rec tail Chain)).
- left;right;split;[exact NC|exists pc,b].
refine(conj Pc(conj Fetch(conj NE(conj NS _)))).
assert(Reject:~((w2n b=49 \/w2n b=63 \/w2n b=59) \/w2n b=60 \/ (w2n b=71/\selfbalance_ready(Ybj(YaX s)pc)bs tx))).
{ intro H;apply NoAct;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch H))]. }
split.
+apply YgEc;[apply Yh5s;[exact W|..];tauto|exact Off].
+intros Eq Ready;apply Reject;right;right;split;[exact Eq|intros ev Act;exact(Ready ev Act)].
Qed.
Definition YhCc:Prop:=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut ->Yln x ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YhCa(dec_clock x)y j ->Head y/\YbZ start y.
Lemma YhCd: (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Good x) ->YhCc ->Yh5v start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Earlier Step x y j Pr On Run Next Time Meter Sep Bank Work Pending ExLog ExAct.
apply(Step x y j Pr On Run Next Time Meter Sep Bank Work).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
exact(YhCb _ _ _(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl(Earlier x Pr On ltac:(lia)))Sep Pending ExLog ExAct).
Qed.
End Boundary.
End Qbut.
Module Qbuu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgR Qnd Qbrn Qbro QbWY QbWX Qgx QeQ Qbus QzT Qgw Qjl Qbfu QDp Qas QU QYJ QaF FrameIterationWork Qa4 QaG QnR Qbq QaR QaH Qbd QeY Qb5 QJ Qpe QN Qa3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qbut QpR.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmQ HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>YeZ x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (YuC(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YhCe(head:state 64 HostMemory.HostMemory)lower:Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->clock b=lower ->Y0h head a b ->~YeuT a -> ~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->clock b=lower ->Y0h head a b ->RH a ->~Ynd a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) -> (~Yk3 op ->w2n op<>64 ->w2n op<>92 ->~Yden a op ->~Yfd a op ->List.In(w2n op)YgEb -> (forall ev,YF a ev ->Ybn a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->~Yf6E a op ->~Yfd a op ->List.In(w2n op)YgEb ->W b)).
End Residual.
Section Snapshot.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf msg fence first packet address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Earlier:=(YBa start head bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhCf(Extra:S->Prop)lower:Prop:=forall cut,lower<=cut ->Earlier cut ->Yrc head cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Extra x) /\ ((forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Extra x) ->YhCc start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\ YhCe bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).
Theorem YhCg(Extra:S->Prop)lower cell dir floor stop: (forall x,Extra x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ Ye2 bs tx msg fence first x/\ YfY x bs pl rows n bo arr tx log buf address msg fence first lo/\ exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yeu=Some(ValWord kb) /\ storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhCf Extra lower ->YhCX start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros Extract Steps cut Le Prior Past.
destruct(Steps cut Le Prior Past)as(Snap&Next).
split.
- intros x Pr On Time.
pose proof(Snap x Pr On Time)as X.
destruct(Extract x X)as(G&Targets&_&kb&_&Key&Layout).
exact(conj X(conj(conj(proj2(proj1(proj2 G)))(proj1 Targets)) (layout_head_cache start x bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout))).
- intros _;destruct(Next Snap)as(Packet&Finish&Dispatch).
refine(conj(YhCd start head cut bs pl rows n bo arr tx log buf address msg fence first lo _ Packet)(conj Finish _)).
{ intros x Pr On Time;exact(proj1(proj2(proj2(Extract x(Snap x Pr On Time))))). }
intros a b op Hit Fetch Run Time Origin Read Mem Ne49 Ne63 Ne59 Ne60 Self NoLog.
assert(Off:~(160<=w2n op<=164)).
{ intro Range;apply(NoLog Range).
destruct Origin as(x&y&Pr&On&_&_&Frame&_&_&Strict).
destruct(Extract x(Snap x Pr On ltac:(lia)))as(_&_&Good&_).
exact(proj1(proj1(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Good))). }
destruct(Dispatch a b op Hit Fetch Run Time Origin Read Mem Ne49 Ne63 Ne59 Ne60 Self)as(Ix&Warm).
split.
+intros A B C D E I;exact(Ix A B C D E(YgEc _ I Off)).
+intros I A B C D E In;exact(Warm I A B C D E(YgEc _ In Off)).
Qed.
End Snapshot.
End Qbuu.
Module Qbuv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgR Qnd Qbms Qgx QeQ Qgw Qjl Qbfu Qbrd Qbuu Qas QZ QT QU Qan QaF FrameIterationWork Qa4 QaG QnR Qbq QaR QaH Qa9 Qbd QeY Qai Qb5 QJ Qpe QN QG Qa3 QdJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmQ HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>YeZ x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (YuC(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YhCh(codes:list N) (head:state 64 HostMemory.HostMemory)lower:Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->clock b=lower ->Y0h head a b ->~YeuT a -> ~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->clock b=lower ->Y0h head a b ->RH a ->~Ynd a(w2n op) ->List.In(w2n op)codes -> (~Yk3 op ->w2n op<>64 ->w2n op<>92 ->~Yden a op ->~Yfd a op -> (forall ev,YF a ev ->Ybn a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->~Yf6E a op ->~Yfd a op ->W b)).
End Residual.
Definition YhCi:list N:=[84;85;93;240;241;242;244;245;250;255].
Theorem YhCj input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->lower<=edge ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrc head edge -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->edge<clock x ->Yb7 x tx/\Ye2 bs tx msg fence first x) ->YhCh bs pl rows n bo arr tx log builder msg fence first YhCi head edge ->YhCe bs pl rows n bo arr tx log builder msg fence first head edge.
Proof.
intros D start main builder Sys Path U P Time Floor Order Le Prior Credit Snap(Clean&Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem _ _ _ _ _.
assert(Act:w2n op=71 ->YuC bs pl rows n bo arr tx log builder msg fence first b).
{ intro Code.
pose proof(Ygx3 start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
destruct Origin as(x&y&Pr&On&_&_&Frame&_&_&Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields&Targets).
unfold w2w in Fetch;rewrite Code in Fetch.
refine(Yh5R input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Path Hit U P Time Floor Order _(Yog bs tx msg fence first x a Frame Targets)Funding Read Fetch Run).
apply(Yih x a tx Fields);intros spec I;unfold Yl;now rewrite(f_equal(@memory 64 _)Frame:memory a=memory x). }
split.
- intros A B C E F0[Eq|Rest]Stack;[exact(proj1(Act(eq_sym Eq)))|].
exact(proj1(Dispatch a b op Hit Fetch Run End Origin Read Mem Rest)A B C E F0 Stack).
- intros Ix A B C E F0[Eq|Rest];[exact(proj2(Act(eq_sym Eq)))|].
exact(proj2(Dispatch a b op Hit Fetch Run End Origin Read Mem Rest)Ix A B C E F0).
Qed.
End Qbuv.
Module Qbuw.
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
Import QbYM Qbaf QT QU Qf6 QdZ QaF Qao QaG QaU Qfs QQ Qbd Qaz QJ Qab Qaj QsB QgH QN QKi Qap QfN Qbr3.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma YhCk {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:List.In op YCf ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ye9 ev rec addr ->let Q:=Yh4Y bs pl rows n bo arr tx log builder msg fence first a in(forall h y r,reached main start(Yh(YuQ op))h ->Yj h=Yj a ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->Q y/\cellP y ev rec addr(memory a addr)) ->evaluate(Yz,a)=(None,out) ->Q out/\YF out ev/\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x/\cellP x ev rec addr(memory a addr) ->Q y/\cellP y ev rec addr(memory a addr)).
{ intros x y SF(I&St);split;[exact(Yh4c bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(cellP_data x y ev rec addr _(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z/\cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en z op _ _ ret(YG6 op Byte)(YG5 op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en z op _ _ exn(YG6 op Byte)(YG5 op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaC YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(I& ((E&_) &_) &_&Same).
exact(conj(Yh4c bs pl rows n bo arr tx log builder msg fence first a z(set_locals(locals a)z)eq_refl I)(conj E Same)).
- destruct(Act z _ Run eq_refl)as(Qz& ((Ez&Cz&Bz&Sz) &_) &_&Same).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yux entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
destruct(YoY entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(KeysEv&Keep).
split.
2:{ split.
- unfold YF;rewrite(f_equal globals End:globals out=globals u),KeysEv by(now left);exact Ez.
- rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same. }
apply(Yh4c bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(Yh4d bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+intros key I;apply Keys;apply in_or_app;now left.
+intros loc Hi;apply Words;lia.
Qed.
End Qbuw.
Module Qbux.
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
Import QaC QZ QT Qaa Qit Qbi QaK QN Qat Qau QaT Qae Qbr2 QhV Qbb Qay Qab Qfk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YhCl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s ->YS bs pl rows n bo arr tx log builder fence first reg len ->w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->Yh4T s t bs tx msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Group&_)H D B Own Before After Keep base off P.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
split.
- unfold Yl;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(YeU s t h r Tr D B).
pose proof(Yh4X s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b size Seg)as(_&_&End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold YC in Cell;unfold YU in Apart;apply Keep;lia.
Qed.
Lemma YhCm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YD bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yh4T s t bs tx msg.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp&old&fresh&warm&H&_).
refine(YhCl s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
End Qbux.
Module Qbuy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QbbF Qas QZ QT QU Qvx QaE QQ Qac QJ QgT QbLk QkY QaK QN QG Qay QaT Qbr2 QbrJ Qbux Qit.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhCn {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbL s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YD bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yh4T s t bs tx msg.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases Post.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEG QG.entry_call start s t hp log tab(YD bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgVg s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Yh4U s en t bs tx msg(YhCl s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yh4U en fin t bs tx msg _(Yh4W fin t bs tx msg Ft)).
refine(Yh4z en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen(Ycs t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)ltac:(cbn;auto 10)eq_refl Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YD bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(Yfqr QG.entry_call start s t hp log tab(YD bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Yh4V s t bs tx msg(f_equal fst Same)Dom Byte).
+destruct(YgVg s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Yh4U s en t bs tx msg(YhCl s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yh4U en fin t bs tx msg _(Yh4W fin t bs tx msg Ft)).
refine(Yh4z en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen(Ycs t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)ltac:(cbn;auto 10)eq_refl Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End Qbuy.
Module Qbuz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbr2 QFj Qbuy QbNe Qas QU QL7 Qw5 Qvx QgY QaE QQ Qko Qaf Qaq QbLq QJ QgT QaK QN QG Qay QaA QanD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem YhCo {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=YfwP::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YD bs) ->YbL u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yh4T u t bs tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y5g _ _ _ _ _ Call))). }
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeVT u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(YfwO u f YfwP rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcX u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(Yh4U u en _ bs tx msg(Yh4W u en bs tx msg eq_refl)_).
refine(Yh4U en z _ bs tx msg _(Yh4W z(empty_locals(set_locals(locals u)z))bs tx msg eq_refl)).
refine(YhCn start en z bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycs(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qko.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVV)as ->.
destruct(Yfqx false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVW)as ->.
right;exact(conj Visit Body).
Qed.
End Qbuz.
Module Qbv0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbw Qbc QaD Qbr2 Qbux QFj QbNg QbIQ QbFK Qbuz Qey Qas QT QU Qxv Qec Qv8 Qvx QnJ QgY QaE QQ Qa9 Qax Qac QIA Qko QJ QgT QY QaK QN SiteTracker QG Qay Qby QH0 Qae Qad.
Import QCO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Theorem YhCp {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in let P:=fun s=>YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YBq e ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YBq,e)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yh4T e t bs tx msg.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YBq Yh guestFn_set_transient_storage body]in Run.
destruct(Yxv YBq e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgY.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVZ)as ->.
destruct(YjT(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YFJ(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YD0 e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YhCm e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia) (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YD bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-Yh4T _ ?last _ _ _=>pose proof(Ycs last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;refine(Yh4U e t2 last bs tx msg _(Yh4W t2 last bs tx msg eq_refl))end.
destruct(Yfgj _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(Yh4U e x2 t2 bs tx msg Pair2 _).
exact(YhCo start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yeb _ _ _ _ _ _ _ _ Yez D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdX(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeTF _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoU in D.
injection D as<-;injection E as<-;apply YeKy;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YxE x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with|-Yh4T _ ?last _ _ _=>pose proof(Ycs last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;refine(Yh4U e t4 last bs tx msg _(Yh4W t4 last bs tx msg eq_refl))end.
assert(K5:Ya x5(strlit "k")(YD bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Yh4U e x2 t4 bs tx msg Pair2 _).
refine(Yh4U x2 x5 t4 bs tx msg _ _).
+pose proof R2 as(_& (_&_&_&_&_&RM2&_) &_).
pose proof R5 as(_& (_&_&_&_&_&RM5&_) &_).
refine(YhCl x2 x5 bs pl rows n bo arr tx log builder msg fence first h log YP RM2 _(eq_trans D5 D4') (eq_trans B5 B4)ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After(fun a E _=>Keep a E)).
unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+exact(YhCo start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qbv0.
Module Qbv1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qk1 QeU Qbc QbYM QbYo QbNk QtO QNq QbNi Qbaf QFj QbIP Qbv0 QbNh QbIS QbOC QbIR Qas QZ QT Qa2 QDD Qvx Qaa Qao QEJ QgY QaE QaU Qfs QrD QQ Qa9 QzB QfO Qac QdK Qko QJ Qaj QfM Qb5R QY QN Qat QyK SiteTracker QG QLm Qkj Qay Qby Qae Qad.
Import Qbr2 Qbr3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhCq {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:let builder:=BuilderKeyBuffer buf in let Q:=fun x=>YbL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCL ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx -> (forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab) ->scratchStart<=w2n rec ->(YmS ev rec addr/\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->Yh4Y bs pl rows n bo arr tx log builder msg fence first h t/\cellP t ev rec addr(memory h addr).
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YC tx 72(tx+n2w 64)%w)by(unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfy6 bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YC in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\Yh4Y bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,Yfy6 bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ exact(Yh4e bs pl rows n bo arr tx log builder msg fence first h x y(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x)))))PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(YzC x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_& (_&_&_&_&_&RM0&_) &_).
pose proof(Yh4Z bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
refine(Y3g(Yh guestFn_op_tstore)h P Move YMi _ M tstore_checked r t(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YMi in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAl f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YEH _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ refine(Yh4d bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
intros name I;apply Keys;cbn in I|-*;tauto. }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YDC _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YxE x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbK key 7 f((proj1(forallb_forall _ _))Check f(YCs f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxk guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGL;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7M x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+pose proof(Y7M x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(proj1 PairX)as(top&_&_&_&Ptr&_).
refine(Yh4a bs pl rows n bo arr tx log builder msg fence first h x z PairX(Yh4b bs pl rows n bo arr tx log builder msg fence first x z top(proj1 PairX)RMz Ptr D B _)).
intros;apply Words;right;lia.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YPK x z ev rec addr _ Fr Gap(proj2 Clear)Current(YKQ x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeVi h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(Yfgl h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YPK x z ev rec addr _ Fr Gap(proj2 Clear)Current(YKQ x z ev rec Fr Gap(Yfgh x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:YeY(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QyK.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVj)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ At))as Hit.
destruct(YfwS start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qko.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfy7 bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcX x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
refine(Yh4a bs pl rows n bo arr tx log builder msg fence first h x z PairX(conj RMz _)).
refine(Yh4U x en z bs tx msg(Yh4W x en bs tx msg eq_refl)_).
exact(YhCp start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qko.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(YcX x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qbv1.
Module Qbv2.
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
Import QZ QT Qit QN Qau QaT Qab QcN Qbr2 Qbr3 QeY QaL Qbu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YhCr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yh4Y bs pl rows n bo arr tx log builder msg fence first s t ->memaddrs t=memaddrs s ->YeZ s bs pl rows n bo arr tx log builder msg fence first ->YeZ t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R&P)Dom((_& (hc&c&_&Sc&Rc&Wc) & (ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &O).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,Y0i bs tx msg base off ->Yao s base off(Yq r) ->YaR s h r ->Yao t base off(Yq r) /\YaR t hp r).
{ intros base off h r Kind(Addr&Slot)Tr.
destruct(P base off Kind)as(E&Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite<-E in Slot.
pose proof(Yh4X t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
split;[split;[now rewrite Dom|exact Slot]|exact(conj(proj1(proj1 Group r I))(proj2 Post))]. }
split.
- split;[exact R|];split;[|split].
+destruct(Move tx 40 hc c ltac:(unfold Y0i;auto 6)Sc Rc)as(S&T).
exists hp,c;exact(conj H(conj S(conj T Wc))).
+destruct(Move tx 8 ha a ltac:(unfold Y0i;auto 6)Sa Ra)as(S&T).
exists hp,a;exact(conj H(conj S(conj T Wa))).
+destruct(Move bs 72 hb b ltac:(unfold Y0i;auto 6)Sb Rb)as(S&T).
exists hp,b;exact(conj H(conj S(conj T Wb))).
- destruct(P msg 152 ltac:(unfold Y0i;auto 6))as(A&_).
destruct(P msg 160 ltac:(unfold Y0i;auto 6))as(B&_).
unfold Yl in A,B;unfold Qaje.ordered_message_handles,Y8 in*;now rewrite A,B.
Qed.
End Qbv2.
Module Qbv3.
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
Import QaC QZ QT Qit QN Qau QaT QbC Qab Qbr2 Qbr3 Qbu Qb0 QdH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YhCs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:Yh4Y bs pl rows n bo arr tx log builder msg fence first s t -> (forall i,i=168 \/i=176 ->Yl t ev i=Yl s ev i) ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ydh t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(R&P)Keep(RM& (hp&A&B&Sa&Sb&Ta&Tb&Sep) &La&Lb).
destruct(P msg 152 ltac:(unfold Y0i;auto 6))as(Ma&Ha).
destruct(P msg 160 ltac:(unfold Y0i;auto 6))as(Mb&Hb).
pose proof(Keep 168(or_introl eq_refl))as Ea.
pose proof(Keep 176(or_intror eq_refl))as Eb.
unfold Yl in Ma,Mb,Ea,Eb.
split;[exact R|];split.
2:{ unfold Ybh,Y8 in*;rewrite Ea,Eb,Ma,Mb;auto. }
exists hp;split;[unfold Y8;rewrite Ea;exact A|].
split;[unfold Y8;rewrite Eb;exact B|].
split;[exact Sa|split;[exact Sb|]].
pose proof RM as(_&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&_&W&_).
assert(WordAt:forall spec,List.In spec message_access_rows ->Yl s msg(record_offset spec)=Word(Y8(memory s)msg(record_offset spec))).
{ intros spec I;destruct(Ybq _ _ _ _ spec W I)as(pre&q&rest&E& ((_&Slot) &_)).
unfold Yl in*;unfold Y8;now rewrite Slot. }
split.
- apply Ha;[rewrite A,La;exact(WordAt(Build_record_table 152 20 24 4)ltac:(now left))|exact Ta].
- split;[|exact Sep].
apply Hb;[rewrite B,Lb;exact(WordAt(Build_record_table 160 52 56 4)ltac:(right;now left))|exact Tb].
Qed.
End Qbv3.
Module Qbv4.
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
Import QbYM Qbuw QFj Qbv1 Qas QZ QT Qag QYJ QdZ Qwi QSn QKo Qayw Qayv QDD QJl Qvx QaF Qaa Qao QaG Qayy Qzy QaE QaxN Qfs QQ Qbd Qac Qai Qcn Qaf Qc4 QJ Qaj QY QaxM QN QG Qkj QaT QdJ Qbr3.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YhCt input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya7 s ev rec ->Yb7 s tx ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) -> (YmS ev rec addr/\w2n rec<=w2n addr) ->Ye9 ev rec addr ->cellP s ev rec addr(memory s addr) ->Yh4Y bs pl rows n bo arr tx log builder msg fence first s t/\YF t ev/\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields Rows Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeW9 input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YLM input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(YhCk main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 9)Path Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiI s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YhCq start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)as(Reg&Cy).
split;[|now rewrite Mem in Cy].
exact(Yh4a bs pl rows n bo arr tx log builder msg fence first s h y(Yh4Z bs pl rows n bo arr tx log builder msg fence first s h R Eq)Reg).
Qed.
Theorem YhCu input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Y3z s ev rec ->Yb7 s tx ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->forall i,i=168 \/i=176 ->Yh4Y bs pl rows n bo arr tx log builder msg fence first s t/\YF t ev/\Yl t ev i=Yl s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call slot Where.
set(x:=(ev+n2w slot)%w).
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+slot)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>slot ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YmS ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Ye9 ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YhCt input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x D M Base Sys Path Time U P After Fr Gap Lo(proj1 Sx)Fields Rows Fetch Call(conj Cls RxBound)Hd Cell).
Qed.
End Qbv4.
Module Qbv5.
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
Import QbYM Qas QZ QT Qwi QDD Qvx QaF Qao QaG QaE Qfs QQ Qbd Qai QJ QN QG Qkj QaT QdJ Qbr3 Qjl Qbv2 Qbv3 Qbv4 QbXz.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YhCv input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Y3z s ev rec ->Yb7 s tx ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->YuC bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows(Ix&child&r&a&b&_&_&_& (St&L))Fetch Call.
pose proof(proj1 Sx)as(E&R&_).
destruct St as(E' &R' &_);unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(YhCu input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items D M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call)as Access.
pose proof(proj1(Access 168(or_introl eq_refl)))as Post.
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_).
exact(YhCr s t bs pl rows n bo arr tx log builder msg fence first Post Dom Ix).
- exists ev,rec,a,b;split;[exact Fr|split;[exact Lo|split;[exact Gap|split]]].
+assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
destruct(YgPE input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first(n2w 0)address lo items D M Base Sys Path Time U P After Fr Gap Lo(proj1 Sx)Floor Rows Fetch Call)as(_&_&_&_&Live).
exact Live.
+exact(YhCs s t bs pl rows n bo arr tx log builder msg fence first ev a b Post(fun i I=>proj2(proj2(Access i I)))L).
Qed.
End Qbv5.
Module Qbv6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd Qbms Qgx QeQ Qbuu FrameIterationWork Qa4 Qbq QaR Qa3.
Import QbTj Qjl Qas QZ QT Qaw Qah QQ QaH Qbz Qbd Qai QJ QY QN QG QdJ Qab Qbuv Qbv5 QFj QDp QaE.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Definition YhCw:list N:=[84;85;240;241;242;244;245;250;255].
Lemma YhCx i:List.In i YhCi ->i<>93 ->List.In i YhCw.
Proof. unfold YhCi,YhCw;cbn[List.In];intros H Ne;assert(93<>i)by congruence;tauto. Qed.
Theorem YhCy input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=edge ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrc head edge -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->edge<clock x ->Yb7 x tx/\exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhCh bs pl rows n bo arr tx log builder msg fence first YhCw head edge ->YhCh bs pl rows n bo arr tx log builder msg fence first YhCi head edge.
Proof.
intros D start main builder Sys Path U P Time Before After Le Prior Credit Snap(Clean&Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)93)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(YhCx _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Ygx3 start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
destruct(YYz start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path Hit Time Funding)as(_&_&root&stack&ev&rec&tail&l&N&X&C&Buf).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof Read as(_&child&r&aa&ak&_&Low&_& ((_&R&_) &_)).
pose proof(proj1(proj1 X))as(_&Cur&_);rewrite Cur in R;injection R as<-.
destruct Origin as(x&y&Pr&On&_&_&Frame&_&_&Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields&kb&ws&item&items&_&_&_&_&_&_&Rows).
unfold w2w in Fetch;rewrite Code in Fetch.
assert(Fa:Yb7 a tx).
{ apply(Yih x a tx Fields);intros spec J;unfold Yl;now rewrite(f_equal(@memory 64 _)Frame:memory a=memory x). }
pose proof(YhCv input ctxt s0 k sys a b ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items D M Base Sys(reached_trans _ _ _ _ _ _ Path Hit)ltac:(destruct(evaluate(main,sys))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);cbn in Time;lia)U P After Fr Gap Low(proj1 X)Fa(YcX x a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Frame Rows)Read Fetch Run)as(Ix&Warm).
split;intros;assumption.
Qed.
End Qbv6.
Module Qbv7.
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
Import Qjo QbZu QbIN Qas QDX Qjm Qb0 QZ QT QEr QxH Qec FirstDirectRows QCF Qw5 QDD QE9 Qao QIR QQ Qa9 Qg7 QnO Qbb Qax QaB QJ Qab Qbu QaK QN Qat Qau SiteTracker Qay Qby QH0 QaT Qa8 QaA.
Import QCO Qbr5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qbux QbrO QbjZ.
Lemma YhCz {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->Yam c bs pl rows n bo arr tx log builder msg fence first ->YbG c msg ->Ypp origin c bs tx msg ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Ypp origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Rx Warm0 Reads Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCg in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBf c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi2 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWw x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y9c x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yha z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YV8 e hp fl ev msg old fresh warm a b _ Wm Gr(Yi2 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yl e msg 160=Word(Yq b))in Field.
pose proof Layout as(_&_&_&_&TF&FM&MF&FH&_).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(WarmOrder:YbG e msg).
{ apply(Yr1 c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold YC in Cptr;lia|exact Warm0]. }
rewrite<-Tb in T.
assert(Final:Yj(YcU c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
apply(pinned_frame origin u2 _ bs tx msg Final).
refine(Yh57 origin e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b(YD bs)_ v2 Layout _ Tb2 _ Me T K V Run2 _).
- apply in_or_app;right;rewrite Warm;right;now left.
- apply(YgqS e hp b _ Tb2).
destruct WarmOrder as(A&B).
unfold Y8 in B;unfold Yl in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yq b))in B.
rewrite Wb0;lia.
- apply(pinned_frame origin z1 e bs tx msg eq_refl).
exact(Y8C origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1 Rz1(YhCm c1 z1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order) (proj2 Order)G1 D1 B1 U1 Rc1)D1(pinned_frame origin c c1 bs tx msg eq_refl Reads)).
Qed.
Lemma YhD0 {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG c msg ->Ypp origin c bs tx msg ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Ypp origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Prefix.
refine(YhCz origin c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v M Fr Ev Sk Car Links Order _).
destruct Prefix as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay.
Qed.
End Qbv7.
Module Qbv8.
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
Import QEg Qjo QbZu QNq QbIN QbNj QbIO QbIP Qas QT QxH FirstDirectRows QCF Qw5 QDD Qaa Qao QgY QdH QQ Qa9 Qg7 QnO Qbb Qac QjF Qaq QJ Qab QaK QN Qau SiteTracker Qay Qby QaT Qa8 Qad.
Import QCO Qbr5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qbv7 Qbr3 Qbux.
Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)).
Hypothesis Order:Yal bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.
Local Abbreviation Cx:=(fun x:state 64 F=>YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YhD1(origin x y:state 64 F)site f args body ls rt v:lreach(Yh guestFn_op_sload)h site x ->YN site f args ->YHc f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->Cx x ->YbG x msg ->Yam y bs pl rows n bo arr tx log builder msg fence first ->Ypp origin x bs tx msg ->Ypp origin y bs tx msg.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Ry Reads.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YHc in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
pose proof(YVF h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Yfge h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
exact(YhD0 origin c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb Mx Fr Ex Sx(Yi2 x c fl ev a' b' eq_refl Car)L Order(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Warm(pinned_frame origin x c bs tx msg eq_refl Reads)Run). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/YdV x y(w2n kb)32 \/YdV x y(w2n(YD bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YVa x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
destruct(YLO c y v(YD bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QDD.charge_lookup)as ->.
destruct(YI6 c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W).
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&top&o&f' &w&Lay&_);exists top,o,f',w;exact Lay. }
pose proof Rx as(hp&_&_&_&H&_&Lim&_).
refine(Y8C origin x y bs pl rows n bo arr tx log builder msg fence first Rx Ry _ D Reads).
destruct W as[W|[W|W]].
- refine(proj2(Yh4b bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;lia.
- refine(proj2(Yh4b bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;right;lia.
- exact(YhCm x y bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl D B W Rx).
Qed.
End Prelude.
End Qbv8.
Module Qbv9.
Import QCO.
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
Import QeF QbUb QZ QT QU FirstDirectRows Qw5 Qao QQ Qg7 QgT Qab QaK QN Qau QaT QbC Qa0.
Import Qbr2 QbrJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Lemma YhD2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->Ya s(strlit "k")key ->evaluate(Yec 24 "k",s)=(None,t) ->Yh4T s t bs tx msg.
Proof.
intros G M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t(record_offset row) "k" tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
refine(Yh4U s en t bs tx msg(Yh4W s en bs tx msg Entry)_).
refine(Yh4U en fin t bs tx msg _(Yh4W fin t bs tx msg Exit)).
refine(Yh4y en fin bs pl rows n bo arr tx log builder msg fence first row(Yq item)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Member ltac:(discriminate)ltac:(discriminate)SlotE Me T _).
left;exists key,(n2w 1);exact(conj K(conj V Body)).
Qed.
End Qbv9.
Module QbvA.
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
Import QzT Qb8t Qb9e Qb9Q Qas QT Qaw Qb9c Qb9F QSD Qan Qvx Qah QaE QQ QcY Qac Qai Q6U QJ Qcv QY QN Qat QG Qb9d QasH QaT QZ Qaa Qbr5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhD3 origin input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf3Z s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n pl ->YFT s X ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ypp origin s bs tx msg ->Ypp origin t bs tx msg.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time(Idx&Pins).
pose proof Rs as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yac _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yh2 Ycu s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(J:24<=YP)by(vm_compute;discriminate).
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(W:forall b len a,X b len ->YC b len a ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(Yf3Y input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(Keep:forall a,Yf3N s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a).
{ intros a I.
assert(Fp:Yea6 s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r&b&len&Rw&Sg&C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(Yf2Y s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B.
destruct I as[C|[C|[C|[C|(r&b&len&Lr&Sg&C)]]]].
+apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W log YP a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+destruct(Yf3X s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb&Sz&Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
}
pose proof RM as(h&os&fs&ws&Lay).
pose proof(proj1 Lay)as H';pose proof(eq_trans(eq_sym H)H')as Eq;injection Eq as<-.
assert(Frame:forall a,Yf1L s bs tx msg os fs ws a ->memory t a=memory s a).
{ intros a I;apply Keep;destruct I as[C|[C|[C|(r&b&len&Ir&_&Sg&C)]]];[now left|right;now left|right;right;now left|].
do 4 right;exists r,b,len;split;[|auto];exists hp,os,fs,ws;split;[exact Lay|split;[exact Ext|apply List.in_or_app;now right]]. }
split.
- exact(Yf1P s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws Lay P(proj1 Span)D Byte Idx Frame).
- intros off I;rewrite<-(Pins off I);unfold Yl;apply Frame;right;right;left.
unfold YC;destruct I as[->| ->];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbvA.
Module QbvB.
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
Import QbNs QEg Qjo QbNO QgL QbNN QzT QbhI QbhO QbhJ Qui QFj QbNw QbNz QbNg QbNy QbFM QbO4 QbFK Qas QT QEr QU Qbe Qec FirstDirectRows Qw5 Qan Qvx Qao QgY QaE Qno QQ Qa9 Qac Qai Q6U Qgv QJ QbX Qab QY QN SiteTracker QG Qay QbO9 Qby QH0 Qd3 QaA.
Import Qbux Qbv9 QbrL QbvA Qbr5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YhD4 {F}(origin head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->Ypp origin c bs tx msg -> (forall before last,reached YfV c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Ypp origin before bs tx msg ->Ypp origin last bs tx msg) ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->Ypp origin t bs tx msg.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ya mid(strlit "addr")addr/\Yhe mid bs addr/\YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\(G mid/\R mid) /\Ypp origin mid bs tx msg).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCg)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- split.
{ pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yglw c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
exact(Ygly x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs) (Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yio z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaT _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
+pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfx3 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark).
+assert(Post:G mid/\R mid).
{ refine(Yfx1 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
split;[exact Post|].
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx)as Rx.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mid(proj1 Post))as Ry.
refine(Y8C origin x1 mid bs pl rows n bo arr tx log builder msg fence first Rx Ry(YhD2 x1 mid bs pl rows n bo arr tx log builder msg fence first(YD bs)Rx Mx(YaT _ _ _)Mark) (proj1(evaluate_invariants _ _ _ _ Mark))_).
apply(pinned_frame origin z1 x1 bs tx msg eq_refl).
exact(Y8C origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1(Yha x1 z1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl) (YhCm c1 z1 bs pl rows n bo arr tx log builder msg fence first BL(proj2 Order)G1 D1 B1 U1 Rc1)D1(pinned_frame origin c c1 bs tx msg eq_refl Idx)).
}
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid&last&L&End&Close&A&Km&Cm& (Gm&Rm) &Im).
apply(pinned_frame origin last t bs tx msg Close).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfxz YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(pinned_frame origin mid last bs tx msg Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(YgmJ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(pinned_frame origin done_ last bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:Ypp origin marked bs tx msg).
{ exact(Yh51 origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked(proj1 W)) (Yio mid mark bs addr Entry Km)Mk K Write(pinned_frame origin mid mark bs tx msg Entry Im)). }
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yio mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read);[|exact(pinned_frame origin marked before bs tx msg Next Ik)].
assert(Bound:clock(snd(evaluate(YfV,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YhD5 origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->G c ->R c ->Ypp origin c bs tx msg ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ypp origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YhD4 origin head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(YhD3 origin input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End Ib).
- destruct KeyOrd;lia.
- apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfww before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbvB.
Module QbvC.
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
Import QEg Qjo QbNO QbZl QzC QzT QbhI QbhN Qui QbNE QbNv QFj QbNw Qh1 Qas QZ QT QU Qan Qvx Qao QaE QdH QQ QbM Qa9 Qac Qai Qaq QJ QbX QY QN SiteTracker QG Qay Qby Qd3 Qad.
Import Qbr5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QbvB.
Theorem YhD6 origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ypp origin x bs tx msg ->Ypp origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep Gh Rh At Here En Run Time Reads.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YgmF head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgTV h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(Yfwu h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(Yfwv x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
exact(YhD5 origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) (pinned_frame origin x c bs tx msg eq_refl Reads)Run Time).
Qed.
End QbvC.
Module QbvD.
Import QcY Qd1 Qau Qb9e.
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
Import Qk1 QeU Qbc Qjo QbNO QbZl QtO QzC QNq QbNi QzT QbhI QbhN Qui QbNE QbNj QbIT QFj QbNw QbIP QbOC Qh1 Qas QZ QT Qa2 Qan Qvx Qao QaE QaU QdH QQ QbM Qa9 QzB QfO Qac Qai QdK QJ QbX Qaj Qb5R QY QN SiteTracker QG QLm Qay Qby Qae Qd3 Qad.
Import Qbr5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QnO QbhQ QdJ Qbr3 QbNN Qbv8 QbvC QbhL.
Theorem YhD7 origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yav(YKr pl)cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yid h ev rec ->YQ0 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->YbG h msg ->Yb7 h tx ->Ypp origin h bs tx msg ->Ypp origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Warm Fields Reads.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfgq h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y:state 64 HostMemory=>Ypp origin y bs tx msg).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx&Gx&Rx).
assert(Op:YlS x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(YPt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
split;[|exact(conj Gy(YzC x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx))].
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head y Gy)as B.
pose proof A as(top&_&_&_&H&_).
refine(Y8C origin x y bs pl rows n bo arr tx log builder msg fence first A B(proj2(Yh4b bs pl rows n bo arr tx log builder msg fence first x y top A B H Dom Byte _))Dom Hx).
intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(Y3g(Yh guestFn_op_sload)h Q Move YOZ _ M sload_checked r t(conj Reads(conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Yaa _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YOZ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAl f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YEH _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
assert(Gz:G z).
{ refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbK _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCs f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(hp&_&_&_&H&_&Lim&_).
refine(Y8C origin x z bs pl rows n bo arr tx log builder msg fence first A B(proj2(Yh4b bs pl rows n bo arr tx log builder msg fence first x z hp A B H Dom Byte _))Dom LiveX).
intros loc L E;apply LowW;exact(N.le_trans _ _ _ E Lim). }
split;[exact Gz|].
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YxE x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbK key 7 f((proj1(forallb_forall _ _))Check f(YCs f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(YgmD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(top&_&_&_&H&_).
refine(Y8C origin x z bs pl rows n bo arr tx log builder msg fence first A B(proj2(Yh4b bs pl rows n bo arr tx log builder msg fence first x z top A B H Dom Byte _))Dom LiveX).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:YeY f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(YgmR input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yaa _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia))as(Keep&Rest).
split;[|exact Rest].
exact(YhD6 origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yaa _ _ _ _ L))Slot Ptr Cell Key Cache Sep Gh Rh Visit Here En Body ltac:(lia)LiveX).
+assert(Allowed:YHc f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(YgmE head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
destruct(Ygm8 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x site f args(fun q u L=>All q u(Yaa _ _ _ _ L))Cache Warm Fields Visit Here(or_introl Allowed))as(_&Wx&_&Cx&_).
exact(YhD1 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL origin x z site f args body ls rt v Visit Here Allowed En Body(proj1 Current) (All _ _ At)Cx Wx(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)LiveX).
Qed.
End QbvD.
Module QbvE.
Import Qb9f QbOH Qno.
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
Import QbNB QEg Qjo QbNO QbZl QzC QzT QBe QbhI QbhN Qui QbNE QbN8 QFj QbNw QbN7 QbIa QbIb QbIZ Qas QZ QT Qag QYJ Qe0 QSn Qayw Qayv Qan Qvx QaF Qao Qzy QaE QaxN QdH QQ QbM Qac Qai Qcn Qaf Qc4 QJ QaV QbX Qaj QY QaxM QN SiteTracker Qds QG Qay Qby Qd3.
Import Qbr5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qb8t Qbr3 QbvD QnO QdJ QbhQ.
Theorem YhD8 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->(exists p,reached main sys p head) ->(YNI start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Yhe s bs target ->Ya6 start ws ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->Ylc pl bs msg cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YbG s msg ->Yb7 s tx ->YLD s bs tx msg ->Ypp s t bs tx msg.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run Warm Fields Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
destruct HeadPath as(phead&AtHead).
pose proof(Yka input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YBW pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=Ypp s t bs tx msg).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name YmU ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YVn x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya7 t ev rec).
2:{ destruct Result as(Rt&Qt&St);exact(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(YfvP Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:YfvB start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(YgmF head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Yaa _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(YfZ0 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(YfvD input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfus start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfh5 start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfh8 input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(Yfup input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfh3 input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(YgmS input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(Yio s h bs target Eq Account)Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End)as(Reserve&Ry&Bank).
assert(Wh:YbG h msg).
{ apply(Yr1 s h msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). }
assert(Fh:Yb7 h tx).
{ apply(Yih s h tx Fields);intros;unfold Yl;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). }
pose proof(YhD7 s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(Yio s h bs target Eq Account)Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End Wh Fh(pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl))))as ReadY.
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
pose proof(Yh4d bs pl rows n bo arr tx log builder msg fence first y y t(Yh4Z bs pl rows n bo arr tx log builder msg fence first y y RM eq_refl)Dm Byte ltac:(intros name I;apply Keys;cbn in I;cbn;tauto)Words)as(Rt&Peers).
exact(Y8C s y t bs pl rows n bo arr tx log builder msg fence first RM Rt Peers Dm ReadY).
Qed.
End QbvE.
Module QbvF.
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
Import extra.
Import QzC QbaR QbaS QDp Qas QZ QT QYJ QdZ Qe0 Qan QaF Qaa Qao Qfs QdH QQ Qai QJ QN QG Qkj Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhD9 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->forall i,i=168 \/i=176 ->Yl t ev i=Yl s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R K Layout Fetch Call i I.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
unfold Yl;set(x:=(ev+n2w i)%w).
pose proof(proj1 Live)as Sx.
pose proof(YcS s ev rec Sx)as Lo.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->j<>i ->x<>(ev+n2w j)%w)by(intros j J Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YmS ev rec x)by(split;[right;lia|intros j J;apply Ne;cbn in J;lia]).
assert(Hd:Ye9 ev rec x)by(split;[intros j J;apply Ne;cbn in J;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YgUR input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End QbvF.
Module QbvG.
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
Import QaC QbU8 QbUF Qba6 QbUL QbUK QbUG QZ QU QPq QQJ QKh Qvx Qaa QaE QaxR QQ Qcy QaK QN Qat Qau QGL Qb9O QaT Qae QbC Qa0 Qfk Qad Qbr2 QgL QbaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhDA {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:mapped s ->YbL s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YG3 s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Ycj s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->Yh4T s t bs tx msg.
Proof.
intros M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_&_&Block&Tx&Warm&G&ND&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Finish:forall stop,Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy -> (forall b len a,owns b len ->YU b len log YP ->YC b len a ->memory t a=memory s a) -> (forall q b len a,List.In q active ->Yq q<>Yq outer ->YV q b len ->YC b len a ->memory t a=memory s a) ->Yh4T s t bs tx msg).
{ intros stop Pt Align Grow Keep Peer.
unfold active in*.
rename G into Group.
set(sp:=Build_record_table 32 20 24 8).
assert(Sp:List.In sp tx_rows)by(unfold sp;cbn[tx_rows List.In];tauto).
destruct(Ybq _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
assert(Id0:Yq outer=Yq item).
{ pose proof(proj2 Slot)as So;pose proof(proj2 Sl)as Sq;change(Yl s tx 32=Word(Yq item))in Sq;congruence. }
intros base off P;split.
- unfold Yl;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+apply(Keep bs 80);[left;left;left;auto|left;lia|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros h r ReadSlot Tr;apply(YeU s t h r Tr D B).
pose proof(Yh4X s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P ReadSlot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Distinct:Yq item<>Yq r).
{ destruct Loc as[Old|[(Fresh&spec&Member&E& ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(YOF _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2(map Yq(old++pre0))(map Yq rest0)(Yq item)Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ change(record_offset sp)with 32;destruct P as[(Q&_)|[(_& [A|A])|(Q&_)]];try rewrite Q in*;lia. }
destruct(Ybq _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
rewrite map_app in ND;pose proof(proj1(YOF _ _ ND))as Dist;rewrite map_app in Dist.
apply(Yf3E s tx _ _ Tx(proj2(YOF _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yq(old++pre0))(map Yq(rest0++warm))(Yq item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell;refine(Peer r b len a I _ Seg Cell);rewrite Id0;exact(not_eq_sym Distinct). }
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeXK s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YUD outer active).
assert(Group:Ydd s hp owns(outer::(items++rest))).
{ apply(YxQ s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YsT _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yq outer<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YsT _ _ _)I0)))]. }
assert(Width:Yau outer=20).
{ destruct(Ybq _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yq outer=Yq q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yl s tx 32=Word(Yq q))in Sq;congruence).
rewrite(Ya9 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+destruct(YgHl s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro(YgUA s bs tx msg fence first hp outer target Created(proj2 Slot)H Ro)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YsT;auto.
+destruct(YgHl s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro(YgHr s tx hp log kb outer registry target Live Early)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YsT;auto.
+destruct(YgTv s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro High ltac:(lia)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YsT;auto.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yq r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya9 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YUD r items).
assert(Group:Ydd s hp owns(r::(rest++active))).
{ apply(YxQ s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YsT _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yq r<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YsT _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeJ7 s hp kb r Al Tr Earlier)as Q.
destruct(YgHX s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&Aln&Grow&Id&_&_&Gt&Keep&Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End QbvG.
Module QbvH.
Import QcY Qd1.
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
Import QbVB QbUS QzT Qui QbUG QFj QbTz Qas QT QU Qan Qvx QaE QQ QbM QtS Qn9 Qb9j Qac Qai QJ Qab QY QN QG QGL Qd3 QbNN Qau QaQ QbaI QbrM Qbr5 QbvG QbkY Qm2 Qeh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YhDB origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->account_key_phase true s tx target ->Yfn s bs target ->Ypp origin s bs tx msg ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YF7 s ->YF7 en) /\Ypp origin en bs tx msg/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YG3 en tx prior log kb address lo items hp outer registry count/\ evaluate(Yru,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Pins Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHL s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(YcX x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgI5 input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase) (YiX s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Ypp origin after bs tx msg).
{ exact(Yh54 origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(account_key_phase_frame true s account tx target Entry Phase) (YiX s account bs target Entry Block)Arg(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables)) (pinned_frame origin s account bs tx msg Entry Pins)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgHm head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(pinned_frame origin after x bs tx msg E Save)|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YhDC origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yb2 y bs tx ->YcG bs target ->Ypp origin y bs tx msg ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->G z/\Ypp origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
assert(Keys:account_key_phase true y tx target/\Yfn y bs target).
{ destruct Position as[Early|Hi].
- exact(YgUE y bs pl rows n bo arr tx log builder msg fence first target(Yqf y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy))) (proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase&Block).
destruct(YhDB origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Marks Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Rec&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(Ygs6 head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf&Query).
pose proof(YhDA en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v Me We Selected Before ltac:(lia)After Older A K T ltac:(right;destruct Position;[left;lia|now right])Update)as Peers.
pose(RM:=YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame(Y8C origin en fin bs pl rows n bo arr tx log builder msg fence first(RM en Ge) (RM fin Gf)Peers(proj1(evaluate_invariants _ _ _ _ Update))Rec)).
Qed.
End QbvH.
Module QbvI.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QEg Qjo QbNN QbTD QzT QbhI QbhS QbhO QbhJ Qui QFj QbNw Qas QT QU Qan Qvx Qao QaE Qno QQ Qa9 Qac Qai Q6U Qgv QJ QbX Qab QnN QY QN SiteTracker QG Qay QbO9 Qby Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qbr5 QbrL QbvA.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhDD origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->G c ->R c ->Ypp origin c bs tx msg ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ypp origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(pinned_frame origin c t bs tx msg Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(YgmJ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(pinned_frame origin done_ t bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:Ypp origin marked bs tx msg).
{ exact(Yh51 origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked(proj1 W)) (Yio c mark bs addr Entry Key)Mk K Write(pinned_frame origin c mark bs tx msg Entry Idx)). }
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yio c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(YhD3 origin input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End(pinned_frame origin marked before bs tx msg Next Ik)).
apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfww before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbvI.
Module QbvJ.
Import Qb9f QcY Qd1 Qau Qb9e.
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
Import QEg Qjo QbNO QgL Qhc QbZl QbNN Qyu QzT QbhI QbhS QbhT QbhP Qui QbOH QbUW QbUX QbUe QFj QbNw Qh1 Qas QZ QT QU FirstDirectRows Qw5 Qan Qvx Qao QaE QdH QQ Qa9 Qac Qai Qgv Qaq QJ QbX Qab QY QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qbr5 QbvI QbvB.
Theorem YhDE origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yav(YKr pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(Ypp origin x bs tx msg ->Ypp origin t bs tx msg).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygmg head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YN1 x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(YgmW input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- intros Ix.
exact(YhDD origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) (pinned_frame origin x c bs tx msg eq_refl Ix)Run Time).
Qed.
Theorem YhDF origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Yhe x bs target ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ypp origin x bs tx msg ->(G t/\R t) /\Ypp origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YNa h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(Ygmg head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpQ read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YN1 u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgmW input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Ygma input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof(Yio x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIG x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
split.
{ exact(YgmO input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yio z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YBW pl bs msg next ltac:(lia)ltac:(lia)LocZ) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
{
exact(YhD5 origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yio z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz) (pinned_frame origin x c bs tx msg eq_refl Ix)Run Time). }
Qed.
End QbvJ.
Module QbvK.
Import Qb9f QcY Qd1.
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
Import QbUv Qjo QbhU QgL Qbhd Qhc QbZl QzC QbNN Qyu QzT QbhI QbhZ Qbha QbhT Qb3 Qui Qbhc Qbhf QbOH QbUW QbUX QbUZ QbUu QbUa Qba0 QFj QbNw QbhE Qas QZ QT QxH Qck Qw5 Qan Qvx Qao QgY QaE QaU QzL QdH QQ Qa9 Qac Qai QJ QbX Qab QY QN SiteTracker QG Qay Qby Qd3 Qad.
Import Qaq QbNm QbNO Qbr5 Qbr3 Qbux QbvJ Qbv7 QbkZ Qbhs QbZz Qm2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhDG origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache -> (Ycj h bs tx msg fence first target \/YcG bs target) ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->G h ->R h items ->let Live:=fun u=>G u/\Ypp origin u bs tx msg/\Y2e h u bs pl rows n bo arr tx log builder msg fence first in Ypp origin h bs tx msg -> (forall site args x p ls rt v z,lreach opcode h site x ->YN site(strlit "set_storage")args ->Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->G t/\Ypp origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Done:Live t);[|exact(conj(proj1 Done)(proj1(proj2 Done)))].
refine(YgIk h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(fun _ _ RX=>RX)))Run Good Time).
- intros x y Mx Op(Gx&Ix&Pre).
pose proof(YPt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
refine(conj Gy(conj _(Ygn1 h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre))).
destruct Op as(_&Dm&B&W).
pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(Y8C origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy) (proj2(Yh4b bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx&Ix&Pre)En Body Bound.
cbn[YXB List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
destruct(YH6 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YPt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yy)in H;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- exact(Yfwb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y8C origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top&_&_&_&H&_&Cap&_).
destruct Eff as[S|[W|W]].
- refine(proj2(Yh4b bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- refine(proj2(Yh4b bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YhCm x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
refine(Ygn0 h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(Ygn4 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_&Rx).
destruct(proj2(Ygmf head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YhCz origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mx Fr Ex(All site x At) (Yi2 x e fl ev c d eq_refl Car)ML Order(RM e Ge) (proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(Ygln head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yi2 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (YcX x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X Pre)).
+destruct(Ygmv input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
destruct(YhDE origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz&_) &Keep). refine(conj Gz(conj(Keep Ix)_)).
intros _;exact(Yfc h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Yhe x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(YlY x bs tx msg fence first target(Yci h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))as(hq&item&Pq&Sq&Rq&Wq&Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(Ygs9 x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(YhDF origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz&_) &Iz).
refine(conj Gz(conj Iz _)).
intros _;refine(Yfc h x z bs tx msg fence first(Pre(RM x Gx))_).
destruct Position as[Created|Pos].
*exact(proj2(Ygmi input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Created Pre Gh Rh At Here En Body Bound Index)).
*exact(proj2(YgnV input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell(YgTl h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2(proj1(proj2(proj1 Ih))))Pos)Cache Sep PW Placed Loc Pos Gh Rh At Here En Body Bound Index)).
+exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix Pre))En Body Bound).
Qed.
End QbvK.
Module QbvL.
Import QcY Qd1.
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
Import QgL QbhY QbNN QzT Qb3 Q0n Qui QbUG QFj QbTz Qas QT QU Qan Qvx QaE QQ QbM Qac Qai QJ Qeh Qab QY QN Qau QG QGL QaT Qa0 Qd3 QbvG QbrQ Qbr5 QbkB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YhDH origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ycj s bs tx msg fence first target ->Yb2 s bs tx ->Ypp origin s bs tx msg ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YF7 s ->YF7 en) /\(Ycb s en bs tx msg fence first/\Ypp origin en bs tx msg) /\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YG3 en tx prior log kb address lo items hp outer registry count/\ evaluate(Yru,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Marks Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHL s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(YcX x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(YlY account bs tx msg fence first target(Yci s account bs tx msg fence first target Pre Created) (Yd1 s account bs tx Entry Ix))as(Phase&Block).
destruct(Ygmp input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead Phase Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Ycb s after bs tx msg fence first).
{ apply(Yfc s account after bs tx msg fence first(Ya4 s account bs tx msg fence first Entry)).
exact(YgYn input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Rec:Ypp origin after bs tx msg).
{ exact(Yh59 origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables)) (pinned_frame origin s account bs tx msg Entry Marks)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgHm head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[refine(conj _(pinned_frame origin after x bs tx msg E Rec));exact(Yfc s after x bs tx msg fence first Save(Ya4 after x bs tx msg fence first E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YhDI origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yb2 y bs tx ->Ycj y bs tx msg fence first target ->Ypp origin y bs tx msg ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->G z/\Ypp origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
destruct(YhDH origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Marks Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_& (Save&Rec) &Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(YgU9 en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer(Yci y en bs tx msg fence first target Save Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl(proj2 Slot)Ptr(proj1 Ro))as Query.
pose proof(YgrQ head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
pose proof(YhDA en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v Me We Selected Before ltac:(lia)After Older A K T(or_introl(Yci y en bs tx msg fence first target Save Position))Update)as Peers.
pose(RM:=YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame(Y8C origin en fin bs pl rows n bo arr tx log builder msg fence first(RM en Ge) (RM fin Gf)Peers(proj1(evaluate_invariants _ _ _ _ Update))Rec)).
Qed.
End QbvL.
Module QbvM.
Import QcY Qd1.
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
Import QbUv Qjo QgL QbhY Qbhd Qhc QbZl QzC QbNN Qyu QzT QbhI QbhZ QbhT Qb3 Qui Qbhf QbOH QbUW QbUX QbUZ QbUu Qba0 QbVG QFj QbNw Qro Qh1 Qas QZ QT Qw5 Qan Qvx Qao QaE QaU QdH QQ Qa9 Qac Qai QJ QbX Qeh Qab QY QN SiteTracker QG Qay Qby Qd3 Qad.
Import QaK QbvH Qbhq QbkZ Qm2 QbvK Qbr5 QbvL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhDJ origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache -> (Ycj h bs tx msg fence first target \/YcG bs target) ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Ygm h tx ->G h ->R h items ->Ypp origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->G t/\Ypp origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YhDG origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx&Pins&Pre)En Body Bound.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YS0 h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(Ygn2 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_&Rows&_) &_);exact Rows.
- destruct(YgsA input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_&Rows&_);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Site.
pose proof(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDb y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(Yd1 x y bs tx eq_refl Ix)as Iy.
assert(Result:G z/\Ypp origin z bs tx msg/\ (Yam z bs pl rows n bo arr tx log builder msg fence first ->Ycb y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(Ygmr input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Yci h y bs tx msg fence first target(Yfc h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YhDI origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yci h y bs tx msg fence first target(Yfc h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position) (pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YhDC origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz(YgnR input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz&Iz&Post).
refine(conj Gz(conj Iz _)).
intro Rt;refine(Yfc h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(Yfc x y z bs tx msg fence first(Ya4 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End QbvM.
Module QbvN.
Import Qno.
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
Import QbUv QEg QLN QgL Qbhd QzC Qyu QzT QbhI QbhZ QbhT Qb3 Qui Qbhf QbUW QbUX QbUZ QbUu Qba0 QFj QDp Qro Qas QZ QT Qag QYJ Qe0 QSn Qw5 Qayw Qayv Qan QaF Qao QaG Qzy QaE Qgo QaxN QdH QQ Qac Qai Qaf Qc4 QJ QaV Qab Qaj QY QaxM QN SiteTracker QG Qay Qby Qd3.
Import Qb8t QdA QbvM Qbr6 Qbr5 QbNN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhDK input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first s ev ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->Ygm s tx ->w2n msg+176<=lo ->YLD s bs tx msg ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Ypp s t bs tx msg/\YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YFV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))as(cm&target&Ptr&Cell&Safe&Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(Yh4g 85(or_introl eq_refl)main sys s t ev rec bs pl rows n bo arr tx log builder msg fence first(proj1(proj1 Live))Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yka input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Ygm h tx)by(exact(proj2(YgV s h tx msg Eq)Marks)).
assert(Mode:Ycj h bs tx msg fence first target \/Qm2.YcG bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Yci s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Created). }
pose proof(YhDJ s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yaa _ _ _ _ A))Safe Ptr Cell(Yio s h bs target Eq Account)Ch Sep Mode PW(YoP s h ws bs Eq Placed)Location Hm HereG(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows) (pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End)as(Gy&Pins).
exact(conj(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h y Gy)Pins).
Qed.
End QbvN.
Module QbvO.
Import Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qnd QbTj QzT Qas QT Qan QzJ QaF QaG QaE Qos QQ QaH Qai QJ QY QN QG Qay Qd3.
Import QDp QYJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import QbQu Qjl QbrZ QbhI Qbfu QbNN Qb0 QZ Qbu QzC Qcn QbvN QbkJ Qbkd Qbhl QbaN QbZd QdA Qaa Qao.
Theorem YhDL input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yke x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+32<=w2n pl ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint Sponge Nib PL B After O BA Low Older Above Packet KeyGap Early Fetch Call Before Key Kpl Target Layout.
pose proof(Yka input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time Funding)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(Yvw s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(YFV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&Slot&Account).
pose proof(proj1(proj2 Before))as(Warm&Fields).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YRL s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
pose proof(proj1(proj2 Target))as Marks.
assert(Align:Yid s ev rec)by exact(conj(proj1 X)(ex_intro _ _(conj H32 Al))).
destruct(YhDK input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix) (proj1 Target ev E)Before KeyGap After O BA Low Older Marks Above Reads Key Layout Fetch Call)as((Post&Pins) &_).
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->YMe ev(ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t/\Ya7 t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(YgsE input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w D M Base Sys Site Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt&Stack&_);exact(conj Gt Stack).
- destruct(Ygrc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt&Stack&_);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt&Stack).
refine(Yh5N t ev rec bs pl rows n bo arr tx log builder msg fence first(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt) (proj1(proj1(proj2 Gt)))Post Fr Lo Gap Stack _).
assert(Cells:forall i,i=168 \/i=176 ->Yl t ev i=Yl s ev i).
{ intros i I;unfold Yl.
assert(Diff:(ev+n2w i)%w<>(rec+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Off,R32 in Eq by lia;lia).
destruct Position as[Pos|Pos].
- refine(proj2(YgUN input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache(ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe i I)ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
- refine(proj2(YgnL input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache(ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe i I)ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
}
unfold Ybh,Y8;unfold Yl in Pins,Cells.
rewrite(Cells 168(or_introl eq_refl)),(Cells 176(or_intror eq_refl)), (Pins 152(or_introl eq_refl)),(Pins 160(or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End QbvO.
Module QbvP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qnd QbTj QzT Qas QT Qan QzJ QaF QaG QaE Qos QQ QaH Qai QJ QY QN QG Qay Qd3.
Import QDp QYJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import QbQu Qjl QbrZ QbhI Qbfu QbvE QbvF Qbk9 QbNN Qb0 QZ Qbu.
Theorem YhDM input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yke x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+32<=w2n pl ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target Layout.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time Funding)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(Yvw s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(YFV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&Slot&Account).
pose proof(proj1(proj2 Before))as(Warm&Fields).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YRL s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
destruct(YhD8 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path) (or_intror Early)PL KeyGap After O BA Low Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key(or_introl Slot)Ptr Cell Account Work Prefix Sep Loc Rows Before Fetch Call Warm Fields Reads)as(Post&Pins).
destruct(YgrK input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path) (or_intror Early)PL KeyGap After O BA Low Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key(or_introl Slot)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(Gt&Stack&_).
refine(Yh5N t ev rec bs pl rows n bo arr tx log builder msg fence first(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt) (proj1(proj1(proj2 Gt)))Post Fr Lo Gap Stack _).
pose proof(YhD9 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key Layout Fetch Call)as Cells.
unfold Ybh,Y8;unfold Yl in Pins,Cells.
rewrite(Cells 168(or_introl eq_refl)),(Cells 176(or_intror eq_refl)), (Pins 152(or_introl eq_refl)),(Pins 160(or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End QbvP.
Module QbvQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd Qbms Qgx QeQ Qbuu FrameIterationWork Qa4 Qbq QaR Qa3.
Import Qjl Qbfu Qas QT Qaw Qan Qah QQ QaH Qbz Qbd Qai QJ QN QG Qab Qbuv QDp QaE.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import QbWT Qui Qbv6 QbvP QzT QDp Qbfu Q2P QbNN Qos Qan Qd3 Qay QYJ.
Definition YhDN:list N:=[85;240;241;242;244;245;250;255].
Lemma sload_partition i:List.In i YhCw ->i<>84 ->List.In i YhDN.
Proof. unfold YhCw,YhDN;cbn[List.In];intros H Ne;assert(84<>i)by congruence;tauto. Qed.
Theorem YhDO input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->lower<=edge ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrc head edge -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->edge<clock x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ Ye2 bs tx msg fence first x/\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yeu=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhCh bs pl rows n bo arr tx log builder msg fence first YhDN head edge ->YhCh bs pl rows n bo arr tx log builder msg fence first YhCw head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low KeyGap Le Prior Credit Snap(Clean&Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)84)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(sload_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Ygx3 start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
destruct Origin as(x&y&Pr&On&_&_&Frame&_&_&Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx&Targets&kb&Early&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(YpO bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a Frame(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)Yeu=Some(ValWord kb))by(now rewrite(f_equal(@globals 64 _)Frame:globals a=globals x)).
destruct(YhDM input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low KeyGap Early Fetch Run(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)Ka ltac:(lia) (Yog bs tx msg fence first x a Frame Targets) (YjO start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix&Warm).
split;intros;assumption.
Qed.
End QbvQ.
Module QbvR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd Qbms Qgx QeQ Qbuu FrameIterationWork Qa4 Qbq QaR Qa3.
Import Qjl Qbfu Qas QT Qaw Qan Qah QQ QaH Qbz Qbd Qai QJ QN QG Qab Qbuv QDp QaE.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import QbWT Qui QbvO QbvQ QzT QDp Qbfu Q2P QbNN Qos Qan Qd3 Qay QYJ.
Definition YhDP:list N:=[240;241;242;244;245;250;255].
Lemma YhDQ i:List.In i YhDN ->i<>85 ->List.In i YhDP.
Proof. unfold YhDN,YhDP;cbn[List.In];intros H Ne;assert(85<>i)by congruence;tauto. Qed.
Theorem YhDR input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YD bs)+64<=w2n log ->lower<=edge ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrc head edge -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->edge<clock x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ Ye2 bs tx msg fence first x/\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yeu=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhCh bs pl rows n bo arr tx log builder msg fence first YhDP head edge ->YhCh bs pl rows n bo arr tx log builder msg fence first YhDN head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low Older Above Packet KeyGap Le Prior Credit Snap(Clean&Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)85)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(YhDQ _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Ygx3 start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
destruct Origin as(x&y&Pr&On&_&_&Frame&_&_&Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx&Targets&kb&Early&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(YpO bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a Frame(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)Yeu=Some(ValWord kb))by(now rewrite(f_equal(@globals 64 _)Frame:globals a=globals x)).
destruct(YhDL input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low Older Above Packet KeyGap Early Fetch Run(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)Ka ltac:(lia) (Yog bs tx msg fence first x a Frame Targets) (YjO start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix&Warm).
split;intros;assumption.
Qed.
End QbvR.
Module QbvS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd Qbra Qbms QbWY QbWX QeQ QbTy QzT Qbuv Qbfu Qui QDp QbWT QbvR QcI Qas QT Qaw QYJ Qan Qa4 Qah QaE Qos Qbq QaR QQ QaH Qbd Qai QJ QN QG Qd3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Definition YhDS:list N:=[240;241;242;244;245;250].
Lemma YhDT i:List.In i YhDP ->i<>255 ->List.In i YhDS.
Proof. unfold YhDP,YhDS;cbn[List.In];intros H Ne;assert(255<>i)by congruence;tauto. Qed.
Theorem YhDU input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> (forall y,Qbq.driver_prefix head y ->Yan Yar y=true ->edge<=clock y ->YbZ start y) ->lower<=edge ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrc head edge -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->edge<clock x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ Ye2 bs tx msg fence first x/\YfY x bs pl rows n bo arr tx log buf address msg fence first lo/\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yeu=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhCh bs pl rows n bo arr tx log builder msg fence first YhDS head edge ->YhCh bs pl rows n bo arr tx log builder msg fence first YhDP head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low L0 FP FB Bank Le Prior Credit Snap(Clean&Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)255)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(YhDT _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Ygx3 start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
destruct Origin as(x&y&Pr&On&Step&Next&Frame&Exit&Tick&Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx&Targets&Logs&kb&Early&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(YpO bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a Frame(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
destruct(Bank y(Qbq.prefix_next head x y Pr On Step)Next ltac:(lia))as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)as Ga.
destruct(Yh5O cell dir floor packet stop input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path Hit Time Funding ltac:(lia)Fetch Run After Before J(proj1(proj2 Ga)) (Yog bs tx msg fence first x a Frame Targets) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Logs) (YjO start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)L0 PL O BA Low SP Nib FP FB Ga(ex_intro _ ev(ex_intro _ rec(Yrh y b ev rec Exit St))))as(Ix&Warm).
split;intros;assumption.
Qed.
End QbvS.
Module QbvT.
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
Import QbAd QUg QOz QZ QT QU QDE QD7 Qaa QfB QQ Qbz QAt Qbu QeC Qma Qsf Qad.
Open Scope N_scope.
Theorem YhDV {F}(entry finish:state 64 F)root stack ev rec tail bs tx msg fence first key val v:nested_frames root stack((ev,rec)::tail) ->mapped entry ->Yu1 entry ev rec tail ->Ycx entry bs tx msg fence first((ev,rec)::tail) ->Ya entry(strlit "t")(Y8(memory entry)ev 136) ->Ya entry(strlit "key")key ->FLOOKUP(locals entry)(strlit "value")=Some(Val val) ->evaluate(Yh guestFn_htab_set,entry)=(Some(panSem.Return v),finish) ->Ycx finish bs tx msg fence first((ev,rec)::tail) /\Yu1 finish ev rec tail.
Proof.
intros N Me(Pk&Tf' &Sep)Cq Tl K V Set_.
pose proof Pk as(tab&keys&nodes&ord&cap&size&stride&Q136&Re&Order&_).
pose proof(Yf8j entry ev tail tab keys nodes ord cap size stride Sep Q136 Re)as Sp'.
assert(T:Ya entry(strlit "t")tab).
{ unfold Y8 in Tl;change(memory entry(ev+n2w 136)%w)with(Yl entry ev 136)in Tl;rewrite Q136 in Tl;exact Tl. }
destruct(ready_heap entry tab keys nodes ord cap size stride Re)as(hp&Hp&_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1&O2&O3&O4&O5).
assert(Keep:forall x,w2n ev+88<=w2n x ->memory finish x=memory entry x).
{ intros x A;apply(Yf5s entry finish tab keys nodes ord key x cap size stride val v Re Me T K V Set_); [change(w2n Yy)with scratchStart;lia|unfold YFc,YtG;repeat split;right;lia]. }
split;[|split;[|split]].
- destruct Cq as(owns&Rt&Res).
destruct(Yf8d entry finish bs tx msg fence first owns ev tab keys nodes ord cap size stride key val v Rt Fe Q136 Re Order(Res ev rec(or_introl eq_refl))Me T K V Set_)as(Rt' &Act).
eexists;split;[exact Rt'|].
intros q r'[E|I]b len Seg;[injection E as E1 E2;subst q r';exact(Act b len Seg)|].
destruct(Ymd _ _ _ _ _ N q r' I)as(Above&Fq).
pose proof(Yfh entry q r'(Tf' q r' I))as(tq&ok&on&oo&oc&sz&st&Pq&_&Oq&_&Rq104&_).
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Fq as(_&Rq&_);change scratchEnd with 2965299200 in Rq.
assert(Rs:YeO entry q b len).
{ apply(YCb entry finish q tq b len Pq).
- apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I2;apply Keep;rewrite Yo by(cbn in I2;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I2;intuition lia.
- exact Seg. }
destruct(Res q r'(or_intror I)b len Rs)as(O&A);split;[left;exact O|exact A].
- exact(Yf8V entry finish ev rec key val v Pk Me Fe Tl K V Set_).
- exact(Yf8e entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v hp N Tf' Hp Re Order Me T K V Sp' Set_).
- intros addr st A S H.
unfold Yl in A;rewrite Keep in A by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Yl in Q136;rewrite Q136 in A;injection A as<-.
destruct(Yf5r entry finish tab keys nodes ord key cap size stride val v Re Me T K V Set_)as(Rf&_).
destruct(Yf8h finish tab keys nodes ord cap size stride Rf)as(S8&Sb).
rewrite S8 in S;injection S as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
subst st.
exact(Yf8f entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v N Tf' Re Order Me T K V Sp' Set_).
Qed.
End QbvT.
Module QbvU.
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
Import SourceSemantics Parameters.
Import QbvT QZ QT QU QDE QD7 Qvi QbW Qaa QbK Qao QaG QsY QsF QQ Qbz Qbd Qbu QN Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition frame_keys:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
  Lemma YhDW {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->(w2n addr+8<=w2n rec+104 \/w2n ev<=w2n addr) ->memory t addr=memory s addr) ->YaB s ev rec ->YaB t ev rec.
Proof.
intros(Lo&Roof&_)Gap Gk Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Mem;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia));rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite !Gk by(cbn;tauto);split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yl t rec off=Yl s rec off).
{ intros off Small;apply Mem;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Y8 in*.
change(Y0C(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !K by lia.
Qed.
Theorem YhDX {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first key val v:nested_frames root stack((ev,rec)::tail) ->mapped s ->rj_inv o ev rec tail l bs tx msg fence first s ->Ya s(strlit "t")(Y8(memory s)ev 136) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val val) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return v),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N M((Ex&Pk&Place&L) &C&Obs)Tl K V Run.
destruct(YhDV s t root stack ev rec tail bs tx msg fence first key val v N M Pk C Tl K V Run)as(Ct&Pt).
pose proof(proj1 Pk)as(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&Rec&_).
assert(T:Ya s(strlit "t")tab).
{ unfold Y8 in Tl;change(memory s(ev+n2w 136)%w)with(Yl s ev 136)in Tl;rewrite Pub in Tl;exact Tl. }
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Ex))as(ev' &rec' &A&B&_&H&_).
pose proof(proj1(proj2(proj1 Ex)))as Cur;rewrite Cur in B;injection B as<-;exact H. }
assert(Keep:forall p,w2n rec<=w2n p ->(w2n p+8<=w2n rec+104 \/w2n ev<=w2n p) ->memory t p=memory s p).
{ intros p High Band;apply(Yf5s s t tab ok on oo key p oc size stride val v R M T K V Run).
- change(w2n Yy)with scratchStart;lia.
- destruct Order as(Floor&O&N1&Kt&Tab);unfold YFc,YtG;lia. }
assert(Hi:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split;[exact Ct|]].
- split;[exact(YhDW s t ev rec Fr Gap(YYo s t _(proj1 M)Run)Keep Ex)|].
split;[exact Pt|split;[intros base cap;rewrite !Hi by lia;exact(Place base cap)|now rewrite Hi by lia]].
- intros p H;rewrite<-(Obs p H);apply Keep.
all:destruct H as([(i&Small& ->)|Above] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia);lia|lia].
Qed.
End QbvU.
Module QbvV.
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
Import QbZ5 QbvU QAV Qey QZ QT Qck QaG QsY QzL QQ QjA Qbz Qac Qbm Qaq QJ Qbu QN SiteTracker Qc2 QiF Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YhDY {F}(o h x t:state 64 F)root stack ev rec tail l bs tx msg fence first site args body ls rt ret:mapped h ->YF h ev ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M Ev N J At Here(vs&Args&Look&Tick)Run.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj2(proj1 J))))as(tab&ok&on&oo&oc&size&stride&Slot&_).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 At))Ev)as Eu.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2K _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Yf2 _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qey.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
change(eval x(YgZ 136)=Some(ValWord d))in Arg.
rewrite(Ye4 x ev 136 tab Eu(Ycn x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
refine(YhDX y t o root stack ev rec tail l bs tx msg fence first key(Word val)ret N Mu(YV6 o x y root stack ev rec tail l bs tx msg fence first N eq_refl eq_refl eq_refl J)_ K V Run).
unfold Y8;change(memory y(ev+n2w 136)%w)with(Yl x ev 136);rewrite Slot;exact T.
Qed.
End QbvV.
Module QbvW.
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
Import Qjc QbZ5 QbsE QAV QbZg QbZ1 QbYJ Qb8R QbiD Qbi9 QbiB QdA QJD QbiE QDp Qro Qas QZ QT Qa2 Qan QaF Qaa QfB QaG QbE QaU QQ Qa9 Qbz Qac Qai Qaq QJ Qab Qbu QY QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YhDZ input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev ->forall h t r,reached main start opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Yae h ev ->Yae t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOm ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh6n input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YLc input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDS h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG8 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTO input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Ygo5 input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y2o input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSP s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr")22)opcode=true)by(vm_compute;reflexivity).
pose proof(YbN _ _(YbK(strlit "frame_mem_ptr")22)_ GL h t r(proj1(path_mapped _ _ _ _ M Hit))Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off[24;32;40] ->Yl t ev off=Yl h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
refine(YgoB h t ev r lower(ev+n2w off)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w off)%w ltac:(lia)). }
unfold Yae,Y8;unfold Yl in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.
End QbvW.
Module QbvX.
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
Import QGK QT QU Qky Qf6 QaF QbE QaU QbF4 QsY QQ Qbz Qbd Qaz QJ Qab QgH QN QKi QbFX Qap.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YhDa {F} main(start a out:state 64 F)root stack ev rec tail l bs tx msg fence first:reached main start Yz a ->eval a Yaq=Some(ValWord(n2w 255)) ->mapped a ->nested_frames root stack((ev,rec)::tail) -> (forall h y r,reached main start(Yh(Yvr 255))h ->Yj h=Yj a ->evaluate(Yh(Yvr 255),h)=(r,y) ->Yah r ->rj_inv h ev rec tail l bs tx msg fence first y/\Yae y ev) ->evaluate(Yz,a)=(None,out) ->rj_inv a ev rec tail l bs tx msg fence first out/\Yae out ev.
Proof.
intros Site Fetch M N Body Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z/\Yae z ev).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y SF(I&B);split;[exact(Yj0 x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(Yae(Yj y)ev);rewrite SF;exact B. }
set(en_d:=YaY a(n2w 255)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 255)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Post:forall h y r,reached main start(Yh(Yvr 255))h ->Yj h=Yj a ->evaluate(Yh(Yvr 255),h)=(r,y) ->Yah r ->P y).
{ intros h y o V Eq B G.
destruct(Body h y o V Eq B G)as((X&C&Obs) &Buf).
split;[split;[exact X|split;[exact C|]]|exact Buf].
intros addr H;rewrite(Obs addr H);exact(f_equal(fun x=>memory x addr)Eq). }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en_d z 255 _ _ ret(YWg 255(or_intror(or_introl eq_refl)))(YWf 255(or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en_d z 255 _ _ exn(YWg 255(or_intror(or_introl eq_refl)))(YWf 255(or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)). }
destruct(YaC YE Yz a)as(kk&W).
destruct(Yg2 a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(Pcl z u eq_refl(Transfer z _ Run eq_refl))as((Xu&Cu&Ou) &Bu).
assert(Mu:mapped u)by exact(YI _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(YfXX a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(Yie u out exn(proj1 Mu)Er Handler)as(err&ls&z' &v& -> &Arg&Exc&End).
pose proof Xu as(((Evu&Curu&Emu&_) &_&_) &_).
change(Yae(Yj out)ev);rewrite End.
exact(YdcY(set_locals ls(dec_clock u))z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Exc Bu).
Qed.
End QbvX.
Module QbvY.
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
Import QeU Qbc QgS QAV Qh1 QNz QT Qky Qaa Qb9 QaU QVd QFE QsY QpM Q3O QQ QbM QWm Qbz Qac Q3F QdK Qaq QJ Qab Qaj QlW QfM QN QbFX SiteTracker Qak.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YhDb {F}(h t o:state 64 F)root stack ev rec tail l bs tx msg fence first r lower:mapped h ->nested_frames root stack((ev,rec)::tail) -> (forall site f args x body ls rt v z,List.In f YOm ->lreach opcode h site x ->YN site f args ->rj_inv o ev rec tail l bs tx msg fence first x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv o ev rec tail l bs tx msg fence first z) ->rj_inv o ev rec tail l bs tx msg fence first h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Write J Run Good Time.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E D B;exact(YV6 o x y root stack ev rec tail l bs tx msg fence first N E D B)).
refine(YEy opcode h Q YMv YA9 M(fun x y _=>Transfer x y)_ _ destruct_checked r t J Run _).
- intros q Check x r0 z At Ix Body Flow.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Bt&_).
apply orb_true_iff in Check as[Check|Sq].
+assert(Read:Ymw(fun _=>false)q=true).
{ destruct q;cbn[Yqd]in Check;try discriminate Check;cbn[Qaj.Ymw Qab.Ymw];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Ygp _ NoCalls q Read x z r0(Ydb _ _ _ _(proj1 M)At)Body)as Eq.
exact(Transfer x z Eq D Bt Ix).
+destruct q;try discriminate Sq.
refine(YfZL x z o root stack ev rec tail l bs tx msg fence first _ _ _ _ N Ix Body Flow).
unfold Ywn in*;destruct(frame_offset _)as[off|]eqn:E in Sq;[rewrite E|discriminate Sq].
apply andb_true_iff in Sq as[One Two];apply andb_true_iff;split;[apply orb_true_iff;right;exact One|exact Two].
- intros site f args Check Here x p ls rt r0 z L Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YA9 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct Enter as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs p ls rt Lk(set_locals ls(dec_clock x))z r0(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Bt&_);exact(Transfer x z Eq D Bt Ix).
+assert(K:YcP f=true \/f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund").
{ apply Ym0 in Gas;destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left|left|left|right;right|right;left];vm_compute;reflexivity. }
destruct K as[Se|[->| ->]].
*destruct Ix as(Lx&Cx&Ox).
destruct(YfGy opcode h root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(YkT opcode h o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
exact(conj Lz(conj Cz Oz)).
*exact(YfXx opcode h o root stack ev rec tail l bs tx msg fence first(strlit "charge_state_gas")_ _ _ YbOU M N charge_lookup(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw YfXq site args Here x p ls rt r0 z At Ix Enter Body Fl).
*exact(YfXx opcode h o root stack ev rec tail l bs tx msg fence first(strlit "credit_state_gas_refund")_ _ _[strlit "min"]M N YfXp(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw YfXr site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Mask;subst f.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
pose proof Enter as(vs&A&Lookup&_).
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as Eb;subst p.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1(proj1(proj1 Ix)))).
pose proof(YdEE(set_locals ls(dec_clock x))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev _(proj1 Mx)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yj0 x(set_locals ls(dec_clock x))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(YfWq(set_locals ls(dec_clock x))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros addr[X|[X|(j&Offset& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in Offset;intuition lia);cbn in Offset;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
exact Iz.
+apply Ym0 in W.
pose proof((proj1(List.forallb_forall _ _))YgPp f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet Enter Body Fl)as(v& ->).
pose proof(YeX _ _ _ _ _ _ _ _ _ At Here Enter)as Into.
pose proof(Ya8 _ _ _ _ _ _ _ _ Into Run Body)as Bound.
exact(Write site f args x p ls rt v z W L Here Ix Enter Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End QbvY.
Module QbvZ.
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
Import Qbr Qa2 Qav QMm QEJ Qda Qch QbI QQ Qfe Qfj QhN QJ QaS Qcv QEv QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Definition YhDc:=YdcF++map strlit["u256_is_zero";"acct_is_empty";"u256_lt";"u256_sub";"acct_copy";"u256_add";"htab_item";"htab_del";"jdel";"destroy_storage";"jset";"set_account";"destroy_account";"modify_state_commit"].
Definition YhDd:=Eval vm_compute in fold_left YqW YhDc YdcD.
Definition YhDe(p:prog 64):=arena_check YhDd p&&forallb(fun k=>call_global_check k(enabled(YGB k))p) (map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) &&check_marks[]p&&Yg5 p&&excludes_site YmH YmR p.
Lemma YfpW f:List.In f(map strlit["warm_address";"is_account_alive";"get_account";"move_ether"]) ->match FLOOKUP Yi f with Some(_, (p,_))=>YhDe p|None=>false end=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem YhDf {F}(x z:state 64 F)f args body ls rt v sp:mapped x ->List.In f(map strlit["warm_address";"is_account_alive";"get_account";"move_ether"]) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YmF sp(globals x) -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\ (forall low,YaK low(globals x) ->YaK low(globals z)).
Proof.
intros M Name(vs&A&L&_)Run Sp.
pose proof(YfpW f Name)as Check.
unfold lookup_code in L;rewrite(proj1 M)in L.
destruct(FLOOKUP Yi f)as[[params[b sh]]|];[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
unfold YhDe in Check;repeat rewrite andb_true_iff in Check.
destruct Check as((((C&G) &H) &W) &E).
set(y:=set_locals ls(dec_clock x))in*.
split.
- intros key In.
destruct(in_app_or(map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) [strlit "scratch_ptr"]key In)as[I|[<-|[]]].
+rewrite forallb_forall in G.
exact(YbN _ _(@YnJ F _)_(G key I)y z _(proj1 M)Run).
+pose proof(Ypm YqW(@YsZ(YmF sp)F) (@YDq(YmF sp)(YWb sp)F)YhDc YdcD(YdcE sp))as Env.
transitivity(Some(ValWord sp));[exact(Ypr _(YWb sp)_ Env _ C y z _ M Sp Run Logic.I)|symmetry;exact Sp].
- intros low Init;exact(Yh2 _ y z low v(proj1 M)H W E Init Run).
Qed.
End QbvZ.
