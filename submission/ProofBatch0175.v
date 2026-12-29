From Candidate Require Import ProofBatch0046 ProofBatch0040 ProofBatch0000 ProofBatch0077 ProofBatch0065 ProofBatch0024 ProofBatch0045 ProofBatch0127 ProofBatch0080 ProofBatch0013 ProofBatch0067 ProofBatch0023 ProofBatch0034 ProofBatch0001 ProofBatch0047 ProofBatch0039 ProofBatch0012 ProofBatch0007 ProofBatch0052 ProofBatch0057 ProofBatch0076 ProofBatch0053 ProofBatch0054 ProofBatch0006 ProofBatch0002 ProofBatch0055 ProofBatch0011 ProofBatch0044 ProofBatch0133 ProofBatch0088 ProofBatch0074 ProofBatch0070 ProofBatch0021 ProofBatch0089 ProofBatch0035 ProofBatch0025 ProofBatch0003 ProofBatch0134 ProofBatch0125 ProofBatch0064 ProofBatch0136 ProofBatch0118 ProofBatch0135 ProofBatch0120 ProofBatch0056 ProofBatch0174 ProofBatch0075 ProofBatch0019 ProofBatch0036 ProofBatch0026 ProofBatch0028 ProofBatch0087 ProofBatch0014 ProofBatch0116 ProofBatch0081 ProofBatch0005 ProofBatch0022 ProofBatch0010 ProofBatch0051 ProofBatch0091 ProofBatch0004 ProofBatch0037 ProofBatch0041 ProofBatch0069 ProofBatch0068 ProofBatch0085 ProofBatch0093 ProofBatch0090 ProofBatch0095 ProofBatch0059 ProofBatch0020 ProofBatch0029 ProofBatch0018 ProofBatch0129 ProofBatch0086 ProofBatch0117 ProofBatch0032 ProofBatch0084 ProofBatch0082 ProofBatch0079 ProofBatch0101 ProofBatch0078 ProofBatch0063 ProofBatch0058 ProofBatch0066 ProofBatch0144 ProofBatch0142 ProofBatch0126 ProofBatch0103 ProofBatch0146 ProofBatch0137 ProofBatch0104 ProofBatch0138 ProofBatch0124 ProofBatch0105 ProofBatch0114 ProofBatch0139 ProofBatch0119 ProofBatch0150 ProofBatch0151 ProofBatch0147 ProofBatch0148 ProofBatch0096 ProofBatch0060 ProofBatch0128 ProofBatch0102 ProofBatch0157 ProofBatch0098 ProofBatch0099 ProofBatch0111 ProofBatch0097 ProofBatch0100 ProofBatch0122 ProofBatch0121 ProofBatch0062 ProofBatch0156 ProofBatch0109 ProofBatch0072 ProofBatch0159 ProofBatch0009 ProofBatch0163 ProofBatch0155 ProofBatch0173 ProofBatch0038 ProofBatch0115 ProofBatch0149 ProofBatch0049 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0071 ProofBatch0061 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0158 ProofBatch0162 ProofBatch0154 ProofBatch0106 ProofBatch0160 ProofBatch0073 ProofBatch0140 ProofBatch0132 ProofBatch0130 ProofBatch0113 ProofBatch0161 ProofBatch0169 ProofBatch0165 ProofBatch0164 ProofBatch0017 ProofBatch0015 ProofBatch0092 ProofBatch0123 ProofBatch0083 ProofBatch0168 ProofBatch0167 ProofBatch0107 ProofBatch0152 ProofBatch0153 ProofBatch0171 ProofBatch0172 ProofBatch0016 ProofBatch0170 ProofBatch0131 ProofBatch0141 ProofBatch0112.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_simp pan_globals pan_to_crep loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder SourceFacts.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Lia Relations ZArith List Classical_Prop NArith.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof pan_simpProof pan_structsProof pan_to_wordProof loop_liveProof crep_arithProof crep_to_loopProof.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From InitE.Compilation Require FrontendSimplify FrontendStructs FrontendGlobals FrontendCrep FrontendLoops.
From Galette.cakeml.compiler.backend.semantics Require targetProps targetSem.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE Require Parameters.

Module QdyF.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgj Qc6 Qbd QT QU Qb3j QcR QQ Qab QdA QdW QWr Qb8c QN QaQ Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3N Qcw QbR QT Qah Qau Qan Qaj QQ QcB Qai Qaf QJ QvV Qcq QaR QN QG Qb3M Qct Qf7 Qgg.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgd QbR Qar QY QT QFr QEP QU QTd QbG QZ QaC QQ Qab QdA QJ QvV Qb8c QcJ Qb3m QiX Qad QaW Qct.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgd Qar QY QT QU QTd QVj QbG QaC QQ Qab QdA QJ Qac Qag QCo Qceh QYg QcJ QiI QJ5 Qad Qbp QB9 Qct QsI.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbp Qu1 Q77 QaR QiC Qyk QbR QQ QN QT Qgy QFF QQJ Qeh Qap QZ QbF Qaq QcJ Qag QbLw Qac QaV Qbw Qao QcR QJ Qaf Qaa Qe8 QdW Qam Qab Qad Qae QU.
Import panProps.
Import Qchw QMv Qr0 QUd Qn7 QuL Qci QdG.
Import HostMemory.
Import QbLm Q1R Q9B QdC QbKu Qh4 Qai QdA Ql7 QqP Qar QG.


Import QHL QMP Q1h QLM QSt QZN QcjV Qci0 Qck4 Qck3 Qcjg Qts QwZ QgG QcJ QXh QcVY Qceh Qcei Qb3N Q1e QdyE QuR QclP QclQ QM4 QclR Qdv Qd0 Qaz QcG9.
Section Words.
Context {YiC:MessageWords}.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).

Definition fee_rows(msg tx log fence:word 64)(s:T):=Yeg tx log s/\(untouched_message msg)s tx fence.
Definition with_count rn(s:T):T:=set_globals(globals s|+(journal_key,ValWord rn))s.

Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s|+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.

Lemma with_count_key rn(s:T)key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.

Lemma with_count_heap_frame rn(s t:T)hp top:
table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yo in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.

Lemma with_count_tables rn(s:T)bs tx msg fence first owns:
Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(Yti s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yo;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.

Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:
Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By
(fun a Bound _=>W a Bound)Below Count(message_words_low s t bs tx msg fence first owns hp G H(fun a Fit _=>W a Fit))Fee St).
Qed.

Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:
Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+YJ<=w2n tx ->
fee_rows msg tx log fence(with_count rn s) ->fee_rows msg tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.

Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:
w2n log+YJ<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.

 
Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qdv.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:
List.forallb(Qah.entry_ok journal_key read_member)(functions guestAst)=true/\
Qah.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
fee_rows msg tx log fence en ->fee_rows msg tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qah.Yak _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qah.Yap _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yka).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YJ)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yer1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
getter nonce_getter_checked(fun s=>fee_rows msg tx log fence(with_count rn s))mid val _ _ _ Me Run Time
(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl
D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(YbK getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcF x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qah.Yak _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qah.Yap _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(YerE getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDA YTW]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y2E getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v
(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y2E getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaF dst key(n2w 1)v
(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qah.Yak _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qah.Yap _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YjQ x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YDq x z a v(proj1 Mx));[|exact Ev].
apply(YDG input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yho child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qah.keeps_key g Yqs child=true)by(destruct Kind as[->| ->];assumption).
exact(Qah.Yap _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix
(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte
(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.

Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->
Ybt en log ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YC3 s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YUo s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem].
- refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yl z)tx fence);now rewrite E|split].
- exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym3 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:Ybt u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(Yerf en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(YyE en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(Yx1 en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns Yvy tab key val value Mu Region
ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)
ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After
ltac:(unfold Yvy,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval
(proj1 W)(proj2 W)).
- pose proof(YO9 u v value Mu(Y8q u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(YZx en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.

Local Lemma move_returns:YeH(strlit "get_account")=true/\
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.

Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yb5 20 owns sender ->Yb5 20 owns recipient ->
(forall u,reached move en commit u ->Ybt u log) ->YbM bs tx log bo arr floor ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yka).
assert(Below:w2n log+YJ<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yo;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J.
split;[exact(YOb u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(YgG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaO _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Yb5 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YQ9 en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YMQ en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YQ _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl
D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value
(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub
(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(Yiun en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbK _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.

End Words.
End QdyF.

Module QdyG.
 
Import lemmas.
Import QAF QSt QHL QMP Qth QkU QaC QdyE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qqv QY QT Qah QbZ Qks QU QnP QyC QcR QbG Qce QZ Qap Qbh QiC QaF QfH QaU QQ QaL Qdk Qe3 Qv7 Q91 QzG Qab Qbn Qjs QBD Qeh Qao QJ QaV Qbw Qag QnK QeH Qh4 Qfc Qaa QaR QN QG QdQ Qad Qbi QEp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcCB Qcht Qchz QCu Qn7 QuL Qr0 Qae.
Import HostMemory.
Section Words.
Context {YiC:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+YJ<=w2n tx.
Definition depth_journal(s:S):=
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s/\
Yeg tx log s/\(untouched_message msg)s tx fence.

Lemma depth_journal_frame(s t:S):
YH ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_journal s ->depth_journal t.

Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0&Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp&old&fresh&warm&Ptr&Al&Max&_&_&Fm&Msg&End&_).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl)
(message_words_field s t bs tx msg fence first owns hp 48 Gr Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)
(fun a Fit Ne=>Keep a Ne ltac:(lia))) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.

Theorem depth_journal_calls(en z:S)r:
mapped en ->YF en ev ->YH ev ->YdS ev ->
depth_journal en ->owns fence(w2n first-w2n fence) ->
evaluate(YaY,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site f args x body ls rt o y,YC6 f=true ->YN site f args ->
reached YaY en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->depth_journal call ->depth_journal y) ->
depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:YdW YaY en depth_journal YaY).
{ refine(Yhil en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbK YaY en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.

End Words.
End QdyG.

Module QdyH.
 
Import QaC QRs QcjQ QSt Qth QkU QdyE QdyG QLw QbJv Qb3D QbA4 QbG QiD Qbc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXx Qbh QZ QaF Qac Qaa Qae QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Open Scope N_scope.
Local Opaque evaluate.

Import Q91 QnK QeH QfH QaR Qh4 QfP Qaq Qf8 QAN QUx Qb3B QcR QdW Qb0F Qjd QbR Qg7 Qa3 Qad QbA Qbb QI3 QI9 QtT Qb3C Qbg QbQQ QT Qb8V QCk Qrq Qbu QaF Qbq QQ QNR Qab QJ Qag QdP QN QiZ Qam.

Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@YoY f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@QiZ.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbQ 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YoY in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.


Import QAF Qchz Qcht QGY Qn7 QuL QaV.
Import HostMemory.
Section Words.
Context {YiC:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Theorem phased_dispatch_journal(en z:S)r:
mapped en ->YF en ev ->YH ev ->YdS ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(YaI,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall gate,reached YaI en Yy3 gate ->P gate ->Yfpp gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->YxH f=true ->f<>strlit "memcpy" ->YN site f args ->
reached YaI en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->off<>24 ->off<>96 ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
Yj t ev 112=Yj s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St)hp top i Hi AA AK A B C N96 Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)
_ _ Dom Byte _ LogBefore Count
(message_words_field s t bs tx msg fence first R hp i(proj1 Gr)Ptr Hi ltac:(unfold message_offsets;cbn;lia)Keep)Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h&_&_&_&Ptr0&_&_&_&_&Lo&Fit&End&_).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yq in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yeoy s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(Yu1 s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg
Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,
R fence(w2n first-w2n fence) ->
reached YaI en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
(forall q,extra q=true ->YdW root initial(Live R)q) ->
site_invariant_check(fun q=>extra q||Yepv q)(fun q f=>outside_copy f&&mark q f)root=true ->
YdW root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(Yepc root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(Ydk no_reads Yg5 q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YJ5 _ _ _ _ _ Run Good)as ->.
destruct(YbRA _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbR9 en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3B.Y0g _ _ _ _ Run)as[v V].
destruct(YKg YVT Yn3 dispatch_writer_exclusion YaI FEMPTY dispatch_message_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybj _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yo;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbH s t _ _ _ _(Ybd s _ msg(n2w i)Named)V Run))a).
-- unfold Yj;apply(proj2(proj2(YbH s t _ _ _ _(Ybd s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YJ5 _ _ _ _ _ Run Good)as ->.
destruct(YbRG _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybj _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yo;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(YrW s t _ _(ev+n2w i)%w scratchStart Ms(Ydx s _ ev i SiteEv)
ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3B.Y0g _ _ _ _ Run)as[v V].
destruct(YKg Y2L Yn3 dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yj;apply(proj2(proj2(YbH s t _ _ _ _(Ydx s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(YbQ 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcF x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(Y8U x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yab h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Ylo h nb)
ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbRP f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yo y hp)by(unfold Yo;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(YgR body(set_locals ls(dec_clock x))a(proj1 Mx)
(YbRO x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(YgR body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx)
(YQ5 x _ _ _ _ _ ev _(proj1 Mx)Cur(YXE ev Rec)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(YbK YaI en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaO _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur
(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:YdW YaI en P Yy3).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(Yepa s t h o Ms Ptr Max Run Good)
as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yab h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ylo _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yj;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
pose proof(YQ _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yy _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yab h(n2w 24))in*.
set(R:=Yah owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y5Y s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(Ylo _ _)ltac:(lia)
(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_&Cat) &Sep) &Rest) &Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:Yfpn mid ev msg).
{ exact(Yfpq s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Ykm mid site x ->YMg site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Ykm(fun _=>false)YMg(or_introl Region)To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)
as((((Rt&Cat) &Sep) &Rest) &Extra).
exact(conj(conj(conj(conj(Yd0 last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:YdW YaI en P YaI).
{ refine(Check owns en YaI copy_leaf Y0Q Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.

End Words.
End QdyH.

Module QdyI.
 
Import QcjQ QSt Qth QkU QaC QdyE QdyG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QaU Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QJ QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH Qae Qad QbA Qbb QZ QU QbX Qab Qaj QN QT QQv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QAF Qchz Qcht QiW Qf8 Qaa Qao Qak Qap QY Qbp Qbh.
Import HostMemory.
Section Words.
Context {YiC:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:
mapped en ->Ygb en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached YaI en site x ->YN site(strlit "compute_jumpdests")args ->
QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbqK _ _ _ Here(or_introl eq_refl)))
as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Ym7 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbUv x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y2z call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yo z hp)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top
(N.le_refl _)_ _ D B _ LogBefore _
(message_words_field call z bs tx msg fence first owns hp 48(proj1 Gr)Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)W)Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YGg call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(Yu1 call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yj;apply Keep;right;lia.
Qed.
End Dispatch.

End Words.
End QdyI.

Module QdyJ.
 
Import alignment.
Import QS9 QcjV QcjQ QMP QHL QbJq Qth Qcl Qcr Qb2 QgG QdyE QdyG QbJv QAN Qce QaF Qbn Qrq QbJp QbJx QK0 QzG Qb3E QGY QRs Qb3G Qf8 QtT QEp QacF QbJu QR9 Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJn QbJq Qgj QxU Qb2 Qcl QaW Qbd QcF Qbt QaH QoK Qak Qby Qah QbJr QbJo Qci1.
Section Words.
Context {YiC:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).




Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma mark_journal(s t:S)side row dst key value ret:
(forall b len,base b len ->owns b len) ->
List.In row(YzU side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YJ3 side bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yisy s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed&Fee&St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret
(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.

Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->
mapped start ->reached QG.entry_call start(Yku transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(Ym2 transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed&Saved);destruct KeyAt as(bs0&Bs0&Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "htab_set") (Ym2 transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
set(key:=YE bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpb start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(Yz6 x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub
ltac:(unfold YzU,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(Yns key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->mapped x ->
(field=Qgj.Ysi \/field=block_reads) ->
(exists key,Ya x(strlit "addr")key/\Yb5 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(Ym2 field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed&Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key&Named&Query).
destruct(YcF x z(strlit "htab_set") (Ym2 field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(Yz6 x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;
unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub
ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(mark_journal call z(Some true)YaF dst key(n2w 1)v Sub
ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.

End Words.
End QdyJ.

Module QdyK.
 
Import QcjQ QSt Qth QkU QdyG QcjW QdyE QdyJ QbJv QAN Qce QaF Qbn Qrq QbJp QbJx QK0 QzG Qb3E QGY QRs Qb3G Qf8 QtT QEp QacF QbJu QR9 Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJn QbJq Qgj QxU Qb2 Qcl QaW Qbd QcF Qbt QaH QoK Qak Qby Qah QbJr QbJo Qci1.
Section Words.
Context {YiC:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).



Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:
mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u ->
(forall b len,base b len ->owns b len) ->
YxH(strlit "warm_address")=true ->YN q(strlit "warm_address")args ->
reached YaI en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yaf o ->
lower<=clock z ->YF call ev ->P call ->
YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(Yfq9 q _ args W Outer Here eq_refl). }
unfold YMg in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Yfq7 q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Yfq6 q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Yfpl mid u z q key ev p ls rt o lower P(fun _=>False)
(proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms
(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:Yyn s msg dst).
{ assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfpo mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YrN key top addresses Al Size)].
Qed.
End Storage.

End Words.
End QdyK.

Module QdyL.
 
Import QcjQ QSt Qth QkU QaC QdyE QdyG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QaU Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QJ QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH Qae Qad QbA Qbb QZ QU QbX Qab Qaj QN QT QQv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qrq Q8Q Qbg Qag Qac QNR Qao QaV Qa3 Qah ProtectedGlobal Qb3e Qxo QaM QdW Qb0F Qam.
Import Qcw Qbq Qgj QxU.

Import QS7 Qb3f QAF QcCM Qchz Qcht QG Qap QY QZ Qbh QcR Qaa.
Import HostMemory.
Section Words.
Context {YiC:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_journal_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaW o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,Yeqs q g ->g<>strlit "acct_empty" ->
reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->YxH f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
YN site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->
P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold YxH in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(Yeqr x z f args body ls rt r P lower Ys9 account_leaf 5 M _ _ _ Non
(Yeqt f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y0r in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(Y9h a A)as[tab ->].
destruct(YQe tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YQ _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(Yku tab)(strlit "htab_set")(Ym2 tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbK body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
destruct(YcF u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y0S(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y0R sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YVX sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbG name _(Ybx name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbG _ _(Ybx _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+exact(YGg sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbG _ _(Ybx _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu1 sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YRD input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.

End Words.
End QdyL.

Module QdyM.
 
Import Qci8 QcjQ QcjR QcjS QcjX QcjY QcjW QcjZ Qcja QaC QdyE QdyG QdyH QdyI QdyJ QdyK QdyL QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA Qci4 QxU Qci5 QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.
Section Words.
Context {YiC:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns/\Yby s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yah
(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=
forall depth,reached Yax after YaY depth ->
Yy depth=Yy after ->
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YN site(strlit "set_delegation")args ->
reached YaY depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YF call frame ->J frame call ->J frame y.

End Tail.

End Words.
End QdyM.

Module QdyN.
 
Import QcjP QSt QcjQ Qcjb QkU QaC QdyE QdyG QdyM Qcjc Qcje QNU QOj QF1 Q6c QUE Qtm QbQ Qjd Qbq Qc0 Qac Qd0 Qan Qcjd QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qci8 Qbh QzG QK0 QR9 QEp QDn QS9 Qgj QdA Qci4 QxU Qci5 QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.
Section Words.
Context {YiC:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycs call ->Yy call=Yy after ->
(exists depth,reached Yax after YaY depth/\Yy depth=Yy after/\reached YaY depth Ycs call) ->
YF call frame ->Yyn after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YAr head Ymd written 20 24 second ->YxE head second upper 20 24 ->Data frame head ->YRe call head written ->
reached Ycs call Ygg head ->evaluate(Ygg,head)=(r,last) ->YaW r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop(after:S)frame:
mapped start ->reached QG.entry_call start Yax after ->
YH frame ->YrF after msg bs ->
YM8 after msg stop ->Ydc after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+YJ<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live&Fee&Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(Yfpi depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yy call=Yy after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycs,One)))by(vm_compute;reflexivity).
pose proof(YbK YaY depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y6C=Some(ValWord msg)).
{ apply(YeI call frame 112 msg Active(Ycf call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:YrF call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yj in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydt raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yisp call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&CountKeep&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep
(message_words_low call head bs tx msg fence first owns written(proj1(proj1(proj1 Live)))H(fun a Fit _=>Keep a(or_introl Fit)))Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(YQ _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.

End Words.
End QdyN.

Module QdyO.
 
Import QHL QMP QSt Qcjg QaC QkU Qaz QdyE Qcjq Q1L QcCt QcCx QcDZ Qci QXx Qbw QgI QcD Qcjn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QaU Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QJ QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH Qae Qad QbA Qbb QZ QU QbX Qab Qaj QN QT QQv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qrq Q8Q Qbg Qag Qac QNR Qao QaV Qa3 Qah ProtectedGlobal Qb3e Qxo QaM QdW Qb0F Qam.
Import Qcw Qbq Qgj QxU.

Import QS7 Qb3f QAF QcCM Qchz Qcht QG Qap QY QZ Qbh QcR Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcjp QBw QbKC Q6y QUE QMo.
Section Words.
Context {YiC:MessageWords}.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya53:forallb(phrase_tree_check Ys9 account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback(msg bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\w2n log+YJ<=w2n tx/\
Yeg tx log u/\(untouched_message msg)u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\YcU u tx).

Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaW o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,Yeqs q g ->g<>strlit "acct_empty" ->
reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).

Local Definition reader_plan(b:prog 64):=YeR(fun q=>Ys9 q||Ylh q) (phrase_tree_check Ys9 account_leaf 8)b.
Lemma getter_plan:reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k(call z:S)body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness&Calls).
set(Live:=fun s=>P s/\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0&Rows0) &Trk);split.
2:{ intros First;destruct(Trk First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YA7 s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,Ys9 q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaW o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y0r in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(Y9h a A)as[tab ->].
destruct(YQe tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YQ _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(Yku tab)(strlit "htab_set")(Ym2 tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YN q g xs ->
QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbK body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcF u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y0S(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y0R sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YVX sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbG name _(Ybx name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbG _ _(Ybx _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby t msg).
{ exact(YGg sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YE8 sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YOZ written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(YuD sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yun sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YRD input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbG _ _(Ybx _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu1 sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YRD input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:YdW body call Live body).
{ refine(YZr body call Live(fun q=>Ys9 q||Ylh q) (phrase_tree_check Ys9 account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaO _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(Ydk no_reads Yg5 a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbK body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaO _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YeqR body call Live lower Ys9 account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->
YN site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qci.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.

End Words.
End QdyO.

Module QdyP.
 
Import Qcjr QZN Qa3 QkU QaC QHL QMP Qaz QdyE QdyO Qcjq Q1L QcCx Qcjm QqP Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcjp QAF Qchr QuL QCu Q9B Qcd QcM QhF QNU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.
Section Words.
Context {YiC:MessageWords}.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)YkQ=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->
owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
Y7 entry bs tx msg fence first owns ->Yig entry written second ->
loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey&KeyLog&LogTx&Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YbK _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Yit8 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YP _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkQ)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YOE _ _ _ _ Re)(Yae _ _ _ D)).
pose proof(Yun entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yx(auth_row written a0))with written in L;lia. }
destruct(Yfl5 entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(YY1 o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(YfwI entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)
ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx
(YbG _ _(Ybx _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.

End Words.
End QdyP.

Module QdyQ.
 
Import Qcjy QcjV QHL QMP Qb6 QcjQ Qci0 QdyE QdyG Qcjq Q1L QcCt QcCx QcDZ QcDE QcDF QcDG Qcjm QqP Qcjn Qcjw Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd QcCP QcCR Qcjp QbKC QMo Qh4 QXC Qap QZ QmS Qb2 QdA Qci1 QfP Qb6 QeH QfH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.

Import QbJq Qc6 Qgj QxU Qah Qcjx.
Section Words.
Context {YiC:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R/\Yby s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)ev addresses Ex).

Theorem journal_loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(Yku field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
QJ.entry_call x(strlit "htab_set")(Ym2 field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->(live call/\YcU call tx) ->Yeg tx log call ->(untouched_message msg)call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Yb5 20 Kx key
end) ->(live z/\YcU z tx) /\Yeg tx log z/\(untouched_message msg)z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "htab_set") (Ym2 field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(Yz6 x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,
List.In row(YzU side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj call(YJ3 side bs tx msg)(record_offset row)=Word dst ->
Y7 call bs tx msg fence first Kx ->
(match side with Some block=> (block=true ->row=YaF) /\Yb5(record_key_size row)Kx actual|None=>True end) ->
Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->
Yeg tx log z/\(untouched_message msg)z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v
(Yid call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only&Size&Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b&len&O&C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some true)YaF Kx ltac:(apply in_or_app;right;now left)I Slot R
(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R
ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpb start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns
ltac:(unfold YzU,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(Yns key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yj call msg 152=Word tab);unfold Yj.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.

End Words.
End QdyQ.

Module QdyR.
 
Import Qcjr QZN QSt Qck0 Qaz QgG Qcjg QkU Qck4 QaW QdyE QdyO QU QbR Qcjn QcCv Q1L QcCx Qcjm QqP Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcjp QAF Qchr QuL QCu Q9B Qcd QcM QhF QNU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.


Import Qck5 Q6z QHJ QbiO QdA Qb2 Qm1 Qah Qax Qjd Q2g QG Qac.
Import lemmas.
Section Words.
Context {YiC:MessageWords}.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynj root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp/\len=32)in
live owns s ->exists en fin,reached root s YiD en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(YiD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\
live larger en/\Yb5 32 larger hp/\(YcU s tx ->YcU en tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(YlE _ hq hp Hq H)as ->.
destruct(YitC s t hp clen _ _ _ ret Ms H Cap Clen(Yfst start s M Base Root)Run)
as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ylo hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yz)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(YgrF s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)
ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YB].
rewrite(Yns hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.

End Words.
End QdyR.

Module QdyS.
 
Import Qcjr QZN QSt Qck0 Qaz QgG Qcjg QkU Qck4 QaW QdyE QdyO QU QbR Qcjn QcCv Q1L QcCx Qcjm QqP Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcjp QAF Qchr QuL QCu Q9B Qcd QcM QhF QNU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.


Import Qck5 Q6z QHJ QbiO QdA Qb2 Qm1 Qah Qax Qjd Q2g QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qck6 Qck7 QiD Qbp QdyE QdyR.
Section Words.
Context {YiC:MessageWords}.
Theorem reserved_set_code(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp/\len=32)in

Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x/\YcU x tx in
(forall en x y v dst desc,reached root s YiD en ->reached YiD en(Yh guestFn_jset)x ->
Yb5 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->
Yj x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->
(forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->
live owns s ->YcU s tx ->(live owns t/\YcU t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)
as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&Words&Rows&TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback msg bs tx log fence).
set(Q:=fun y=>Q0 y/\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yl y=Yl x ->Q x ->Q y).
{ intros x y My E((Jx&Rx) &TrackX).
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(YcU(Yl y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)
by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YitG en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(Yn _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx&Rx) &J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy&Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L
(Nm _(or_intror(or_intror(or_introl eq_refl))))
(message_words_low x y bs tx msg fence first larger h0(proj1(proj1(proj1(proj2 Jx)))) (table_heap_before _ _ _ _ Fm) (fun a Fit _=>table_older_words _ _ _ _ Fm a Fit))Fee St). }
destruct(Same fin t(YQ _ _ _ _ Run Ms)Back End)as((Lt&Rt) &Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yd0 t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.

End Words.
End QdyS.

Module QdyT.
 
Import QaQ Qcjr QZN QSt Qck0 Qaz QgG Qcjg QkU Qck4 QaW QdyO QbIu Qa2 QaU QbG QfP Qck8 QckC QbE8 Qtm QcCj QcCe QpP QdW QaV QdC QaA Qar QiD QJ QdyE QdyS QU QbR Qcjn QcCv Q1L QcCx Qcjm QqP Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcjp QAF Qchr QuL QCu Q9B Qcd QcM QhF QNU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.


Import Qck5 Q6z QHJ QbiO QdA Qb2 Qm1 Qah Qax Qjd Q2g QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qck6 Qck7 QiD Qbp QdyE QdyR.
Section Words.
Context {YiC:MessageWords}.

Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycs call ->
reached Ycs call Yiv hs ->Ya hs(strlit "authority")key ->Yb5 20 owns key ->
lreach Yiv hs q u ->YN q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yaf o ->lower<=clock t ->
YH child ->(forall a len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->
YbM bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yj head msg 152=Word tab ->
(forall x,reached Ycs call(Yh guestFn_jset)x ->Ybt x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child addresses Ex in
(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycs call p x ->Ya x(strlit "addr")key ->Yb5 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->YcU x tx ->(live R y/\YcU y tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->
live owns s ->YcU s tx ->(live owns t/\YcU t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(Yn _ _ _ _ _ _ Hs(Yac _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfWz call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(Yhja hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcF u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbK _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base(Yn _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Yka)ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))
row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (Yn _ _ _ _ _ _ Visit Rj))ltac:(left;apply Sub;left;right;split;reflexivity)
_ _ _(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
YiD en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaO _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind
(Yn _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.

End Words.
End QdyT.

Module QdyU.
 
Import Qcjr Qck4 Qcjg QEP QFr QaW QdyE QdyO Q1L QckE QckF QJ5 Q6y QnK QTd QYg QB9 QVj QckB QdC QbKu Qd5 QckA QcDk QcDj QcD2 Qjz QcCd QgO QBw Qb8N QcDE QcDF QcDG Qcjm QqP Qcjn Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd QcCP QcCR Qcjp QbKC QMo Qh4 QXC Qap QZ QmS Qb2 QdA Qci1 QfP Qb6 QeH QfH.
Section Words.
Context {YiC:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R/\Yby s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkT written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(Yh guestFn_jset).

Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start commit en ->lower<=clock t ->
Ybt en log ->
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->YH ev ->
YbM bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->Yj head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t/\(YcU en tx ->YcU t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(YcU en tx ->YcU x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(YitJ start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yo;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yj;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YC3 s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YUo s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(YZx en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YO9 u v value Mu(Y8q u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym3 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:Ybt u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YitK start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyE en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(Yx1 en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns Yvy dst key val value
Mu ltac:(apply Base;left;right;split;reflexivity)_ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(Yerf en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_& (Sc&_) &_).
destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(YQ _ _ _ _ Run Map)))as(Lt&Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.

End Words.
End QdyU.

Module QdyV.
 
Import Qcjr QSt Qcjg QkU QdyE QdyO Qcjq Q1L QcCt QQL Qbp QckH Qcjn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QaU Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QJ QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH Qae Qad QbA Qbb QZ QU QbX Qab Qaj QN QT QQv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qrq Q8Q Qbg Qag Qac QNR Qao QaV Qa3 Qah ProtectedGlobal Qb3e Qxo QaM QdW Qb0F Qam.
Import Qcw Qbq Qgj QxU.

Import QS7 Qb3f QAF QcCM Qchz Qcht QG Qap QY QZ Qbh QcR Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjp QBw QbKC Q6y QUE QMo.
Section Words.
Context {YiC:MessageWords}.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\YcU u tx).


Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_nonce(s t:S)ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->
YH ev ->owns fence(w2n first-w2n fence) ->
evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->
evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YA7 ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yl v=Yl u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YitM s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YQ _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_&_& (h&a0&b0&H&Al&Cap&_) &_) &_) &_).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0) &J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region
Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (message_words_low sub y bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a Fit))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby y msg).
{ exact(YGg sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(YlE sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YE8 sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YOZ written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(YuD sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yun sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu1 sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.

End Words.
End QdyV.

Module QdyW.
 
Import QckJ Qcjr Qa3 QkU QaC Qah QdyE QdyO Qcjq Q1L QcCt QQL QU Qcjo QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam.
Local Opaque evaluate Yi guestAst.


Import Qtm QOj.

Import SourceSemantics Parameters.
Import QBw Q8S QbIV QbIU QeH QnK QfH Qjd QF1 QbQ QZ Qad Qae Qbh.

Import QpP Qa2 QMo Q6y.

Import QbKC QAF Qchz Qcht Qap QbZ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjn QbIu QcCe QcCE Q0L QdZ.

Import Qcjk QciW QcCs Qnw Qve Qah Qir Qci QaR QeH Qbb QiD.
Section Words.
Context {YiC:MessageWords}.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0(watch:word 64->Prop)child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygg head ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->
lreach Ygg head q u ->YN q(strlit "htab_set")args ->
QJ.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(body,entry)=(o,t) ->Yaf o ->
Yo head initial ->w2n initial<=w2n Yz ->
Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n Yz<=w2n c) ->
YH child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in
live entry/\YcU entry tx ->cache_below entry written ->
(live t/\YcU t tx) /\cache_below t written/\
(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(Yhjj head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Yhjh head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcNe _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YoS _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yun entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbG journal_key _(Ybx journal_key 10)(Yh guestFn_htab_set)
ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YisA entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yj;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

End Words.
End QdyW.

Module QdyX.
 
Import Qcjr Qcjt QcjV Qcjg QgG Qaz QaW QaQ QdyE QdyO QdyP Qcjq Q1L QcCx Qcjm QqP Qcjn QiD QbG QU Qao QckN QbiN QbIY QbEI Q1B QdA QaR Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcjp QAF Qchr QuL QCu Q9B Qcd QcM QhF QNU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.

Import Q0L QckO QRc QbMC QaB QHu Qm6 Qcjw QaA Qar QxU Qc6 Qgj.
Section Words.
Context {YiC:MessageWords}.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YlH x ->
QJ.entry_call x(strlit "recover_authority")[Ysk]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
YH child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child in

(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->
Yj head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yaf o ->
live x/\YcU x tx ->exists key,rv=ValWord key/\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(YjX owns key)written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child owns(fun p len=>p=key/\len=24)t/\YcU t tx/\Yb5 20(YjX owns key)key/\
(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YN YlH(strlit "recover_authority")[Ysk])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yy y=Yy s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z YlH child[Ysk]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))
as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YQ _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YQ _ _ _ _ Run Mx).
destruct(Ydh u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)
as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(YfwA call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaD _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YQe warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(Yz6 call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yj call child 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yj call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(YjX owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(Yzg z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=YjX owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YQ _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own)Order Fr fin t Mf(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YA7 fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback msg bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z YlH[Ysk]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yj sub msg 152=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v
Full ltac:(now left)I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.

End Words.
End QdyX.

Module QdyY.
 
Import QZN QSt QHL QMP QaC QkU Qf7 QdyE Qcjq Q1L QcCt QcCx QcDZ QcCv Qcjm QqP Qcjn QNU QXC Qa3 Qau Qaj QbMH Qfc Qag Qnc Qda Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QclP QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG QuR.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG QuR.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1 QuR.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QCR Qb3l QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 Q8Q QNR QdP Qbw Qb3k QYg QTd Qas Qa5.
Local Opaque evaluate Yi guestAst.

Import QcG9 QYg QbKu QcGA.

Import QAF QCu Qchr Qb9I Qb3L Qa8 Qf8 QbHx QaF3 Qe3 Qdk Qap Qae Q9B Qb3k Qd0 Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs QuR.

Import Qcjp QZA QGY QOj QBw QMo Qcjr QdyE QdyO.
Section Words.
Context {YiC:MessageWords}.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after child ->
reached Yax after YaY depth ->Yy depth=Yy after ->
reached YaY depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->YaW r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child addresses Ex in
live entry/\YcU entry tx ->(live t/\YcU t tx) /\
(owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yeg tx log entry ->(untouched_message msg)entry tx fence ->
Yeg tx log t/\(untouched_message msg)t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y2b entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yun entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlE entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybc start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry pl D Origin
(Yn _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y4q input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yho after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yo in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbG key _(Ybx key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yap _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YjQ entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qah.entry_ok journal_key Yqs)(functions guestAst)=true/\
keeps_key journal_key Yqs after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)
ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx
(Yap _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);
apply Names;cbn;tauto. }
destruct(YES _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y2H depth entry _(YP _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(Ye0Z input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(Yhjl entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWh entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yei t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhjn entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(YuD entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry a D Origin
(Yn _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y2p child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YTC entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhqg t tx hp top Rows Sp1))))|].
split.
*unfold Yj in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.

End Words.
End QdyY.

Module QdyZ.
 
Import QHL QMP QSt Qcjg QaC QkU Qaz.

Import QZN QdyE Qcjq Q1L QcCt QcCx QcDZ QcDM Qcjm QqP Qcjn Qah Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaW Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f Qci5 Qcjp Qcjr QcCQ QBw QMo QQL Qjz QUE QXC Q6y Qtm QNU QdyE QdyO.
Section Words.
Context {YiC:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)ev addresses Ex u/\YcU u tx).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Theorem authorization_key_write(s t:S):
mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.

pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlE s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply YlF;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k _;rewrite Gl;reflexivity).
destruct(YhkU s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)
Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>Yhj5 s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(Yhkp s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(YuD s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yun s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaW o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call(Yku tab)u ->
YN(Yku tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).

Theorem loop_key_sites lower(origin:S)body call:
mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->
reached Ycs origin body call ->mapped call ->
YH ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
loop_set_sites lower body call ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &dst& ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydj Ycs=true)
(Yn _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcF x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjp en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog
_ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)
Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Yka.
- intros;apply W;lia.
Qed.
End Storage.

End Words.
End QdyZ.

Module Qdya.
 
Import QZN QSt QHL QMP QaC QkU Qf7 QdyE Qcjq Q1L QcCt QQL QckS Qcjm QqP Qcjn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Q91 Qv7 QnP QyC Qqv QPY Qao QcR Qce QbX QI7 QOD Qts QbZ Qbn Qau QoA QnK QeH QfH QBD QaI QiC QcJ QiI QaR QIp QbJh Qh4 QaA QbG Qar QgE QfP Qaq Qe3 QdQ Qks Qbp Qad QY QZ Qae QWn QDQ Qg7 Qjs Qabt Qeh QaF Qb7 QaN Qdk Qaa Qac Qag QaV QJ Qaf QG QQ QN QT Qab QaL Qfc QU Qaj Qai Qbh Qbi Qcf ProtectedGlobal Qah Qa3.
Import QzG Qb3E QbJp QE7 QEp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbJo QbJr Qgj QxU Qb3O Qd0 Qan QgZ Qcw QDn Qaz QS7 QaF QbJs QacD QQE QGY QiW Qam Qf8 Qrq QAN QI3 QI9 QbJt QXC QbK9 QbHx QbK0 QbK2 QbJy QacN QQv Qbw QLw QbJv QbJu QbJx QK0 QtT Qb3F QbG Qap QOj QF1 Q6c QUE Qtm QbQ Qjd Qjs Qbq Qc0.

Import QNU QbKC QBw Q8S.

Import QCk Qbu Qah.

Import Qcjp QAF Qcht Qchz QbQQ Qbg QiZ.
Import HostMemory.
Section Words.
Context {YiC:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@YoY f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@QiZ.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbQ 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YoY in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.



Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):
let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 frame msg tab a)frame addresses Ex in
mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->YoY f=true ->QJ.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->live call/\YcU call tx ->(live t/\YcU t tx) /\
(w2n log+YJ<=w2n tx ->Yeg tx log call ->(untouched_message msg)call tx fence ->
Yeg tx log t/\(untouched_message msg)t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yir pl bo a \/Yh6 frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(YitT x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.

pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yepy x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YgR body call a(proj1 M)(YQ5 x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top
(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _(message_words_low call t bs tx msg fence first owns hp(proj1(proj1 Gr))Ptr(fun a Fit _=>Low a Fit))Fee0 St);now rewrite Globals. }
split;[|exact(YE8 call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(Yu1 call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(YXE frame Fr).
Qed.

End Words.
End Qdya.

Module Qdyb.
 
Import Qcjr QSt Qcjg QkU QdyE QdyO Qcjq Q1L QcCt QQL Qcjo QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam.
Local Opaque evaluate Yi guestAst.


Import Qtm QOj.

Import SourceSemantics Parameters.
Import QBw Q8S QbIV QbIU QeH QnK QfH Qjd QF1 QbQ QZ Qad Qae Qbh.

Import QpP Qa2 QMo Q6y.

Import QbKC QAF Qchz Qcht Qap QbZ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjn QbIu QcCe QcCE Q0L QdZ QiD.
Section Words.
Context {YiC:MessageWords}.
Local Example accepted_calls:
allcalls(strlit "recover_authority")Yiv=[] /\
allcalls(strlit "validate_authorization_checks")Yiv=[].
Proof. vm_compute;split;reflexivity. Qed.

Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=YkT written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby s msg) /\
Yig s written second/\forall a,watch a ->memory s a=memory head a.

Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\YcU u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a.

Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem accepted_body_run(m last:S)r:
mapped start ->reached QG.entry_call start Ygg head ->
lreach Ygg head Yiv m ->
evaluate(Yiv,m)=(r,last) ->YaW r ->lower<=clock last ->
(forall q f xs u b ls rt o t,YIZ f=true ->
f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->
lreach Yiv m q u ->
YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->
live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YA7 s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YIZ f=true ->
lreach Yiv m q u ->
YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(YfB _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Ybok q=true ->lreach Yiv m q s ->evaluate(q,s)=(o,t) ->
YaW o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Yac _ _ _ _ Lex)as Visit.
pose proof(Yfl1 start s q(proj1 M)(Yn _ _ _ _ _ _ Global(Yn _ _ _ _ _ _(Yac _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Yfkw s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)
as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Yac _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yun s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YOZ written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Ylo _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(YuD s mid written second hp _ Pair H Top(Ylo _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns
(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))
D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0
(Names journal_key ltac:(discriminate)) (message_words_low s mid bs tx msg fence first owns hp(proj1(proj1 Tables))H(fun a Fit _=>Cells a(or_introl Fit)))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(YlE s h0 hp H0 H)as Eq0;subst h0.
refine(YE8 s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top(Ylo _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_
D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(Yu1 s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned
H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)
(Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yj;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yab hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach Yiv m YTv mid)by(exact(YpL _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEc YTv mid Joint(fun _=>false)Yit4 Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(YpL _ _ _ _ _ _ At V)as Caller.
pose proof(Yac _ _ _ _ Caller)as VC.
pose proof(YbK _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaO _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(Yit5 f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YQ _ _ _ _ Pub Mm) (f_equal(@Yy _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(YhjU m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.

End Words.
End Qdyb.

Module Qdyc.
 
Import QaC Qcjf Qcjt Qcjg QcjQ QdyG QdyN QdyP QgG Qcjz Qci0 QdyQ Qcjj Qcjq QckD Q1L QdyT QckG QdC QdyU QdW QckI QcCj QcCV QdyV Qcjm QqP Qcjk QckK Qau QdyW QckM QcCo Qcjn QckL Qci QiD QcCE Q0L QckP QdyX Qcjy Qah Qa9 QcyF QxU QdyY.

Import Qcjr QckR Qby QDn QaA Qar QdyE QdyO QdyZ QuR QhQ QckN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Q91 Qv7 QnP QyC Qqv QPY Qao QcR Qce QbX QI7 QOD Qts QbZ Qbn Qau QoA QnK QeH QfH QBD QaI QiC QcJ QiI QaR QIp QbJh Qh4 QaA QbG Qar QgE QfP Qaq Qe3 QdQ Qks Qbp Qad QY QZ Qae QWn QDQ Qg7 Qjs Qabt Qeh QaF Qb7 QaN Qdk Qaa Qac Qag QaV QJ Qaf QG QQ QN QT Qab QaL Qfc QU Qaj Qai Qbh Qbi Qcf ProtectedGlobal Qah Qa3.
Import QuR QzG Qb3E QbJp QE7 QEp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbJo QbJr Qb3O QgZ Qcw QS7 QaF QbJs QacD QGY QAN QI3 QI9.

Import QbK9 QbHx QbK0 QbK2 QbJy QacN QQv QbJv QbJu QbJx Qb3F QbG Qap.

Import QbKC QBw Q8S QCk QbKl QbIa QbIb Qas Qaq Q1B QbKA Qa2 QMo QbKB QLv QGO QckT Qcjp QckU QdyE Qdya Qcjc QcyG QNU QOj QF1 Q6c QUE Qtm QbQ Qjd Qbq Qc0 Qac.

Import Qd0 Qan QcyE QgE QaR QaM Qai Qh4 QQE.

Import QLw QtT QXC Qks QbJt QZh Qbh.

Import QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap QckV QRc QbIY QdA Qm6 QcCG QbJ0 QeH QckW QckY QckZ QbIu QcCi QdZ Qa2 QBw QOj QpP QdyE Qdyb.
Section Words.
Context {YiC:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycs call ->Yy call=Yy after ->
(exists depth,reached Yax after YaY depth/\Yy depth=Yy after/\reached YaY depth Ycs call) ->
YF call frame ->Yyn after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YAr head Ymd written 20 24 second ->YxE head second upper 20 24 ->Data frame head ->YRe call head written ->
reached Ycs call Ygg head ->evaluate(Ygg,head)=(r,last) ->YaW r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last/\(loop_rollback msg bs tx log fence head ->loop_rollback msg bs tx log fence last) /\forall a,Yh6 frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->YhA start pl ->w2n YG<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start Yax after ->
opened_child_layout after frame ->YrF after msg bs ->
YM8 after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\
Yby after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
YbM bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached Yax after p x ->Ybt x log) ->
YcU after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbh.reached_byte_order _ _ _ _ Global),(Qbh.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yx6 after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(YfqS call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(YfqX written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(Y8W head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yo in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yz<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y2p frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower Yax after msg packet Yax after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yj head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yj head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yj head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback msg bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\YcU x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YjX owns key)hp second watch frame owns(Extra key)x/\YcU x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(YjX owns key)L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YA7 x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YjX owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach Ygg head YlH sc ->
QJ.entry_call sc(strlit "recover_authority")[Ysk]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
(exists q,lreach YlH sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yaf o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key/\
Ext key t' /\Yb5 20(YjX owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))as Rc.
pose proof(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(Yn _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YA7 x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Yit1 after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Y8W head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(Yd0 y bs tx msg fence first(YjX owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YjX owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached Ycs call b entry ->mapped entry ->
(forall field x,reached b entry(Yku field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key/\Yb5 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(Yn _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(proj1 Mcall)
(eq_refl:keeps_key sk_key Ydj Ycs=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Yb5 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
|reached _ _(Yku ?field)_=>
destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(Yn _ _ _ _ _ _ ToCall(Yn _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=YjX owns selected in YIZ f=true ->List.In f loop_readers ->
lreach Ygg head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(b,entry)=(o,y) ->Yaf o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,Ya entry(YitQ f)key/\Yb5 20 R key) ->
E0 selected entry ->E0 selected y/\(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbK _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(Yku field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key/\Yb5 20 R key).
{ intros field x Vis Ne.
rewrite(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YitR entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(Yn _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach Ygg head YlH sc ->P sc ->
lreach YlH sc q u ->YN q(strlit "validate_authorization_checks")xs ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yaf o ->lower<=clock y ->
exists key,Ya u(strlit "rec")key/\Ext key y/\Yb5 20(YjX owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(YpL _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lq))as Mu.
destruct(YitY sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz
(ex_intro _ YPD Path0)En Run Logic.I Old))
as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key
ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(Yitb head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YitX head sc y o lower P(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y4K check[Ysk;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y
Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=YjX owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key)
(Inc _ _ Own)Order Rec Outside m y o M(Yn _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(YpL _ _ _ _ _ _ Lex Path)as Lq.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(YoY f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)
Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiH _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(YitW head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(Yhje f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycs call p x ->Ya x(strlit "addr")key ->Yb5 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in
live x ->YcU x tx ->(live y0/\YcU y0 tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(Yn _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YitO _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa(Yn _ _ _ _ _ _ Global VisX)ClockX
(JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yae _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out
M Base0 Global(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link
(fun x AtX=>JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yhja m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcF u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaO _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(Yn _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg
ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiH _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yae _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0(Yn _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&_&Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH&Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&J&_).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.

End Words.
End Qdyc.

Module Qdyd.
 
Import QcjQ QZN Qth QkU QcjY QYY QqP Qf7 QgG QdyE QdyG QdyL QuR Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QclP QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG QuR.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaW Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f QuR.
Section Words.
Context {YiC:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Definition journal_read_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaW o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call(Yku tab)u ->
YN(Yku tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem storage_journal_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
YH ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
journal_read_sites lower body call ->
account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(Yn _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcF x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjp en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog
_ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)
Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Yka.
- intros;apply W;lia.
Qed.
End Storage.

End Words.
End Qdyd.

Module Qdye.
 
Import QcjQ QZN Qth QkU QcjY QYY QqP Qf7 QgG QdyE QdyG QdyL QuR Qfc Qag Qnc Qda Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QclP QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG QuR.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG QuR.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1 QuR.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QCR Qb3l QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 Q8Q QNR QdP Qbw Qb3k QYg QTd Qas Qa5.
Local Opaque evaluate Yi guestAst.

Import QcG9 QYg QbKu QcGA.

Import QAF QCu Qchr Qb9I QeH Qb3L Qa8 Qf8 QbHx QaF3 Qe3 Qdk Qap Qae Q9B Qb3k QZ Qd0.
Section Words.
Context {YiC:MessageWords}.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after ev ->
reached Yax after YaY depth ->Yy depth=Yy after ->
reached YaY depth YaI en ->reached YaI en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->YaW r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut
(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YP _ _ C _ _ Hit)as Code.
destruct(Y2b s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybc(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(Yn _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read s w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yka).
pose proof(Y4q input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YjQ s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yho after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qah.entry_ok journal_key Yqs)(functions guestAst)=true/\
keeps_key journal_key Yqs after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)
Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore
(Yap _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(Yeq6 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yd0 s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yho after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(Yap _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)
Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YTC s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YN2 t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YES _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y2H depth s _(YP _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf5y input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.

End Words.
End Qdye.

Module Qdyf.
 
Import QZh QcjQ QcjR QcjS QcjX QcjY QcjW QcyJ QcyK QaC QdyE QdyG QdyH QdyI QdyJ QdyK QdyL Qdyd Qdye.

Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap Q9M Qjs QaL.

Import QdyE QdyM.
Section Words.
Context {YiC:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns/\Yby s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yah
(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Yax after ->
wrapper_packet_origin start lower Yax after msg packet ->Covered ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->YF after frame ->mapped depth ->
reached preparation after YaY depth ->Yy depth=Yy after ->

w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
owns fence(w2n first-w2n fence) ->
(forall en,reached YaY depth YaI en ->Ygb en(frame+n2w 112)%w) ->
YjKR start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
QdyM.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
Yj after frame 112=Word msg ->
forall site f args x body ls rt o y,YC6 f=true ->YN site f args ->
reached YaY depth site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(Yn _ _ _ _ _ _(YrH after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycf depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:YdS frame)by(apply YkJ;rewrite<-(proj2 M);
apply(Ycf depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yak _ _(proj1 active_writer_table)YaY depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YC6 in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(Yd3c depth x frame msg te site(proj1 M)Ev Dom ltac:(unfold Yj in*;rewrite Mem;exact NZ)
ltac:(unfold Yj in*;rewrite Mem;exact Env)ltac:(unfold Yj in*;rewrite Mem;exact Zero)Visit)as Bad.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbK YaY depth site x _ args YaI ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut
(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)
by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(Yn _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbK YaY depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Sub))Rec RegionR Init
(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower Yax after p sub Decls Begin Origin(Yn _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd
(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbK YaI call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(Yn _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(Yn _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qgj.Ysi fn setloc out result CoverR Rec MapA(or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qgj.Ysi
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YR guestAst _ s0 Decls))).
pose proof(Yn _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0(Yn _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower Yax after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfq5 u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.

End Tail.

End Words.
End Qdyf.

Module Qdyg.
 
Import Qcjc Qcje QNU QOj QF1 Q6c QUE Qtm QbQ Qjd Qbq Qc0 Qac Qd0 Qan Qcjd QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qci8 Qbh QzG QK0 QR9 QEp QDn QS9 Qgj QdA Qci4 QxU Qci5 QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap Qd0 Qan QcyE QgE QaR QaM Qai Qh4 QQE.

Import QLw QtT QXC Qks QbJt QZh Qbh.

Import QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMv QMA QuL Qn7.
Import HostMemory.

Import QUd QVO QaU QdG QUa Qaq Qap QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMv QMA QuL Qn7.
Import HostMemory.

Import QUd QVO QaU QdG QUa Qaq Qap QcyH QcyG QZh QuR QPS QckU Qdk QdyE Qdyc.
Open Scope N_scope.
Import QPS Q9M QcyL QcyH Qcjf QcjQ Qcjg QZh QcyG QaE Qat QMP Q1h QHL QdyE QdyG QdyN Qdyc Qdyf.
Section Words.
Context {YiC:MessageWords}.

 
Theorem ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
reached QG.entry_call start Yax p ->
ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->
words_kept msg p ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->
Yeg tx log s/\(untouched_message msg)s tx fence.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;exact I).
assert(Cover:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)
by(intros b len[I|I];[left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yc6(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Yka _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child
D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack
PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(YjKT start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child
D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target
Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
assert(Keep:forall q:S,Yeg tx log q/\(untouched_message msg)q tx fence ->Y7 q bs tx msg fence first owns ->
Yy s=Yy q ->memaddrs s=memaddrs q ->be s=be q ->Yeg tx log s/\(untouched_message msg)s tx fence).
{ intros q(Fq&Uq)Tq Eq Dq Bq.
exact(same_journal bs msg tx log fence first owns ltac:(lia)q s Tq Region Eq Dq Bq Fq Uq). }
destruct(YaN YI preparation p)as(work&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp&_&Bp&_).
destruct(YBd p s work(proj1 Ma)Run W)as[(Same&_)|(depth&finish&v&j&_&Entry&Body&_&Same&_&_&To)].
- exact(Keep p(conj Fee Storage) (proj1(proj1 Live))Same Dp Bp).
- pose proof(Yn _ _ _ _ _ _(YrH p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbh.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaO _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached YaY depth YaI en ->Ygb en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycu _ _ _ U P)as(Up&Pp).
refine(Yt4 start p depth en cut child _ M(Qau.Yae _ _ _ D)Up Pp
(Yn _ _ _ _ _ _ Root(YrH p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth
(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)
by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby depth msg)
by exact(Yx6 p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 Md);
apply(Ycf depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)
depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body I ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child
D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct End as(DataF&JF).
exact(Keep finish JF(proj1(proj1(proj1 DataF)))Same ltac:(congruence)ltac:(congruence)).
Qed.

End Words.
End Qdyg.

Module Qdyh.
 
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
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

Import Qae QaK Qiy Qak QaG QbI.

Import QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyI QcyM QclS Qclm QdyE Qdyg QdyF.

Import Qaf QkT QgI QRx QdW Qj3 Q2z QaM Qdy7.
Section Words.
Context {YiC:MessageWords}.
 

Theorem YlxM input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x:state 64 HostMemory.HostMemory)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->Yb1 start cut ->
reached QG.entry_call start Yax p ->
ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->
words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached Yax p Ycg x ->
evaluate(Yrz,z)=(None,x) ->Yy z=Yy s ->(exists w,Ya z(strlit "snapshot")w) ->
clock x<=clock s ->
forall u z0 r,reached Ycg x prologue u ->Yl u=Yl x ->
evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->cut<=clock z0 ->
(YF x child ->forall m,Yj u child 112=panSem.Word m ->~Yiw u m ->Yfvq u) ->
forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)start v/\
fee_rows msg tx log fence v/\YF x child/\Yj x child 112=panSem.Word msg.
Proof.
intros D start U P Seeds Rp Open KeptP Prep PX Store Same Snap Txs u9 z0 r Site SameU Body Finished Cut Raw site0 v0 args0 At1 Here1.
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
set(Live:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
assert(Tx:clock z0<=clock x).
{ pose proof(YaE _ _ _ _ Site)as T1;pose proof(evaluate_clock _ _ _ _ Body)as T2;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct(ordinary_preparation input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child
D U P Rp Open Prep Ts)as(LiveS&Fields&Active).
pose proof(ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child
D U P Rp Open KeptP Prep Ts)as FeeS.
destruct Open as(Orders&Origin&Names&_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjKU input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)
as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;left;left;left;exact I0).
assert(Cover:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)
by(intros b len[I0|I0];[exact(Sub _ _ I0)|right;exact I0]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YJ<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Ycg x)by exact(Yn _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YQ _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(YgG s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
enough(Both:Live v0/\Rows v0).
{ exact(conj(proj1 Both)(conj(proj2 Both)(conj ActiveX(eq_trans Slot(proj1(proj2 Fields)))))). }
destruct(Ycu _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
rename u9 into u.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x u SameU LiveX)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals x);exact ActiveX. }
assert(SlotU:Yj u child 112=Yj s child 112).
{ exact(eq_trans(f_equal(fun q=>Yj q child 112)SameU)Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
s x u hp child LiveS HF SameU SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut(path_mapped _ _ _ _ Mx Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(Yn _ _ _ _ _ _ PX Site)as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P(Yn _ _ _ _ _ _ RX Site)O
(fun q R=>Names _ q(Yn _ _ _ _ _ _ FromP R))
Geo(path_mapped _ _ _ _ Mx Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
assert(Emit:forall rn,YSJ(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(YlxH input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur
(Yn _ _ _ _ _ _ RX Site)SameU Body Finished ltac:(lia) (Raw ActiveX)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YgG x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YlxF Step u z0 v0 r cut site0 args0 _(path_mapped _ _ _ _ Mx Site)
(conj LiveU(FrameRows x u SameU LiveX FeeX))Body Cut _ _ At1 Here1).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yo;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcF x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ RX Site)Visit)Room Cover BsKey KeyLog
Sn Rc QS QR(fun q R=>Names _ q(Yn _ _ _ _ _ _ FromP(Yn _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.

End Words.
End Qdyh.

Module Qdyi.
 
 
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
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

Import Qae QaK Qiy Qak QaG QbI.

Import QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyI QcyM QclS Qclm Qdyg QdyF.

Import Qaf QkT QgI QRx QdW QdyE Qd2V Qd2E Qd2Z Qd2a QuR.
 
Import Qj3 Q2z QaM Qdy7.
Section Words.
Context {YiC:MessageWords}.
 

Theorem YlxN input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x:state 64 HostMemory.HostMemory)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->Yb1 start cut ->
reached QG.entry_call start Yax p ->
YCr start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->
YBy start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->
words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached Yax p Ycg x ->
evaluate(Yrz,z)=(None,x) ->Yy z=Yy s ->(exists w,Ya z(strlit "snapshot")w) ->
clock x<=clock s ->
forall u z0 r,reached Ycg x prologue u ->Yl u=Yl x ->
evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->cut<=clock z0 ->
(YF x child ->forall m,Yj u child 112=panSem.Word m ->~Yiw u m ->Yfvq u) ->
forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start v/\
fee_rows msg tx log fence v/\YF x child/\Yj x child 112=panSem.Word msg.
Proof.
intros D start U P Seeds Rp Orders Open KeptP Prep PX Store Same Snap Txs u9 z0 r Site SameU Body Finished Cut Raw site0 v0 args0 At1 Here1.
set(Live:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
assert(Tx:clock z0<=clock x).
{ pose proof(YaE _ _ _ _ Site)as T1;pose proof(evaluate_clock _ _ _ _ Body)as T2;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&_).
destruct(YjOM input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child
D U P Nib SpPl PlBs Protect Geo BsKey KeyLog Room Span Rp Open Prep Ts)as((LiveS&Fields&FeeN&_&Active) &_&Cells&_).
assert(FeeS:fee_rows msg tx log fence s).
{ split;[exact(proj1 FeeN)|split;[exact(proj2 FeeN)|]].
apply(message_words_keep p s msg);[|exact KeptP].
intros i I;apply Cells;unfold message_offsets in I;cbn in I;intuition lia. }
destruct Open as(Origin&Names&_).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjKU input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)
as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Protect;left;exact I0).
assert(Cover:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)
by exact Protect.
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YJ<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Ycg x)by exact(Yn _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YQ _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(YgG s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
enough(Both:Live v0/\Rows v0).
{ exact(conj(proj1 Both)(conj(proj2 Both)(conj ActiveX(eq_trans Slot(proj1(proj2 Fields)))))). }
destruct(Ycu _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
rename u9 into u.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x u SameU LiveX)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals x);exact ActiveX. }
assert(SlotU:Yj u child 112=Yj s child 112).
{ exact(eq_trans(f_equal(fun q=>Yj q child 112)SameU)Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
s x u hp child LiveS HF SameU SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut(path_mapped _ _ _ _ Mx Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(Yn _ _ _ _ _ _ PX Site)as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P(Yn _ _ _ _ _ _ RX Site)O
(fun q R=>Names _ q(Yn _ _ _ _ _ _ FromP R))
Geo(path_mapped _ _ _ _ Mx Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
assert(Emit:forall rn,YSJ(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(YlxH input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur
(Yn _ _ _ _ _ _ RX Site)SameU Body Finished ltac:(lia) (Raw ActiveX)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YgG x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YlxF Step u z0 v0 r cut site0 args0 _(path_mapped _ _ _ _ Mx Site)
(conj LiveU(FrameRows x u SameU LiveX FeeX))Body Cut _ _ At1 Here1).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yo;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcF x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ RX Site)Visit)Room Cover BsKey KeyLog
Sn Rc QS QR(fun q R=>Names _ q(Yn _ _ _ _ _ _ FromP(Yn _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.

End Words.
End Qdyi.

Module Qdyj.
 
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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh Qae QaK Qiy Qak QaG QbI QaC QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr Qczd Qd2X Qd2E Qd2V Qd2Z Qd2a Qd2h Qd2g QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh Qae QaK Qiy Qak QaG QbI QaC QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qdi QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr Qa7 Qfa Qdn Qfk QCW Qdk Qe3 QdQ QaL Qag QaY QdCl QdE8 Qd5m QvD Qcf.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import QT QU Qax Qdv QdG Qaf Qao QJ QN Qam QHM Qa6i Qa6r Qa2j QaAK Qgw Qbl Qbx Qdan Qj4 QaU QacM Qbw Qag.

Import Qyv QGG Qd5m Q2z QdEA Qd2X Qd2V QPS Qmb Qbg QkT Qci QdZw Qdao Qdy7 QdyE QdyF Qdva QdyB.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).

 

 
Theorem YlxO(en:T):code en=Yi ->
(forall c x args,reached prologue en c x ->YN c(strlit "run_precompile")args ->frame_values x) ->pairs_ok prologue en.
Proof.
intros C Values.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YP _ _ C _ _ At)as Cx.
assert(b=YNK)as ->by(rewrite(Qci.entry_body x _ _ _ _ _ Cx En);reflexivity).
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl);exact(Values c x args At Here)].
Qed.

 
Theorem YlxP input ctxt s0 k(x u z0 p:T)r msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(0+1) ->YC QG.entry_call start(0+1) ->
Yb1 start(0+1) ->YjXf start(1+1) ->
2+1<=clock z0 ->
YiNx start x p msg \/Yaov start x p msg ->
reached Ycg x prologue u ->Yl u=Yl x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->
(forall child m,YF x child ->Yj u child 112=panSem.Word m ->~Yiw u m ->Yfvq u) ->
w2n msg+176<=scratchStart/\
forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->
exists child,YF x child/\Yj x child 112=panSem.Word msg/\Yj v msg 96=Yj p msg 96.
Proof.
intros D start U P Seeds Ret2 Late Cases Pro Same Run NoErr Above.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YaE _ _ _ _ Pro)as Tu.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
destruct(Ycu _ _ _ U P)as(U2&P2).
set(W:=(fun i v=>v=Yj p msg i):MessageWords).
assert(K:@words_kept W msg p).
{ unfold words_kept,kept_words,W;intros i _;reflexivity. }
destruct Cases as[Launch|Launch].
- assert(Seeds2:Yb1 start(1+1))by(intros high H;apply Seeds;lia).
destruct Ret2 as(Systems&Txs&Rest&_).
destruct(YjOI input ctxt s0 k 1 x p msg D U2 P2 Systems Txs Rest ltac:(lia)Launch)
as(sc0&c0&f&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base0&wide&_&_&_&Entry0&Inc0&OpenS&_).
pose proof(YjON start(1+1)sc0 c0 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base0 wide Entry0 Inc0)as Orders.
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same0&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
split.
{ pose proof OpenS as(_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Max;lia. }
intros site v args At Here.
destruct(@Qdyi.YlxN W input ctxt s0 k(1+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x f
D U2 P2 Seeds2 Rp Orders OpenS K Prep PX Store Same0 Snap Txs0 u z0 r Pro Same Run NoErr ltac:(lia)
(fun Ac=>fun m Hm=>Above f m Ac Hm)site v args At Here)as(_& (_&_&Words) &A&C112).
exists f;split;[exact A|split;[exact C112|]].
unfold words_kept,kept_words,W in Words;exact(Words 96 ltac:(unfold message_offsets;cbn;auto)).
- destruct Launch as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Txs0&Store&Same0&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc&Mc&Enter&Route).
pose proof(YaE _ _ _ _ PX)as Tpx.
destruct(Yjx1 input ctxt s0 k 1 p msg child D U2 P2 Ret2 ltac:(lia))
as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS).
{ exists o,ls,rt,t,w,lw,sc,els.
exact(conj Ro(conj Ent(conj Open(conj Ep(conj Mo(conj Mw(conj Men(conj Gen(conj WP(conj EP(conj Rc(conj Enter Route)))))))))))). }
split.
{ pose proof OpenS as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Max;lia. }
intros site v args At Here.
destruct(@Qdyh.YlxM W input ctxt s0 k 1 bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x child
D U P Seeds Rp OpenS K Prep PX Store Same0 Snap Txs0 u z0 r Pro Same Run NoErr ltac:(lia)
(fun Ac=>fun m Hm=>Above child m Ac Hm)site v args At Here)as(_& (_&_&Words) &A&C112).
exists child;split;[exact A|split;[exact C112|]].
unfold words_kept,kept_words,W in Words;exact(Words 96 ltac:(unfold message_offsets;cbn;auto)).
Qed.
End Qdyj.

Module Qdyk.
 
Import Qd0 Qan QcyE QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt QZh Qbh QzG QK0 QR9 QEp QDn QS9 Qgj QdA Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcyG QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUd QVO QaU QdG QUa Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation initial_dispatch_sites:=(QcyG.initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Theorem YlxQ input ctxt s0 k(after last:S)rv frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after frame ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns(YE bs)(Yc6(YE bs)arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->YH frame ->Yj after frame 112=Word msg ->
Ydc after frame msg ->YrF after msg bs ->
YM8 after msg stop ->w2n stop<=scratchStart ->
evaluate(Yax,after)=(rv,last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
initial_dispatch_sites after frame ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w&Ev&Slot&Handle)Recipient(w' &Target&Floor&Msg&Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as<-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YF depth frame)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:YdS frame)by(apply YkJ;rewrite<-(proj2 Md);
apply(Ycf depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yj depth frame 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Facts:YrF en msg bs/\Yj en frame 168=Word w/\Yyn en msg w).
{ refine(Yfpz depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold Yj;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr&Low&High&Src&Dest);exists ptr;unfold Yj in*;rewrite Mem;auto.
- unfold Yyn,Yj in*;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(Yfpi depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(YbK YaY depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaO _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yj depth msg 8=Word te/\Yj depth te 152=Word(n2w 0)).
{ intros(te&Env&Zero).
pose proof(Yd3c depth x frame msg te q(proj1 Md)Cur
(Ycf depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in*.
assert(Ac:YF c frame)by(unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M(f_equal snd Copy) (YbD _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0&Slot0&Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables&Cat) &Sep).
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&_).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite<-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.
End Qdyk.

Module Qdyl.
 
Import Qcjc Qcje QNU QOj QF1 Q6c QUE Qtm QbQ Qjd Qbq Qc0 Qac Qd0 Qan Qcjd QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qci8 Qbh QzG QK0 QR9 QEp QDn QS9 Qgj QdA Qci4 QxU Qci5 QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUd QVO QaU QdG QUa Qaq Qap Qd0 Qan QcyE QgE QaR QaM Qai Qh4 QQE QuR QXC Qks QbJt QZh Qbh Q1t QxU QYY QaA Qar Qaz QM4 QdC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap QcyH QcyG QZh QuR QPS QckU Qdk QWz Qcm4 QczI.
Open Scope N_scope.
Import QPS Q9M QcyL QcyH Qcjf QcjQ Qcjg QZh QcyG QaE Qat QMP Q1h QHL QWz Qcm4 Qcyw Qcz3 QczI QczL QczM QczN.
 

Section Reads.
Context {reads:ReadPieces}.
 
Theorem YlxR input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p depth finish last:S)rv child raised v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
reached QG.entry_call start Yax p ->
ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->
reads_kept log(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)tx p ->
evaluate(Yax,p)=(rv,last) ->cut<=clock last ->
reached preparation p YaY depth ->Yy depth=Yy p ->
evaluate(YaY,depth)=(Ydt raised v,finish) ->cut<=clock finish ->
depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop
(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)child
(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)finish.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time To Entry Body T.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)
by(intros b len[I|I];[left;left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yc6(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Yka _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child
D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack
PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(Qdyk.YlxQ start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p last rv child
D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target
Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as(Sa&Sb).
assert(Sites:YjKR start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child).
{ split.
- intros d Hit;exact(Sa d(Yn _ _ _ _ _ _(YrH p)Hit)).
- intros d en Hit;exact(Sb d en(Yn _ _ _ _ _ _(YrH p)Hit)). }
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
pose proof(Yn _ _ _ _ _ _(YrH p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbh.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Order:forall en,reached YaY depth YaI en ->Ygb en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycu _ _ _ U P)as(Up&Pp).
refine(Yt4 start p depth en cut child _ M(Qau.Yae _ _ _ D)Up Pp
(Yn _ _ _ _ _ _ Root(YrH p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Body);pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _(YrH p)To));lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth
(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)
by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby depth msg)
by exact(Yx6 p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 Md);
apply(Ycf depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)
depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body ltac:(destruct raised;simpl;auto)ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child
D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
exact End.
Qed.
End Reads.
End Qdyl.

Module Qdym.
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA QuR Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.
Import QgH QPS Q9M QTN QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyI QcyM QclS Qclm QWz QczO Qcm5 Qaf QkT QgI QRx QdW QczN QcG Qdx Qcs Ql3 Qcq QcyN QczP QczQ QczM Qcm4 QczR Qoi QnJ QlG QmL QfT QwD Qj5 QdV QcM QhF Ql7 Qb9 Qn7 QcL QaH Qas Qa5 Qio Qcj Qbb QaA QaW Qbd QaR QZ QbN Qax QfO Qft QaS QcY QaI Qcyv Qcyt Qcyr QczS Qczg Qczh Qcyu Qckx Qclg Qckg QuL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK Qer.

Import Qew QeC Qt5 QmF Qb8 Qan Qcm Qba Qb5q Qb5u Qckw Qczj Qczl QciE Qcho QAF Qcyw Qdk Qjs QMV QaF Qczi Qfn QcSJ Qxs.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdCe.

Theorem YlxS input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p depth finish h last:S)rv child raised v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
reached QG.entry_call start Yax p ->
QPS.ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->
evaluate(Yax,p)=(rv,last) ->cut<=clock last ->
reached preparation p YaY depth ->Yy depth=Yy p ->
evaluate(YaY,depth)=(Ydt raised v,finish) ->cut<=clock finish ->
reached Yax p Yj0 h ->Yl h=Yl finish ->
YjlS finish.
Proof.
intros D start U P Rp Open Run Cl To Entry Body Cut Hh Hf.
pose proof Open as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp&_&_&_&Php&_&HpHi&BsTx&_&_&_&_&BsN&_).
assert(WsN:exists w,FLOOKUP(globals p)(strlit "ws")=Some(ValWord w)).
{ destruct Open as(_&_&_&_& (_& (w&item&_&_& (? &_&_&_&_&Wn&_) &_) &_) &_);exists w;exact Wn. }
destruct WsN as(w&Wn).
set(W:=Build_ReadPieces(fun _ _=>False)(fun a v=>v=memory p a)w bs).
assert(ClearW:@reads_clear W bs tx msg p).
{ intros h0 os fs wrs Ptr Os Fs Wrs r In R b len c0 k0 Pc;destruct Pc. }
assert(BoundsW:forall b len,@read_piece W b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx)
by(intros b len Pc;destruct Pc).
pose proof(@ordinary_open_reads W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p child Open ClearW BoundsW)as OpenW.
assert(Kept:@reads_kept W log(@QczM.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)tx p).
{ split;[intros b len Pc;destruct Pc|split;[intros b len a _ _;reflexivity|split;[exact Wn|exact BsN]]]. }
destruct(@Qdyl.YlxR W input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p depth finish last rv child raised v
D U P Rp OpenW Kept Run Cl To Entry Body Cut)as(L0& (Links&Journal) &St&_).
destruct OpenW as(Orders&Origin&Names& (Layout&_) &_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
set(owns:=@QczM.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)
by(intros b len[I|I];[exact(Sub _ _ I)|right;exact I]).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish L0)as(Live&_).
assert(NamesH:Ybt h log)by exact(Names _ _ Hh).
assert(NamesF:Ybt finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(Active:Yam finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by exact(Yej finish bs tx msg fence first _ owns(proj1(proj1 Live))Sub).
destruct(Yisr finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Src ltac:(lia)NamesF St Journal)
as(address&prior&Rows&Below).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj Links(conj Geo(YTF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows))).
Qed.
End Qdym.

Module Qdyn.
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA QuR Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.
Import QgH QPS Q9M QTN QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyI QcyM QclS Qclm QWz QczO Qcm5 Qaf QkT QgI QRx QdW QczN QcG Qdx Qcs Ql3 Qcq QcyN QczP QczQ QczM Qcm4 QczR Qoi QnJ QlG QmL QfT QwD Qj5 QdV QcM QhF Ql7 Qb9 Qn7 QcL QaH Qas Qa5 Qio Qcj Qbb QaA QaW Qbd QaR QZ QbN Qax QfO Qft QaS QcY QaI Qcyv Qcyt Qcyr QczS Qczg Qczh Qcyu Qckx Qclg Qckg QuL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK Qer.

Import Qew QeC Qt5 QmF Qb8 Qan Qcm Qba Qb5q Qb5u Qckw.


Import Qczj Qczl QciE Qcho QAF Qcyw Qdk Qjs QMV QaF Qczi Qfn QcSJ Qxs.
 
Import QaF3 QQg Qcyt Qd2V Qd2E Qd2Z Qd2a Qd2f Qd2B QdBz Qczm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example depth_floor_checks:YjS[]YaY=true/\YhI YaY=true/\excludes_site YlQ Yl2 YaY=true.
Proof. vm_compute;auto. Qed.
 
Import Qxs QdCe.
Theorem YlxT input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p depth finish h:S)child v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
reached QG.entry_call start Yax p ->
YCr start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->
YBy start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->
reached preparation p YaY depth ->Yy depth=Yy p ->
evaluate(YaY,depth)=(Ydt true v,finish) ->cut<=clock finish ->
reached Yax p Yj0 h ->Yl h=Yl finish ->
YjlS finish.
Proof.
intros D start U P Rp Orders Open To Entry Body Cut Hh Hf.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(path_mapped _ _ _ _ Mp Hh)as Mh.
destruct Open as(Origin&Names& (Layout&Link&Handles&Linked&Msg&_) &Live&Fields& (Env&Empty&Zero&Place) &Fee&Bag).
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(LogTx:w2n log+YJ<=w2n tx)by lia.
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I;apply Protect;left;exact I).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(StateP:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p)
by exact(conj Live(conj Fields(conj Fee(conj Bag Active)))).
pose proof(Yn _ _ _ _ _ _(YrH p)To)as Depth.
pose proof(Yn _ _ _ _ _ _ Rp Depth)as Rd.
pose proof(path_mapped _ _ _ _ Mp Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbh.reached_byte_order _ _ _ _ Depth)as Byte.
destruct(created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p depth Pack Region Room BsLog LogTx Mp Entry Dom Byte StateP)
as(LiveD&FieldsD&FeeD&BagD&ActiveD).
pose proof(f_equal fst Entry:memory depth=memory p)as MemD.
pose proof(f_equal snd Entry:globals depth=globals p)as GlD.
destruct(YES start depth(proj1 M)Rd)as(_&rec&Cur&Order).
pose proof Layout as(_&_&rec1&Cur1&Gap).
assert(rec1=rec)by(rewrite GlD,Cur1 in Cur;now injection Cur).
subst rec1.
assert(Cap:w2n rec<=w2n(child+n2w 112)%w).
{ destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SrcD:QuR.wrapper_packet_origin start cut YaY depth msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Depth))))))). }
destruct(Qd2B.creation_depth_live input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth finish true v child(w2n rec)
D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)BsLog LogTx ltac:(lia)SrcD Rd Order Cap Rec Body Cut Room Span Protect ActiveD
ltac:(unfold Yj;rewrite MemD;exact Env)ltac:(unfold Yj;rewrite MemD;exact Empty)ltac:(unfold Yj;rewrite MemD;exact Zero)
(YIn p depth msg ltac:(unfold Yj;now rewrite MemD)Place)
BsKey KeyLog FeeD(proj1(proj1 FeeD))BagD LiveD FieldsD)as(_& (LiveF&_) & ((Links&Journal) &St) &_&_&_&Band).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish h Hf LiveF)as LiveH.
assert(LinksH:Yaw h)by exact(Yce finish h Hf Links).
assert(NamesH:Ybt h log)by exact(Names _ _ Hh).
assert(NamesF:Ybt finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(ActiveT:Yam finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by exact(Yej finish bs tx msg fence first _ owns(proj1(proj1 LiveF))Sub).
destruct(Yisr finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ActiveT Src LogTx NamesF St Journal)
as(address&prior&Rows&Below).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj Links(conj Geo(YTF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows))).
Qed.
End Qdyn.

Module Qdyo.
 
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QjY Qaz.















Import Qc1.











Import QbD QLA QiB QpH QpM QF0 Qxj Qx1 QAI QaV QBs Qu0 Qai QN QT QJ Qah QU QG QQ Qaa Qbx Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 QZT Qb0W QcSi QbR QmL QwD QcT6 QcW QAW QYe Q6H Qayz QxJ QcT7 Qct QcQF QcQD QacS QcT8 Qfk Qdn QaY Qa7.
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
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QaM QBA QaA QaL Qai.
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
Import QG QbE QQ Qag Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmb Qfc Qe3 Qks Qa8 Qg7 Qb7 Qeh.
Import extra.
Import option.
Import QcN QaK QgH QaG.
Import asm.
Import list.
Import alist.
Import Qxk Qly Q5r Q6m Q8E QgN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb7 QaL QG Qag.
Import asm.
Import QgH Qak QU QgN.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qjy Qeh Qxk Qcn QgN Qb0N Qak QaK QaG Qg7 Q8E QaL.

Import Qc5 QbE.

Import QaT Qao QbD.


Import Qb7 Qck Qfk.

Import QdQ.


Import Qks QgH.


Import QCW Qbz Q6k.

Import QlR Q8P Q5r QZ Qbp QaA Qaz QaV QN QT QJ Qaf Qah Qbv QU QG Qag QQ Qaa QbC QaY Qa7 Qad Qae Qab Qaj Qbd QaQ QdS Qau QY Qan Qc8 QaM Qav Qb5 Qdw Qdq Qac Qbb Qas Qca QaW Qcl Qbs Qb1 QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj QgK Qx1 QKQ QOf QPd QAI Qdn Qmb QJ7 Q7P Qpx Q6U Qfc Qe3 Qa3 Qar Qi1 QCb Qfa QmI QuJ QrA Qb8 QaNZ Qb0O QrW QZn Qb0T.
Import ffi.


Import QBs.







Import QaV Qbv.

Import Qaa QbC QaY Qad Qae Qaj Qbd QaQ QdS Qau QY.

Import Qav Qb5 Qac Qaz Qbb Qas Qca QaW Qcl QjY QFL.


Import Qc1 QIk Qic Qbs Qb1 QKd QNF.

Import Qah Qa9 QQ Qab Qan Qc8 Qdw Qdq Qev QiB Qcc Qar Qb0V Qb0U.


Import Qax Qao Qck Qb7 QaL QdO Qam QcP QgH Qak QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QN QT QJ Qaf QU Qvg QaP Qdy QbN Qla QG Qlm Qcv Qbu Qb0Y Qb0Z QcC2 QwM QaM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaL QG Qag.
Import asm.
Import QU Qfa Qc5 QbE Qaf.
Import Parameters.
Import QaT QaY Qa7 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD Qdn Qfc Qb7.
Import extra.
Import option.
Import list.
Import Qck Qfk.

Import QdQ Qai QY Qmb Qe3 Qks QgH.


Import QCW Qbz Q6k.

Import QlR Qdn Qb0O Q8P Q5r Qaa.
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
Import QaA QcW Qtc QrN Qbv QeJ Qdu Qi1 Qgx QbV Qrr QnS QaT Qbk QG QQ Qau Qaj Qai QU Qav Qae Qac QY QiK Qlz Qf3 Qar Qa8 QaC Qa7 Qaz QeG QN QT Qcc QgE Qic Qad Qb0Y Qdn QaY QQs Qh4 QJ Qaf QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QI2 QaCt Qw0 Qdi Qdn Qdk QbE QcUZ QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF QJt QxV Qd4n Ql9 QcUY Qco4 QaY QYW QcT8 Qb0Y QYA QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QdYU QdZ8 QdZC QeO Qfm QiJ QeM Qcn Qde Qcf QaV QH0.

Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP QaU Qbq QwJ Qa9f Q8L QgI QbX Qbu Qaa QI2 QaCt Qw0 QBG QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qai QcUb Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QdYU QdZ8 QdZC QeO Qfm QiJ QeM Qcn Qde QaV QH0 Qdy5 Qdy6 Q9A Qb1J Qb1I Qdi QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh Qae QaK Qiy Qak QaG QbI QaC QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr Qczd Qd2X Qd2E Qd2V Qd2Z Qd2a Qd2h Qd2g QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh Qae QaK Qiy Qak QaG QbI QaC QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qdi QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr Qa7 Qfa Qdn Qfk QCW Qdk Qe3 QdQ QaL Qag QaY QdCl QdE8 Qd5m QvD Qcf.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import QT QU Qax Qdv QdG Qaf Qao QJ QN Qam QHM Qa6i Qa6r Qa2j QaAK Qgw Qbl Qdan QkT Qj4 QaU QacM Qbw Qbg Qag QdZw QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QcUg QdD Qyv QGG Qd5m Q2z Qmb QAg QdZw Qdao Qdy7 Qdva QdyB QdyD Qdyj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QdEA QdCe QdC2 Qdvb.

Local Abbreviation undo:=(Yh guestFn_state_restore).

 
Theorem YlxU:covered_starts(fun _ _ s0 k=>YjG 3 s0 k ->let start:=set_clock k s0 in
forall sys p,reached QG.entry_call start Yal sys ->reached Yal sys preparation p ->
Yb2 preparation p undo QWu.YLU).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YfK))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_))E start sys p Top At x r t w Path Mx.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qau.Yae _ _ _ D)as Base.
destruct(YgW(set_clock k s0)M Base(YgY _(proj1 M)Sites))as(U0&P0).
destruct(Ycu QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycu QG.entry_call _(0+1)U1 P1)as(U&P).
change(0+1+1)with(1+1)in U,P.
destruct(Meter 0 U1 P1)as((_&Cuts) &_).
destruct(Cuts(N.le_0_l _))as((_&Ret2&_) &_).
change(0+1+1)with(1+1)in Ret2.
destruct(Yltx start sys p(proj1 M)Top At)as(Rp&PP&msg&Cases).
assert(Rq:reached QG.entry_call start preparation p)by exact(Yn _ _ _ _ _ _ Top At).
pose proof(path_mapped _ _ _ _ M Rq)as Mp.
destruct(Yltu p x(proj1 Mp)Path)as(depth&finish&h&exn&Ad&Mem&Raised&Ah&Hf&Xf).
assert(Lf:3<=clock finish)by exact(YkhS 3 s0 k YaY depth _ finish E(Yn _ _ _ _ _ _ Rq Ad)Raised).
assert(Lp:3<=clock p).
{ pose proof(evaluate_clock _ _ _ _ Raised);pose proof(YaE _ _ _ _ Ad);lia. }
pose proof(Yn _ _ _ _ _ _ PP Ah)as Hh.
assert(Live:YjlS finish).
{ destruct Cases as[Made|(child&Route)].
- destruct Made as(o&ls&rt&child&t0&w0&lw&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&Rw).
pose proof Ret2 as(Systems&Txs&Rest&_).
destruct(created_message_opened input ctxt s0 k 1 w0 o t0 p lw ls rt child msg D U P Systems Txs Rest ltac:(lia)Ro Ent Open Ep Mo Mw Men Gen WP EP Rw)
as(sc&c&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&
_&_&_&_&_&Entry&Inc&OpenS&_).
pose proof(YjON _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
exact(Qdyn.YlxT input ctxt s0 k(1+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p depth finish h child exn
D U P Rp Orders OpenS Ad Mem Raised ltac:(lia)Hh Hf).
- destruct(Yjx1 input ctxt s0 k 1 p msg child D U P Ret2 ltac:(lia)Route)
as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS).
destruct(evaluate(Yax,p))as[rv last]eqn:Run.
pose proof(YkhS 3 s0 k Yax p rv last E Rp Run)as Ll.
exact(Qdym.YlxS input ctxt s0 k 1 bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p depth finish h last rv child true exn
D U1 P1 Rp OpenS Run ltac:(lia)Ad Mem Raised ltac:(lia)Hh Hf). }
refine(QdVO.live_entry_credit finish x _ Live(eq_trans Xf Hf)r t w).
change(mapped(Yl finish));rewrite<-Hf,<-Xf;exact Mx.
Qed.

Theorem YlxV:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall sys p,reached QG.entry_call start Yal sys ->reached Yal sys preparation p ->
Yb2 preparation p undo QWu.YLU).
Proof.
refine(YkhQ 3 _ _ YlxU _).
intros input ctxt s0 k C B start sys p Hs Hp x r t w At M Run N W.
pose proof(YkhG _ _ _ _ C(Yn _ _ _ _ _ _ Hs(Yn _ _ _ _ _ _ Hp At)))as Cs.
refine(B(raised 3 sys)(raised 3 p)(YMD 3 _ _ _ _ Hs)(YMD 3 _ _ _ _ Hp)(raised 3 x)r(raised 3 t)w(YMD 3 _ _ _ _ At)M(YXW 3 _ _ _ _ Run N)N _).
rewrite(YkhP _ 3 undo x Cs);exact W.
Qed.
End Qdyo.

Module Qdyp.
 
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QjY Qaz.















Import Qc1.











Import QbD QLA QiB QpH QpM QF0 Qxj Qx1 QAI QaV QBs Qu0 Qai QN QT QJ Qah QU QG QQ Qaa Qbx Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 QZT Qb0W QcSi QbR QmL QwD QcT6 QcW QAW QYe Q6H Qayz QxJ QcT7 Qct QcQF QcQD QacS QcT8 Qfk Qdn QaY Qa7.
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
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QaM QBA QaA QaL Qai.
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
Import QG QbE QQ Qag Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmb Qfc Qe3 Qks Qa8 Qg7 Qb7 Qeh.
Import extra.
Import option.
Import QcN QaK QgH QaG.
Import asm.
Import list.
Import alist.
Import Qxk Qly Q5r Q6m Q8E QgN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb7 QaL QG Qag.
Import asm.
Import QgH Qak QU QgN.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qjy Qeh Qxk Qcn QgN Qb0N Qak QaK QaG Qg7 Q8E QaL.

Import Qc5 QbE.

Import QaT Qao QbD.


Import Qb7 Qck Qfk.

Import QdQ.


Import Qks QgH.


Import QCW Qbz Q6k.

Import QlR Q8P Q5r QZ Qbp QaA Qaz QaV QN QT QJ Qaf Qah Qbv QU QG Qag QQ Qaa QbC QaY Qa7 Qad Qae Qab Qaj Qbd QaQ QdS Qau QY Qan Qc8 QaM Qav Qb5 Qdw Qdq Qac Qbb Qas Qca QaW Qcl Qbs Qb1 QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj QgK Qx1 QKQ QOf QPd QAI Qdn Qmb QJ7 Q7P Qpx Q6U Qfc Qe3 Qa3 Qar Qi1 QCb Qfa QmI QuJ QrA Qb8 QaNZ Qb0O QrW QZn Qb0T.
Import ffi.


Import QBs.







Import QaV Qbv.

Import Qaa QbC QaY Qad Qae Qaj Qbd QaQ QdS Qau QY.

Import Qav Qb5 Qac Qaz Qbb Qas Qca QaW Qcl QjY QFL.


Import Qc1 QIk Qic Qbs Qb1 QKd QNF.

Import Qah Qa9 QQ Qab Qan Qc8 Qdw Qdq Qev QiB Qcc Qar Qb0V Qb0U.


Import Qax Qao Qck Qb7 QaL QdO Qam QcP QgH Qak QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QN QT QJ Qaf QU Qvg QaP Qdy QbN Qla QG Qlm Qcv Qbu Qb0Y Qb0Z QcC2 QwM QaM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaL QG Qag.
Import asm.
Import QU Qfa Qc5 QbE Qaf.
Import Parameters.
Import QaT QaY Qa7 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD Qdn Qfc Qb7.
Import extra.
Import option.
Import list.
Import Qck Qfk.

Import QdQ Qai QY Qmb Qe3 Qks QgH.


Import QCW Qbz Q6k.

Import QlR Qdn Qb0O Q8P Q5r Qaa.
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
Import QaA QcW Qtc QrN Qbv QeJ Qdu Qi1 Qgx QbV Qrr QnS QaT Qbk QG QQ Qau Qaj Qai QU Qav Qae Qac QY QiK Qlz Qf3 Qar Qa8 QaC Qa7 Qaz QeG QN QT Qcc QgE Qic Qad Qb0Y Qdn QaY QQs Qh4 QJ Qaf QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QI2 QaCt Qw0 Qdi Qdn Qdk QbE QcUZ QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF QJt QxV Qd4n Ql9 QcUY Qco4 QaY QYW QcT8 Qb0Y QYA QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QdYU QdZ8 QdZC QeO Qfm QiJ QeM Qcn Qde Qcf QaV QH0.

Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP QaU Qbq QwJ Qa9f Q8L QgI QbX Qbu Qaa QI2 QaCt Qw0 QBG QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qai QcUb Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QdYU QdZ8 QdZC QeO Qfm QiJ QeM Qcn Qde QaV QH0 Qdy5 Qdy6 Q9A Qb1J Qb1I Qdi QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh Qae QaK Qiy Qak QaG QbI QaC QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr Qczd Qd2X Qd2E Qd2V Qd2Z Qd2a Qd2h Qd2g QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh Qae QaK Qiy Qak QaG QbI QaC QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qdi QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr Qa7 Qfa Qdn Qfk QCW Qdk Qe3 QdQ QaL Qag QaY QdCl QdE8 Qd5m QvD Qcf.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import QT QU Qax Qdv QdG Qaf Qao QJ QN Qam QHM Qa6i Qa6r Qa2j QaAK Qgw Qbl Qdan QkT Qj4 QaU QacM Qbw Qbg Qag QdZw QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QcUg QdD Qyv QGG Qd5m Q2z Qmb QAg QdZw Qdao Qdy7 Qdva QdyB QdyD Qdyj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).

 
Theorem YlxW:covered_starts(fun _ _ s0 k=>fst(evaluate(QG.entry_call,set_clock k s0))<>Some panSem.Error).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
rewrite Run;cbn[fst];intros ->;exact Good.
Qed.

Theorem YlxX:covered_starts(fun _ _ s0 k=>YjG 3 s0 k ->let start:=set_clock k s0 in
forall sys x entry,reached QG.entry_call start Yal sys ->reached Yal sys Ycg x ->
reached Ycg x YjW entry ->Yl entry=Yl x ->pairs_ok YjW entry).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ YfK
(YaA _ _ YlxL YlxW))))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_) &Lengths&Sound)E start sys x entry Top At0 Ren Eqn.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qau.Yae _ _ _ D)as Base.
destruct(YgW(set_clock k s0)M Base(YgY _(proj1 M)Sites))as(U0&P0).
destruct(Ycu QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycu QG.entry_call _(0+1)U1 P1)as(U&P).
pose proof(Yn _ _ _ _ _ _ Top At0)as At.
pose proof(YaE _ _ _ _ At)as Tk;change(clock x<=k)in Tk.
refine(start_pairs entry(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Ren))_).
intros u Pro0 Eq1.
pose proof(Yn _ _ _ _ _ _ Ren Pro0)as Pro.
pose proof(eq_trans Eq1 Eqn)as Same.
pose proof(Yn _ _ _ _ _ _ At Pro)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
destruct(evaluate(prologue,u))as[r z0]eqn:Run.
pose proof(YkhS 3 s0 k prologue u r z0 E Ru Run)as Late.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
pose proof(YaE _ _ _ _ Pro)as Tu.
assert(NoErr:r<>Some panSem.Error).
{ intros ->;apply Sound;exact(YdNx panSem.Error _ _ _ _(or_intror eq_refl)Ru(f_equal fst Run)). }
destruct(Meter 0 U1 P1)as(((Res&_) &Cuts) &_).
destruct(Cuts(N.le_0_l _))as((Seeds&Ret2&_) &_).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
destruct(Seeds(0+1) (N.le_refl _))as(Set1&Au1&_).
pose proof(YiT _ _ Set1)as Set2.
destruct(launch_credit input ctxt s0 k sys x(0+1)D U1 P1 Pack Set2(proj1 Au1)Top At0 ltac:(lia))as(ev&rec&gas&Cap&Credit).
destruct(YiSg input ctxt s0 k x(0+1)D U1 P1 Set2(proj1 Au1)ltac:(lia)At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(Ev&Cur&_).
pose proof Credit as((Ev0&_) &Amount).
rewrite Ev in Ev0;injection Ev0 as<-.
assert(Above:forall child m,YF x child ->Yj u child 112=panSem.Word m ->~Yiw u m ->Yfvq u).
{ intros child m Ac Hm Busy;unfold YF in Ac;rewrite Ev in Ac;injection Ac as<-.
refine(YlxG input ctxt s0 k(0+1)x u z0 r ev' rec' m D U1 P1(setter_tables_up _ _ _ _ Set1)ltac:(lia)ltac:(lia)_ At Ru Same Root Fr Lo Gap Run ltac:(lia)Hm Busy).
- lia.
- exact(YjXg _ 1(clock x-1)ltac:(lia)Ret2). }
destruct(Yltj start sys x(proj1 M)Top At0)as(p&msg&o&ls&rt&child&t&en&Cases&Ro&Ent&Open&Ep&Mo&Rp&Men&Gen&T1&T2).
destruct(YlxP input ctxt s0 k x u z0 p r msg D U1 P1 Seeds Ret2 ltac:(lia)Cases Pro Same Run NoErr Above)as(Low&Values).
destruct(Lengths sys en msg Top Rp Men ltac:(lia))as(n&Cn&Short).
destruct(YXI input ctxt s0 k o ls rt t child 0 D U1 P1 Ro Ent Open(N.le_0_l _)msg Mo Low)as(_&Older).
assert(Cp:Yj p msg 96=panSem.Word n).
{ rewrite<-Cn;unfold Yj;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by(change scratchStart with 2952790016 in*;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(f_equal(fun d=>fst d(msg+n2w 96)%w)Gen). }
refine(YlxO u(proj1 Mu)_).
intros c v args Av Hv.
destruct(Values c v args Av Hv)as(child0&Ac&C112&C96).
unfold YF in Ac;rewrite Ev in Ac;injection Ac as<-.
assert(Xu:forall q i,Yj u q i=Yj x q i)by(intros;unfold Yj;now rewrite(f_equal memory Same:memory u=memory x)).
assert(Gu:globals u=globals x)by exact(f_equal globals Same).
pose proof(YlxI input ctxt s0 k(0+1)x u r z0 ev' rec' msg D U1 P1 Set2 Au1 ltac:(lia)At Ev Cur Ru Same Run NoErr ltac:(lia)
(eq_trans(Xu _ _)C112) (Above ev' msg Ev(eq_trans(Xu _ _)C112)))as Keep.
pose proof(prologue_cells u v c args(fun a=>w2n ev'<=w2n a)(proj1 Mu)Keep Av Hv)as Kept.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof.
assert(Vu:forall i,i<=200 ->Yj v ev' i=Yj x ev' i).
{ intros i Hi;rewrite<-Xu;unfold Yj;apply Kept;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yj x ev' 64)as[g]eqn:Cg.
exists ev',msg,n,g.
split;[rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mu)(proj1 prologue_keeps_active)Av)),Gu;exact Ev|].
split;[rewrite Vu by lia;exact C112|].
split;[rewrite C96;exact Cp|].
split;[rewrite Vu by lia;exact Cg|].
split;[lia|].
unfold spendable,Ybi in Amount;rewrite Cg in Amount;cbn[theWord]in Amount;lia.
Qed.
End Qdyp.

Module Qdyq.
 
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QjY Qaz.















Import Qc1.











Import QbD QLA QiB QpH QpM QF0 Qxj Qx1 QAI QaV QBs Qu0 Qai QN QT QJ Qah QU QG QQ Qaa Qbx Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 QZT Qb0W QcSi QbR QmL QwD QcT6 QcW QAW QYe Q6H Qayz QxJ QcT7 Qct QcQF QcQD QacS QcT8 Qfk Qdn QaY Qa7.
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
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QaM QBA QaA QaL Qai.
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
Import QG QbE QQ Qag Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmb Qfc Qe3 Qks Qa8 Qg7 Qb7 Qeh.
Import extra.
Import option.
Import QcN QaK QgH QaG.
Import asm.
Import list.
Import alist.
Import Qxk Qly Q5r Q6m Q8E QgN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb7 QaL QG Qag.
Import asm.
Import QgH Qak QU QgN.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qjy Qeh Qxk Qcn QgN Qb0N Qak QaK QaG Qg7 Q8E QaL.

Import Qc5 QbE.

Import QaT Qao QbD.


Import Qb7 Qck Qfk.

Import QdQ.


Import Qks QgH.


Import QCW Qbz Q6k.

Import QlR Q8P Q5r QZ Qbp QaA Qaz QaV QN QT QJ Qaf Qah Qbv QU QG Qag QQ Qaa QbC QaY Qa7 Qad Qae Qab Qaj Qbd QaQ QdS Qau QY Qan Qc8 QaM Qav Qb5 Qdw Qdq Qac Qbb Qas Qca QaW Qcl Qbs Qb1 QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj QgK Qx1 QKQ QOf QPd QAI Qdn Qmb QJ7 Q7P Qpx Q6U Qfc Qe3 Qa3 Qar Qi1 QCb Qfa QmI QuJ QrA Qb8 QaNZ Qb0O QrW QZn Qb0T.
Import ffi.


Import QBs.







Import QaV Qbv.

Import Qaa QbC QaY Qad Qae Qaj Qbd QaQ QdS Qau QY.

Import Qav Qb5 Qac Qaz Qbb Qas Qca QaW Qcl QjY QFL.


Import Qc1 QIk Qic Qbs Qb1 QKd QNF.

Import Qah Qa9 QQ Qab Qan Qc8 Qdw Qdq Qev QiB Qcc Qar Qb0V Qb0U.


Import Qax Qao Qck Qb7 QaL QdO Qam QcP QgH Qak QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QN QT QJ Qaf QU Qvg QaP Qdy QbN Qla QG Qlm Qcv Qbu Qb0Y Qb0Z QcC2 QwM QaM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaL QG Qag.
Import asm.
Import QU Qfa Qc5 QbE Qaf.
Import Parameters.
Import QaT QaY Qa7 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD Qdn Qfc Qb7.
Import extra.
Import option.
Import list.
Import Qck Qfk.

Import QdQ Qai QY Qmb Qe3 Qks QgH.


Import QCW Qbz Q6k.

Import QlR Qdn Qb0O Q8P Q5r Qaa.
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
Import QaA QcW Qtc QrN Qbv QeJ Qdu Qi1 Qgx QbV Qrr QnS QaT Qbk QG QQ Qau Qaj Qai QU Qav Qae Qac QY QiK Qlz Qf3 Qar Qa8 QaC Qa7 Qaz QeG QN QT Qcc QgE Qic Qad Qb0Y Qdn QaY QQs Qh4 QJ Qaf QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QI2 QaCt Qw0 Qdi Qdn Qdk QbE QcUZ QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF QJt QxV Qd4n Ql9 QcUY Qco4 QaY QYW QcT8 Qb0Y QYA QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QdYU QdZ8 QdZC QeO Qfm QiJ QeM Qcn Qde Qcf QaV QH0.

Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP QaU Qbq QwJ Qa9f Q8L QgI QbX Qbu Qaa QI2 QaCt Qw0 QBG QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qai QcUb Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QdYU QdZ8 QdZC QeO Qfm QiJ QeM Qcn Qde QaV QH0 Qdy5 Qdy6 Q9A Qb1J Qb1I Qdi QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh Qae QaK Qiy Qak QaG QbI QaC QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr Qczd Qd2X Qd2E Qd2V Qd2Z Qd2a Qd2h Qd2g QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh Qae QaK Qiy Qak QaG QbI QaC QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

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
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qdi QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr Qa7 Qfa Qdn Qfk QCW Qdk Qe3 QdQ QaL Qag QaY QdCl QdE8 Qd5m QvD Qcf.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import QT QU Qax Qdv QdG Qaf Qao QJ QN Qam QHM Qa6i Qa6r Qa2j QaAK Qgw Qbl Qdan QkT Qj4 QaU QacM Qbw Qbg Qag QdZw QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QcUg QdD Qyv QGG Qd5m Q2z Qmb QAg QdZw Qdao Qdy7 Qdva QdyB QdyD Qdyj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).

Import Qdyp.
 
Theorem YlxY:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall sys s en,reached QG.entry_call start Yal sys ->reached Yal sys Ycg s ->
reached Ycg s YjW en ->Yl en=Yl s ->pairs_ok YjW en).
Proof.
refine(YkhQ 3 _ _ YlxX _).
intros input ctxt s0 k C B start sys s en H1 H2 H3 Same e Re.
exact(B(raised 3 sys)(raised 3 s)(raised 3 en)(YMD 3 _ _ _ _ H1)(YMD 3 _ _ _ _ H2)(YMD 3 _ _ _ _ H3)Same
(raised 3 e)(YMD 3 _ _ _ _ Re)).
Qed.
End Qdyq.

Module Qdyr.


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
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QduI Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS QUS QdNX Q1N QdRG QdSE QdSF QdWu QdWw QdX1 QdX0 QLC QdX4 QdX5 Qgk QdOR QXQ QsZ QdX6 QdXG QdXH QBx Qdmg QdXK QY4 QdSM Q4f QdXN QdXO QBZ QCP QNI QdmG QduJ Qde7 QduK QduO QdeM QduP QduW Qduq Qdus Qdut Qdmh QdWg Qdmi QdvY Qduy Qdv1 Qdv3 Qdv4 Qdv6 Qdv8 Qdv9 Qdvn QdXP Qdvw Qdvs Qdvz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qde Qcn QdLo QeO.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.


Theorem warm_tx_paid(Scan:Qdn4.Ylgc):YjF YGy YFf ->YL7 ->YFT both_rate Ydv both_iteration_flat.
Proof.
intros G Bl;
assert(D:Ykne)by(refine(YbZ _ _ _(Yknb Yc3 YfK));intros input ctxt s0 k H u R _;exact(H u R)).

refine(YbZ _ _ _(YaA _ _(YaA _ _(YaA _ _(YaA _ _ Yhr Yc3)Ylrp) (Ylro Yc3 YfK))(YaA _ _(YkmE G Bl)(YaA _ _(YaA _ _ covered_row_counts Qduh.YlrI)(YaA _ _(YaA _ _ covered_receipt(YaA _ _ QdYI.state_restore_covered(YaA _ _ QdvZ.Yltc(YaA _ _ Qdyo.YlxV Qdyq.YlxY))))(YaA _ _(transaction_merge_work Yc3 YfK)(YaA _ _(low_heap_at Scan Yc3 YfK Ywm ltac:(vm_compute;discriminate))(YaA _ _(YaA _ _(YlEP Yc3 YfK)D)(YaA _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k((((Setup&Facts) &Destroy) &Log) & (L&_) & (Counts&WarmLoops) & (Receipt&Undo&Quick&Rollback&PairInputs) &Merge&Bld& (Mrg&Dels) & (Frames&Rows) &Sweep).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
unfold start_setup in Setup;pose proof(Yae _ _ _ Setup)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
refine(both_iteration_paid _ L _).
intros x Rx Mx Hx;refine(YlsT credit_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M(YluJ _ M B U P) (fun x R=>YkYz _ x 0 M B U P(N.le_0_l _)R)L Rows Counts(tx_loops_ok _ M WarmLoops Counts Dels L Log)Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx(Destroy x Rx) (fun p R=>Rollback x p Rx R) (fun s en R=>PairInputs x s en Rx R)d(Bld x Rx d _ _)_).
- intros z Rz;exact(Acc(Yhw 1 z)(Yos 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(Yhw 1 z)(Yos 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.


Print warm_tx_bound.
End Qdyr.

Module Qdys.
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
Import Qhu QaN QcG Qdx QcY Ql3 QdMf Qdvp Qiq Qft.
Definition hot(p:prog 64):=match p with
|DecCall k _ f _ _=> (bool_decide(k=strlit "te") &&bool_decide(f=strlit "te_new")) || (bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")) || ((bool_decide(k=strlit "aa") ||bool_decide(k=strlit "ak")) &&bool_decide(f=strlit "htab_new"))
|_=>false end.
Lemma hot_tables:forallb(YaG hot YlV)(functions guestAst)=true/\
forallb(YaG hot Yje)(functions guestAst)=true/\
excludes_site hot Yje YfX=true/\
forallb(YaG hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start 0.
Hypothesis P:YC QG.entry_call start 0.
Lemma next_hot p(s t:state 64 F)h ret q:
YjS[]p=true ->YhI p=true ->excludes_site YlQ Yl2 p=true ->
prefix_target hot[]p=Some q ->hot q=true ->
reached QG.entry_call start p s ->heap_at s h ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached QG.entry_call start q u/\ heap_at u ptr/\ w2n h<=w2n ptr/\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At(H&Al&Low&High)E.
destruct(YluG _ _ _ Cut _ _ _ _ _(reached_root p s)E)as(u&last&Visit&Run&G).
assert(C:code s=Yi)by exact(YP _ _(proj1 M)_ _ At).
set(low:=w2n h).
assert(Init:YaJ low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdM p s low 0).
{ apply(YbdP p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdI p s lower(Yks low)C(YZL p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct hot_tables as(A1&A2&A3&A4).
pose proof(Yn _ _ _ _ _ _ At Visit)as Site.
pose proof(YbdI p s 0(Yks low)C(YZL p s low C NoInit 0 Saved)
hot A4 Init Pure _ _ Visit Target(N.le_0_l _))as Floor.
change(YaJ low(globals u))in Floor.
destruct Floor as(ptr&Ptr&Bound&Top).
assert(Ar:Y8 u).
{ refine(YkR hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp&fp&sp& (Hh&_&_) & (_&_&_&_&_&Ah&_&_)).
change(Yo u ptr)in Ptr.
assert(hp=ptr)by(unfold Yo in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr(conj Ah(conj(N.le_trans _ _ _ Low Bound)Top))).
Qed.
End Rows.

Import Qdt QiS Qah.
Definition YlxZ(_:funname):bool:=false.
Lemma Ylxa:keeps_key(strlit "heap_ptr")YlxZ(Yh guestFn_memzero)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylxb:forallb(Qah.entry_ok(strlit "heap_ptr")YlxZ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma msg_new_heap {F}(s t:state 64 F)ret p:code s=Yi ->heap_at s p ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->heap_at t(Yab p(n2w 176)) /\w2n p+176<=w2n(Yab p(n2w 176)).
Proof.
intros C(Hp&Al&Low&High)E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdT st u(n2w 176)val C eq_refl B)as(m&Hm&Space&Lim& -> &Mem&G)end.
unfold Yo in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Body)as(args&p2&ls2&rt2&val2&z&A2&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as<-.
apply YK1 in End;subst last.
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YWj in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof Ylxa as Sf;pose proof Ylxb as Cl.
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(Yap _ _ Cl(Yh guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
specialize(Space High);change(w2n(n2w 176:word 64))with 176 in Space.
split;[|exact Space]. split;[|split;[apply aligned_align|lia]].
unfold Yo;cbn[YcQ empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab p(n2w 176)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab p(n2w 176))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
Lemma Ylxc {F}(s t:state 64 F)ret p:code s=Yi ->heap_at s p ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->heap_at t(Yab p(n2w 200)) /\w2n p+200<=w2n(Yab p(n2w 200)).
Proof.
intros C(Hp&Al&Low&High)E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdT st u(n2w 200)val C eq_refl B)as(m&Hm&Space&Lim& -> &Mem&G)end.
unfold Yo in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Body)as(args&p2&ls2&rt2&val2&z&A2&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as<-.
apply YK1 in End;subst last.
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YWj in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof Ylxa as Sf;pose proof Ylxb as Cl.
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(Yap _ _ Cl(Yh guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
specialize(Space High);change(w2n(n2w 200:word 64))with 200 in Space.
split;[|exact Space]. split;[|split;[apply aligned_align|lia]].
unfold Yo;cbn[YcQ empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab p(n2w 200)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab p(n2w 200))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
End Qdys.

Module Qdyt.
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
Import Qhu QaN QcG Qdx QcY Ql3 QdMf Qdvp Qiq Qft Qdvr Qdys.
Lemma Ylxd {F} root(start s t:state 64 F)q ret h:
mapped s ->heap_at s h ->
reached root start(DecCall(strlit "te")One(strlit "te_new")[]q)s ->
evaluate(DecCall(strlit "te")One(strlit "te_new")[]q,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+200<=w2n ptr/\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ms H At E.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Ylxc en z val h(proj1 Ms)H New)as(H1&G1).
eexists;exists last,(Yab h(n2w 200));split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.

Lemma Ylxe {F} root(start s t:state 64 F)q ret h:
mapped s ->heap_at s h ->
reached root start(DecCall(strlit "m")One(strlit "msg_new")[]q)s ->
evaluate(DecCall(strlit "m")One(strlit "msg_new")[]q,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+176<=w2n ptr/\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ms H At E.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(msg_new_heap en z val h(proj1 Ms)H New)as(H1&G1).
eexists;exists last,(Yab h(n2w 176));split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.

Definition Ylxf:=Eval vm_compute in match prefix_target hot[] (Yde false)with Some p=>p|_=>panLang.Skip end.
Definition Ylxg:=match Ylxf with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition Ylxh:=Eval vm_compute in match prefix_target hot[]Ylxg with Some p=>p|_=>panLang.Skip end.
Definition Ylxi:=match Ylxh with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition Ylxj:=Eval vm_compute in match prefix_target hot[]Ylxi with Some p=>p|_=>panLang.Skip end.
Definition Ylxk:=match Ylxj with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition key_tail:=Eval vm_compute in match prefix_target hot[]Ylxk with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F)h ret:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start(Yde false)s ->heap_at s h ->
evaluate(Yde false,s)=(Some(panSem.Return ret),t) ->
exists ptr,Yo t ptr/\ w2n h+6344<=w2n ptr<=w2n Yz.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P(Yde false)s t h ret Ylxf
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)eq_refl At H E)as(e0&f0&p0&R0&H0&L0&E0&G0).
destruct(Ylxd _ _ e0 f0 Ylxg ret p0(path_mapped _ _ _ _ M R0)H0 R0 E0)as(e1&f1&p1&R1&H1&L1&E1&G1).
destruct(next_hot start M B U P Ylxg e1 f1 p1 ret Ylxh
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)eq_refl R1 H1 E1)as(e2&f2&p2&R2&H2&L2&E2&G2).
destruct(Ylxe _ _ e2 f2 Ylxi ret p2(path_mapped _ _ _ _ M R2)H2 R2 E2)as(e3&f3&p3&R3&H3&L3&E3&G3).
destruct(next_hot start M B U P Ylxi e3 f3 p3 ret Ylxj
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)eq_refl R3 H3 E3)as(a&ta&ha&Ra&Ha&La&Ea&Ga).
destruct(YluH _ _ a ta(strlit "aa")20 24 32 Ylxk ret ha
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b&tb&hb&Rb&Hb&Lb&Eb&Gb).
destruct(next_hot start M B U P Ylxk b tb hb ret key_tail
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)eq_refl Rb Hb Eb)as(c&tc&hc&Rc&Hc&Lc&Ec&Gc).
destruct(YluH _ _ c tc(strlit "ak")52 56 8 key_rest ret hc
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d&td&hd&Rd&Hd&Ld&Ed&Gd).
destruct(Yho key_rest d td(w2n hd)ret(YP _ _(proj1 M)_ _ Rd)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr&Ptr&Grow).
exists ptr;split;[unfold Yo;rewrite G0,G1,G2,G3,Ga,Gb,Gc,Gd;exact Ptr|].
change(Yau 24 32)with 4248 in Lb;change(Yau 56 8)with 1720 in Ld;lia.
Qed.
End Qdyt.

Module Qdyu.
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
Import QdMf Qdyt QF7.
Definition Ylxl:=28344.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yal s ->mapped s ->YaL s h fp sp ->YbI h fp sp ->
evaluate(Yal,s)=(Some(panSem.Return ret),t) ->
exists h',Yo t h' /\w2n h+Ylxl<=w2n h'<=w2n Yz.
Proof.
intros M0 B U P Site M Ptr O E.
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
destruct(warm_growth start mid t h1 ret M0 B U P
(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ New))Hm Tail)as(h2&H2&G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold Ylxl;lia].
Qed.

Definition row_bytes:=28744.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Ydv st ->evaluate(Ydv,st)=(None,u) ->
sourceBase<=YQr st/\YQr st+row_bytes<=YQr u<=w2n Yz.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ykge start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yo st h)in Ph.
destruct(YaN YI Ydv st)as(k&W).
destruct(Yahe st u k(proj1 Ms)Run W)as
(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yy snd]in G1,G2,G3.
assert(Hd:Yo decode h)by(unfold Yo;rewrite G1;exact Ph).
assert(Pd:YaL decode h fp sp)by(unfold YaL;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Ycrf decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)
as(h1& (H1&_) &_&Grow1&_).
pose proof(Yn _ _ _ _ _ _ At To)as En.
destruct(YkYz start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yo entry h2)in X;unfold Yo in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yo u h3)by(unfold Yo;rewrite G3;exact H3).
rewrite(Ykgh _ _ Ph),(Ykgh _ _ Hu);split;[exact Low|change(w2n h1+28344<=w2n h3<=w2n Yz)in Grow3;unfold row_bytes;lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n Yz-N.max sourceBase(YQr s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YQr s ->YQr s+row_bytes<=YQr u<=w2n Yz ->
heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YQr u)1 28744)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End Qdyu.

Module Qdyv.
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
 
Import Qld Qae.

Import Qb5 QaB Qdw9 QaS QdMf Qdvy Qdyu Qdwp QddA Qdd4.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop,
(forall s,YlR4 start s ->I s 400000000) /\
(forall s t fuel,YlR4 start s ->I s fuel ->
reached QG.entry_call start Ydv(dec_clock s) ->
evaluate(Ydv,dec_clock s)=(None,t) ->
2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*8171+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
Yb7 C QG.entry_call start Ydv flat ->
(forall s u,reached QG.entry_call start Ydv s ->mapped s ->has_heap s ->
u<=16777216 ->debit s u ->Yfx C s Ydv(fixed+rate*u)) ->
live_debits start debit ->Yb7 C QG.entry_call start Yek(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(YlvT C QG.entry_call start tx_guard Ydv
(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))
with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap);
[|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Ydv(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YEd Ydv eq_refl _ _ Step).
- pose proof(YlRD _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YI(While tx_guard Ydv))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YI(While tx_guard Ydv))with 4 in X.
destruct(YluU input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8171).
{ unfold heap_rank,row_bytes;rewrite(Ykgh s hp Ph);change(w2n Yz)with 2952790016.
transitivity((2952790016-2717909712)/28744);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End Qdyv.

Module Qdyw.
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
 
Import Qld Qae.

Import Qb5 QaB Qdw9 QaS QdMf Qdvy Qdwp QddA Qdd4 Qdyv QeM QeO Qfm Qau Qde Qcn.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>
forall s t,reached QG.entry_call(set_clock k s0)Ydv s ->
evaluate(Ydv,s)=(None,t) ->mapped s ->has_heap s ->Yfx C s Ydv b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:
covered_starts(fun _ _ s0 k=>Yb7 C QG.entry_call(set_clock k s0)Ydv flat) ->
normal_rows C fixed ->
covered_starts(fun _ _ s0 k=>Yb7 C QG.entry_call(set_clock k s0)Yek(4+calm_price flat fixed)).
Proof.
intros A B;refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qau.Yae _ _ _ D)as Base.
destruct(YgW(set_clock k s0)M Base(YgY _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(Ydv,s)=(None,t))
D M Base U P Flat _ _).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End Qdyw.

Module Qdyx.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdTx.
Definition cap_key:=strlit "dep_cap".
Definition potential(v:panSem.v 64):N:=match v with Val(Word c)=>Yl5r c|_=>0 end.
Definition log_base:N:=Y0N+3700.
Definition log_next(c:panSem.v 64)(l:env)(_:world)(j:N):Prop:=
exists d,assoc cap_key l=Some d/\ j+YSL*potential d<=log_base+YSL*potential c.
Local Opaque YSL Y0N.
Lemma log_go(c len:panSem.v 64)w:
goes log_specs 60 log_row[(cap_key,c);(strlit "dep_n",len)]w 0(fun _=>True) (fun _ _ _=>True) (log_next c) (fun _ _ _=>True).
Proof.
unfold log_row,log_loop,YUY,YQW,YkoC,guestFn_process_general_purpose_requests,log_specs,cap_key;cbn[Yh body].
mwalk;rewrite ?same_known,?YkoG in*;try exact I.
all:try(unfold log_next,cap_key;eexists;split;[reflexivity|]).
all:try(unfold after,log_base in*;lia).
all:lazymatch goal with H:Yl5t[_;_;Val(Word ?n)]_,G:(if word_cmp Lower ?c _ then _ else _)<>_|- _=>
cbn[Yl5t]in H;pose proof(Yl5s c n H G)as Step;
pose proof(N.mul_le_mono_l(N.succ(Yl5r(c*n2w 2+n2w 1024)%w)) (Yl5r c)YSL ltac:(lia))as Less;
rewrite N.mul_succ_r in Less;cbn[potential];unfold after,log_base in*;lia end.
Qed.
Definition slot {F} (s:state 64 F)x:=match FLOOKUP(locals s)x with Some v=>v|None=>ValWord(n2w 0)end.
Definition has_cap {F} (s:state 64 F)c:=forall u,FLOOKUP(locals s)cap_key=Some u ->u=c.
Lemma slot_cap {F}(s:state 64 F):has_cap s(slot s cap_key).
Proof. intros u H;unfold slot;now rewrite H. Qed.
Lemma log_row_next {F}(s t:state 64 F)c j:
mapped s ->has_cap s c ->evaluate(log_row,s)=(None,t) ->
source_work YI log_row s=Some j ->
exists d,has_cap t d/\ j+YSL*potential d<=log_base+YSL*potential c.
Proof.
intros M A E W.
set(w:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}).
assert(V:YM1 s w)by(split;[reflexivity|intros;reflexivity]).
assert(L:env_is s[(cap_key,c);(strlit "dep_n",slot s(strlit "dep_n"))]).
{ intros x v u D U;cbn[assoc]in D;destruct(YeO x cap_key)as[->|].
- injection D as<-;exact(A u U).
- destruct(YeO x(strlit "dep_n"))as[->|];[injection D as<-;unfold slot;now rewrite U|discriminate]. }
pose proof(@goes_sound F log_specs 60(log_specs_ok F)log_row s _ w 0 _ _ _ _ M L V(log_go c _ w)_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(l&u&Env&_&d&D&Pay). exists d;split;[intros z Z;exact(Env _ _ _ D Z)|exact Pay].
Qed.
End Qdyx.

Module Qdyy.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import QTv QbW Qat.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qdyx QdTx QbS QdU2 QdU5.
Definition value_at {F}(s:state 64 F):=match FLOOKUP(locals s)cap_key with Some v=>v|None=>ValWord(n2w 137438953472)end.
Definition balance {F}(s:state 64 F):=YSL*potential(value_at s).
Lemma found {F} (s:state 64 F):has_cap s(value_at s).
Proof. intros x H;unfold value_at;now rewrite H. Qed.
Lemma credit_le {F} (s:state 64 F)c:has_cap s c->balance s<=YSL*potential c.
Proof.
intros A;unfold balance,value_at;apply N.mul_le_mono_l.
destruct(FLOOKUP _ _)as[x|]eqn:H;[rewrite(A _ H);lia|apply N.le_0_l].
Qed.
Definition left {F}(r:option(panSem.result 64))(s:state 64 F):=match r with None=>balance s|_=>0 end.
Definition carries {F}(p:prog 64)(n:N):=forall(s:state 64 F)r t h,mapped s->evaluate(p,s)=(r,t)->r<>Some TimeOut->source_work YI p s=Some h->h+left r t<=n+balance s.
Lemma capacity_window {F} guard base key scale stride byte:
Ya9f log_row=Some(byte,indexed_address base key scale) ->
nested_stride base log_row=Some 0 ->nested_stride key log_row=Some stride ->
0<stride*scale<=32 ->
let cost:=YI(While guard log_row)in @carries F(While guard log_row) (cost+YkoH+(cost+log_base)*Yjo(stride*scale)).
Proof.
intros read base_fixed step range cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y05 base key scale stride st).
set(fuel:=fun st c=>(cost+log_base)*rank st+YSL*potential c).
assert(bound:h+left r t<=cost+YkoH+fuel s(value_at s)).
{ eapply(Yl69 YI guard log_row(fun st k=>mapped st/\exists c,has_cap st c/\ k=fuel st c)YkoH balance);
[intros st z[_[c[A ->]]];unfold fuel;pose proof(credit_le _ _ A);lia| |split;[exact M|exists(value_at s);split;[apply found|reflexivity]]|exact E|exact good|exact W].
intros st k v res u[Map[c[A0 ->]]]G nz clk B nt j J.
pose proof(YkoI F(dec_clock st)res u j Map B nt J)as Last.
destruct res as[res|];[destruct res|];try solve[lia|exact(QdU5.no_brk log_row eq_refl _ _ B)].
all:destruct(Ya9g _ _ _ _ _ _ read B ltac:(auto))as[val V];
destruct(Y7y _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);
destruct(Ya7H _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhS _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhS _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhS _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
destruct(log_row_next(dec_clock st)u c j Map A0 B J)as(d&Cap&Pay).
assert(L:rank u<rank st).
{ unfold rank,Y05;rewrite(Yus _ _ _ _ _ scale p' i'),Ya9h.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya24;assumption. }
assert(Pos:0<cost)by(change(0<1+operand_steps guard);lia).
assert(L0:(cost+log_base)*(rank u+1)<=(cost+log_base)*rank st)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in L0.
exists(fuel u d);split;[unfold fuel;lia|split;[split;[exact(YQ _ _ _ _ B Map)|exists d;auto]|unfold fuel;fold cost;lia]].
}
unfold balance;unfold fuel in bound;assert(S:rank s<=Yjo(stride*scale)).
{ unfold rank,Y05.
unfold Yjo;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Ywk;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
}
nia.
Qed.
End Qdyy.

Module Qdyz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import QTv QbW Qat.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qdyx QdTx QbS Qdyy.
Local Open Scope fmap_scope.
Lemma paid_dec {F} key sh e q n:key<>cap_key -> @carries F q n -> @carries F(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Ne Q s r t k M E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;cbn[left];lia].
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q(set_var key v s)_ _ _ M B Nt J)as P.
unfold left,balance,value_at in*;cbn[set_var set_locals locals]in*;rewrite FLOOKUP_UPDATE in P. destruct(decide _)in P;[congruence|].
destruct(FLOOKUP(locals s)key);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;lia.
Qed.
Lemma paid_inc {F} x e:x<>cap_key ->@carries F(Assign Local x e)(YI(Assign Local x e)).
Proof.
intros N s r t k M E Nt W;rewrite Ybb in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;cbn[left];try lia.
unfold balance,value_at;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|lia].
Qed.

Lemma seq_fee {F} p q a b:@carries F p a->@carries F q b->@carries F(Seq p q)(1+(a+b)).
Proof.
intros P Q s r t k M E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ _ M L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+balance s);cbn[left]in*;lia.
- destruct(YaN YI q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ _ M L ltac:(discriminate)J)as X;cbn[left]in X.
pose proof(Q _ _ _ _(YQ _ _ _ _ L M)E Nt Hw).
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+balance s);lia.
Qed.
Definition log_extra:N:=Eval vm_compute in YkoH+(4+log_base)*Yjo 8.
Theorem log_loop_work F:@carries F log_loop(4+log_extra).
Proof.
rewrite(proj2 loop_shapes);exact(@capacity_window F log_guard(strlit "lp") (strlit "j")8 1 false eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate)).
Qed.

Theorem row_fee F:@carries F YUY(100+log_extra).
Proof.
assert(P:exists x,@carries F YUY x/\ x<=100+log_extra).
{ eexists;split. - do 4(eapply paid_dec;[discriminate|]). eapply seq_fee;[apply log_loop_work|apply paid_inc;discriminate]. - vm_compute;discriminate. } destruct P as(x&P&L);intros s r t k M E G W;specialize(P s r t k M E G W);lia.
Qed.
End Qdyz.

Module Qdz0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import QTv QbW Qat.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qdyx QdTx QbS Qdyy Qdyz QdTv.
Definition receipt_extra:N:=Eval vm_compute in(100+log_extra)+(4+(100+log_extra))*31457280+YSL*37.
Theorem limited_receipt {F}(s t:state 64 F)n i r h:n<=31457280 ->Yl5o n s i ->
mapped s ->evaluate(YQW,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YQW s=Some h ->h<=4+receipt_extra.
Proof.
intros Small Cur M E good W.
set(cost:=YI(While YkoD YUY)).
set(fuel:=fun(st:state 64 F)j=>(cost+(100+log_extra))*(n-j)+balance st).
assert(bound:h<=cost+(100+log_extra)+fuel s i).
{ refine(Yl5G YI YkoD YUY(fun st k=>mapped st/\ exists j,Yl5o n st j/\ k=fuel st j) (100+log_extra)_(fuel s i)s r t(conj M(ex_intro _ i(conj Cur eq_refl)))E good h W).
intros st k v res u(Map&x&Ix& ->)G nz clk B nt j J.
pose proof(row_fee F(dec_clock st)res u j Map B nt J)as Last. change(balance(dec_clock st))with(balance st)in Last.
destruct res as[res|];[destruct res|];cbn[left]in Last;try solve[unfold fuel;rewrite N.add_0_r in Last;eapply N.le_trans;[exact Last|rewrite N.add_comm;apply N.add_le_mono_r,N.le_add_l]].
- pose proof(YhS(strlit "i")YUY 1 eq_refl(dec_clock st)_(proj1(proj2 Ix)))as Delta;rewrite B in Delta;contradiction.
- pose proof(Yl5p st u n x v _ Small Ix G nz B ltac:(auto))as Next;
pose proof(proj1 Next)as Lt;assert(Pos:0<cost)by(change(0<4);lia);
assert(L0:(cost+(100+log_extra))*(n-(x+1)+1)=(cost+(100+log_extra))*(n-x))by(f_equal;lia);
rewrite N.mul_add_distr_l,N.mul_1_r in L0;
exists(fuel u(x+1));unfold fuel;fold cost;rewrite<-L0;split;[lia|split;[exact(conj(YQ _ _ _ _ B Map)(ex_intro _(x+1)(conj Next eq_refl)))|lia]].
}
assert(C:potential(value_at s)<=37)by(unfold potential,Yl5r;destruct(value_at s)as[[m]| |];lia).
unfold fuel,balance in bound;change cost with 4 in bound.
change receipt_extra with((100+log_extra)+(4+(100+log_extra))*31457280+YSL*37);nia.
Qed.
Print receipt_extra.
End Qdz0.

Module Qdz1.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaD Qaw QaP QaO QaG QZ Qad QvH Qaf QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QiY Qcv QfQ QfM Qcq Qn1 Qab QaK QfO QaV Qfl QdLo QaF5 QgT QbW Qac Qhq QbH Qi0 Qag Qaa Qau Qde Qcn Qai QaM Qcf QvD QAk QuO QnM QhV QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qja Qqs Qij QeM QeO Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Import string.
Import QTQ QEM Qc2 QAQ QbK QnU QQi Qqf Q5z Q6D QFQ QyV Qzh QdLU QdLQ QsD QmH QSw Qlh QdMX.

Import QsO QoV QaZ Qae Qcz Qav Qgk Qfp QdMf Qld QdMN QxA QxB QdNa QdNb.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QdNc Qdz0 QMZ QFB QeM.
Definition layer0:=(strlit "record_pre_state_read",price_of refreshed guestFn_record_pre_state_read)::refreshed.
Definition layer1:=(strlit "get_pre_state_account_optional",price_of layer0 guestFn_get_pre_state_account_optional)::layer0.
Definition layer2:=(strlit "get_account_optional",price_of layer1 guestFn_get_account_optional)::layer1.
Definition layer3:=(strlit "get_account",price_of layer2 guestFn_get_account)::layer2.
Definition nodes:=(strlit "nodedb_lookup",price_of layer3 guestFn_nodedb_lookup)::layer3.
Definition code_db:=(strlit "ws_get_code",price_of nodes guestFn_ws_get_code)::nodes.
Definition keyed:=(strlit "sk_make",price_of code_db guestFn_sk_make)::code_db.
Definition layer4:=(strlit "get_code",price_of keyed guestFn_get_code)::keyed.
Definition layer5:=(strlit "ext_code_of",price_of layer4 guestFn_ext_code_of)::layer4.
Definition layers:=Eval vm_compute in List.firstn 9 layer5.
Definition recent:=layers++refreshed.
Lemma Ylxm:Y2C recent.
Proof. apply YkXu;[exact account_prices_ok|vm_compute;reflexivity]. Qed.
Definition Ylxn s:=rate_quote(Ymv(over recent)2) (over recent) (Ycq[(strlit "process_unchecked_system_transaction",s);(strlit "alloc",84)])100%nat(Yh guestFn_process_checked_system_transaction).
Eval vm_compute in List.map snd layers.
Eval vm_compute in Ylxn 0.
Local Opaque Qdz0.receipt_extra Ymv YQo.
Section Price.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis env:YiY root start(over recent).
Theorem checked_paid s c:Yb7 C root start(Yh guestFn_process_unchecked_system_transaction)s ->Ylxn s=Some c ->
Yb7 C root start(Yh guestFn_process_checked_system_transaction)c.
Proof.
intros S Q.
pose proof(YkoU C root start _ _ _ _ _ _ YkfF(YkoU C root start _ _ _ _ _ _ QKP.alloc_decl(no_rate C root start) (alloc_paid C root start))S)as R.
exact(YkgU C _ _ _ root start(fun p n H=>YWv _ _ _ 2 env p n H)env R _ _ _ Q).
Qed.
End Price.
End Qdz1.

Module Qdz2.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Import Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q1N QEK Qld QdY6 Q3e QdYZ QdYi QdYo QZJ QdYn QdYy QdYf QdZ2.
Theorem hot_frames_flat five rate cheap dear deposit last terminal middle high clean:
cheap<=dear ->five<=dear*5 ->middle<=last ->cheap<=middle ->middle+deposit<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->
covered_starts(fun _ _ s0 k=>YQS QG.entry_call(set_clock k s0)rate middle) ->
cleanup_bound rate clean ->139+QdYx.storage_cheap<=cheap ->139+YVN<=cheap ->
covered_starts(fun _ _ s0 k=>YlH2 QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>five_split QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>hash_split QG.entry_call(set_clock k s0)rate cheap) ->YFT rate YV terminal ->
covered_starts(fun _ _ s0 k=>QdZ2.whole_split QG.entry_call(set_clock k s0)rate high) ->
covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
Yb7 rate Yal sys(Yh guestFn_run_frames) (YlGc terminal YE7(dear*(YE7+98)+last))).
Proof.
intros Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Med Cl Cs Cc Old Hash Split Dear Done.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr(YaA _ _(YaA _ _ Split(YaA _ _ Hash Old)) (YaA _ _ Med Cl)))(YaA _ _(YaA _ _(YaA _ _ Dear Done)Ykzr)
(YaA _ _ Yc3(YkjQ _ 3(YaA _ _ Yc3 YfK)))))).
intros input ctxt s0 k((D& (Rounds&HashRows&OldRows) &Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold Yf2 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkjP input ctxt s0(k+3)D Meter Checked)as Prem.
refine(YlGd _ _(money dear deposit last)terminal rate _ _
(YlA rate _ _ Yal sys YV terminal Top Row)_ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdZ2.priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last D Prem Pay Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Rounds HashRows OldRows Cs Cc Medium _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+intros a b i Reach Run Map Has Step;exact(Clean a b i Reach Run Map Has Step).
+exact Fin.
- intros s t q Me G;exact(money_data dear deposit last s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
pose proof(YJr h _ _ G P)as ->.
assert(A:deposit<=dear*98)by lia.
pose proof(N.mul_le_mono_r _ _(N.of_nat l)A)as A1;rewrite<-N.mul_assoc in A1.
assert(A2:dear*(m+98*N.of_nat l)<=dear*(YE7+98))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in A2 at 1.
exists m,(dear*m+deposit*N.of_nat l+last);(split;[exact G|split;[exact B|split;[|lia]]]).
exists m,l,last;auto 6.
Qed.
End Qdz2.

Module Qdz3.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP Q0f Qam Qbe QfU QaX Qb0.
Import panProps.
Import words.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ylxo(p:prog 64):=match p with
|Dec k One _(Seq(If _ _ _) (If _ _ _))=>bool_decide(k=strlit "done")
|_=>false end.
Definition catches_driver(p:prog 64):=match p with
|Call(Some(_,Some _))f _=>negb(outside_driver f)
|_=>false end.
Definition Ylxp f:=outside_names YCh f||bool_decide(f=strlit "process_transaction").
Lemma round_only:Ylxo YV=true/\
forallb(YaG Ylxo outside_driver)(functions guestAst)=true/\
forallb(YaG catches_driver Ylxp)(functions guestAst)=true/\
excludes_site catches_driver Ylxp Ydv=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition clean(r:option(result 64)):=match r with
|None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>True
|_=>False end.
Local Ltac resume_entry H:=
destruct H as(vs&Args&Lookup&Nonzero);
rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma clean_edge {F} p(s:state 64 F)q u:code s=Yi ->
child_run p s q u ->catches_driver p=false ->clean(fst(evaluate(p,s))) ->
clean(fst(evaluate(q,u))) \/excludes_site Ylxo outside_driver q=true.
Proof.
intros C Edge Safe;destruct Edge;
rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s|+ (x,val))s).
destruct(evaluate(p,set_locals(locals s|+ (x,val))s));auto.
- destruct(evaluate(p,s))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct kind as[[dst[[tag[k h]]|]]|].
+intros;right;refine(Yeq _ _(proj1(proj2 round_only))_ _ _ _ _ _ C H _).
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

Theorem Ylxq {F} (s t x:state 64 F):
code s=Yi ->evaluate(Ydv,s)=(None,t) ->
reached Ydv s YV x ->exists y,evaluate(YV,x)=(None,y).
Proof.
intros C Run Path.
destruct round_only as(Mark&Closed&Tables&Top).
assert(W:forall q u,reached Ydv s q u ->
clean(fst(evaluate(q,u))) \/excludes_site Ylxo outside_driver q=true).
{ intros q u R;induction R.
- left;rewrite Run;exact I.
- pose proof(YP _ _ C _ _ R)as Cp.
destruct IHR as[Ok|No].
+exact(clean_edge _ _ _ _ Cp H(YaT _ _ Tables _ _ _ _ C Top R)Ok).
+right;exact(YC7 _ _ Closed _ _ _ _ Cp H No). }
destruct(W _ _ Path)as[Yes|No].
- destruct(evaluate(YV,x))as[[r|]y]eqn:E;[|eauto].
pose proof(Y9p _ _ _ E)as Flow;destruct r;contradiction.
- change(excludes_site Ylxo outside_driver YV=true)in No;vm_compute in No;discriminate.
Qed.
End Qdz3.

Module Qdz4.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Import Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q1N QEK Qld QdY6 Q3e QdYZ QdYi QdYo QZJ QdYn QdYy QdYf QdkA.

Import Qdz3 Qb0 Qa7.
Theorem Ylxr five rate cheap dear deposit last terminal paired middle opening high clean:
cheap<=dear ->five<=dear*5 ->middle<=last ->paired+deposit<=dear*44998 ->N.max(cheap*3) (6*five)<=middle ->N.max middle(N.max cheap opening+deposit)<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->
covered_starts(fun _ _ s0 k=>QdkB.focused_split QG.entry_call(set_clock k s0)rate paired middle opening) ->
cleanup_bound rate clean ->139+QdYx.storage_cheap<=last ->139+YVN<=cheap ->
covered_starts(fun _ _ s0 k=>QdkA.self_shallow QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>QdkA.dual_split QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>QdkA.hash_split QG.entry_call(set_clock k s0)rate cheap) ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx rate s YV terminal) ->
covered_starts(fun _ _ s0 k=>QdkA.whole_split QG.entry_call(set_clock k s0)rate high) ->
covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)Ydv row ->
evaluate(Ydv,row)=(None,fin) ->reached Ydv row Yal sys ->
Yb7 rate Yal sys(Yh guestFn_run_frames) (YlGc terminal YE7(dear*(YE7+98)+last))).
Proof.
intros Q1 Q2 Q3 Qp Q4 Q5 Q6 Q7 Q8 Med Cl Cs Cc Old Hash Split Dear Done.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr(YaA _ _(YaA _ _ Split(YaA _ _ Hash Old)) (YaA _ _ Med Cl)))(YaA _ _(YaA _ _(YaA _ _ Dear Done)Ykzr)
(YaA _ _ Yc3(YkjQ _ 3(YaA _ _ Yc3 YfK)))))).
intros input ctxt s0 k((D& (Rounds&HashRows&OldRows) &Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)row fin sys Root Run0 Site.
pose proof(Yn _ _ _ _ _ _ Root Site)as Top.
unfold start_setup in D;unfold Yf2 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(Map0&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkjP input ctxt s0(k+3)D Meter Checked)as Prem.
assert(OnRow:Yb7 rate Yal sys YV terminal).
{ intros a R Ma Ha.
destruct(Ylxq row fin a(eq_trans(Yll _ _ _ _ Root)(proj1 Map0))Run0(Yn _ _ _ _ _ _ Site R))as(y&Y).
exact(Row a y(Yn _ _ _ _ _ _ Top R)Y Ma Ha). }
refine(YlGd _ _(money dear deposit last)terminal rate _ _
OnRow _ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdkB.priced_rounds input ctxt s0 k rate cheap five paired middle opening high clean dear deposit last D Prem Pay Q1 Q2 Q3 Qp Q4 Q5 Q6 Q7 Q8 Rounds HashRows OldRows Cs Cc Medium _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+intros a b i Reach Run Map Has Step;exact(Clean a b i Reach Run Map Has Step).
+exact Fin.
- intros s t q Me G;exact(money_data dear deposit last s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
pose proof(YJr h _ _ G P)as ->.
assert(A:deposit<=dear*98)by lia.
pose proof(N.mul_le_mono_r _ _(N.of_nat l)A)as A1;rewrite<-N.mul_assoc in A1.
assert(A2:dear*(m+98*N.of_nat l)<=dear*(YE7+98))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in A2 at 1.
exists m,(dear*m+deposit*N.of_nat l+last);(split;[exact G|split;[exact B|split;[|lia]]]).
exists m,l,last;auto 6.
Qed.
End Qdz4.

Module Qdz5.

Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Import Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q1N QEK Qld Q6p QFC Q54 QFH QCH QEi QDj Q4f Q6q Q6C Q55 QXQ Q56 QNI QY4 QJ6 Qde4 QWj QMN QdeX Q3e QdeZ Qdea Q0q QdYp QZJ QdYf Qdz2.



Import QdmG Qdz4 Qb0.


Definition small_round:=Eval vm_compute in N.max Qdjp.push_price((Qdjv.YlbG+2)/3).
Definition unit_fee:=Eval vm_compute in N.max(N.max small_round((Ylfu+4)/5))
(N.max((N.max QdjB.YlZU(QdjB.YlZV+Ylft)+97)/98) (N.max((Qdla.whole_price+97)/98) ((Qdla.whole_price+Ylft+195)/196))).
Lemma expanded:YsJ Yie ->covered_starts(fun _ _ s0 k=>QdkA.hash_split QG.entry_call(set_clock k s0)lean_rate small_round).
Proof.
intro G;refine(YbZ _ _ _(YaA _ _
(Qdk9.Ylbv G)
(Qdle.cheap_rounds G))).
intros input ctxt s0 k(Rows&Quick);split.
2:{ assert(Q:Qdjp.push_price<=small_round)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots.
destruct(Quick a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia. }
assert(Le:Qdjv.YlbG<=small_round*3)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots;destruct(Rows a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia.
Qed.
Print small_round.
Print unit_fee.
Definition joint_frames_total:=Eval vm_compute in YlGc QdlI.YleZ YE7(unit_fee*(YE7+98)+Ylfs).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)Ydv row ->
evaluate(Ydv,row)=(None,fin) ->reached Ydv row Yal sys ->
Yb7 lean_rate Yal sys(Yh guestFn_run_frames)joint_frames_total).
Theorem joint_frames:Qddk.YlRj ->YsJ Yie ->joint_frames_paid.
Proof.
intros First G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)Ydv row ->
evaluate(Ydv,row)=(None,fin) ->reached Ydv row Yal sys ->
Yb7 lean_rate Yal sys(Yh guestFn_run_frames) (YlGc QdlI.YleZ YE7(unit_fee*(YE7+98)+Ylfs)))).
refine(Ylxr Ylfu lean_rate small_round unit_fee Ylft Ylfs QdlI.YleZ Qdiz.low_quick_price QdjB.YlZU QdjB.YlZV Qdla.whole_price QdlI.YleY _ _ _ _ _ _ _ _ _(QdkK.YlcH First YL2 G) (QdlI.Ylee YL2 G)_ _(selfish G) (hashed G) (expanded G) (QdlI.Ylef YL2 G) (Qdla.whole_given YL2 G));vm_compute;discriminate.
Qed.
 
Theorem joint_frames_hold:Qddk.YlRj ->YjF YGy YFf ->YL7 ->joint_frames_paid.
Proof. intros First A C;exact(joint_frames First(Yklv(YklK YV _ _ A)C)). Qed.


Print joint_frames_total.
End Qdz5.

Module Qdz6.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Import Qd3b Qb9x Qll Qci QaP QaK Q9K Qab QaG Qag QaO Qaq Qap QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel QDz QdZ Qpt QbQy QAA QaF Qac Qb6 QmE QMf.

Import QOe QjB Qpe QpO Qak Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qix QdND Qf0 Qcy QbP QfN Qzg Qdg Qet Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB QbC QbY QjF QBx Q21 Qq1 QBZ QdNE QdNH QeM QeO Qfm QiJ Qlh QdE4 QvD Qxc Qpj QlB QPW QN QT QJ Qck QU QQ QY QcO QkG QbW QXb Qat QaE Qai Qd3f Qaf Qaa QAQ QbD Qao Qde Qau QdNF Qcn Qik Qln QwU Qcf QjD Q9f Qm0 QaT Qax Qam Qa2 QaX Qcm QCP QdST QdUz QdV1 Q1U QbT QdVU QWu QdVV.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT Qav Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qfa QCC QQa QbY Q6r Qcy QTw Qc9 QtP Qyo QpD QjQ Qba QHe Qbe QaL QaE Qc7 Qqo QQ QaX QYk QdNC Qgk Qfp.
Import ListNotations.
Import Q3e Qba QBx QkG Qo6.

Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Open Scope N_scope.
 
Definition Ylxs {F}(start:state 64 F):Prop:=forall head u,reached QG.entry_call start driver head ->YnR head ->clock head<>0 ->
evaluate(YV,dec_clock(Yc4 head))=(None,u) ->~YlM u.
Theorem Ylxt:covered_starts(fun _ _ s0 k=>Ylxs(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 3 _ Yc3)(Yqv 3 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&_).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts,Meter;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as Bs.
destruct(YgW(set_clock(k+3)s0)M Bs(YgY _(proj1 M)Sites))as(U&P).
assert(Eq:set_clock(k+3)s0=Yhw 3(set_clock k s0))by reflexivity.
set(late:=set_clock(k+3)s0)in*.
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
pose proof(proj1(proj2 Above0))as Heads1.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YUx late(0+1))
by(intros q Late R;exact(YIB input ctxt s0(k+3) (0+1)D(YiT _ _ Setters)
(proj1(Yn1 late 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
intros head u At Done Nz Run Active.
pose proof(Yos 3 _ _ _ _ At)as Hd;rewrite<-Eq in Hd.
pose proof(YkOE 3 _ _ _ _ Run ltac:(discriminate))as Run3.
assert(Dec:Yhw 3(dec_clock(Yc4 head))=dec_clock(Yc4(Yhw 3 head))).
{ change(set_clock((clock head-1)+3)(Yc4 head)=set_clock((clock head+3)-1)(Yc4 head)).
replace((clock head-1)+3)with((clock head+3)-1)by(clear -Nz;lia);reflexivity. }
rewrite Dec in Run3.
assert(First:Yao Yar(Yc4(Yhw 3 head))=true).
{ unfold Yao;change(eval(Yc4(Yhw 3 head))Yar)with(Some(ValWord(n2w 1:word 64)));cbn.
destruct(clock head+3=?0)eqn:Z;[apply N.eqb_eq in Z;lia|vm_compute;reflexivity]. }
pose proof(QbB.prefix_next _ _ _(QbB.prefix_entry(Yhw 3 head))First Run3)as Px.
assert(On:Yao Yar(Yhw 3 u)=true).
{ destruct Active as(w&G&W);unfold Yao;change(eval(Yhw 3 u)Yar)with(eval u Yar);rewrite G.
unfold ValWord;cbv beta iota;destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|].
change(clock(Yhw 3 u))with(clock u+3);destruct(clock u+3=?0)eqn:Z;[apply N.eqb_eq in Z;lia|reflexivity]. }
assert(Late:2<=clock(Yhw 3 u))by(change(2<=clock u+3);lia).
pose proof(YjRf input ctxt s0(k+3)0(Yhw 3 head) (Yhw 3 u)D U1 P1 Roots1 Heads1 Hd Done Px On ltac:(lia))as(_&Same).
pose proof(evaluate_clock _ _ _ _ Run)as Less;change(clock u<=clock head-1)in Less.
apply(f_equal(@clock _ _))in Same;change(clock u+3=clock head+3)in Same;lia.
Qed.
 
Definition Ylxu terminal:=2+(1+((8+terminal)+2)).
Section Once.
Context {F:Type}(rate terminal:N)(start:state 64 F).
Theorem Ylxv root x:Ylxs start ->reached QG.entry_call start root x ->Yb7 rate root x YV terminal ->
forall head,reached root x driver head ->mapped head ->has_heap head ->YnR head ->
Yfx rate head driver(Ylxu terminal).
Proof.
intros Once Top Dear head At M Heap Done.
refine(dec_at rate head(strlit "go")One(panLang.Const(n2w 1))_(Seq Yca(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yca _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
change(Yfx rate(Yc4 head)Yca(8+terminal)).
assert(Site:reached root x Yca(Yc4 head)).
{ eapply reached_child;[eapply reached_child;[exact At|eapply dec_run;reflexivity]|exact(seq_left_run _ _ _)]. }
set(s:=Yc4 head)in*.
assert(Heaps:has_heap s)by exact Heap.
assert(Ms:mapped s)by exact M.
intros r t k E NT W.
assert(Idle:forall y h,~YlM y ->has_heap y ->evaluate(Yca,y)=(r,t) ->source_work YI Yca y=Some h ->
h+owed rate r t<=4+rate*room y/\(resumes r=true ->has_heap t)).
{ intros y h Off Hx Ex Hw;pose proof(YkjN y Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end y r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None y)with(rate*room y);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
assert(On:YlM s)by(exists(n2w 1);split;[reflexivity|intro Bad;vm_compute in Bad;discriminate Bad]).
pose proof On as(v&G&NZ).
unfold Yca in E,W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YV,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI YV(dec_clock s))as[j J].
assert(Inside:reached root x YV(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside Ms Heaps res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-Ybb,J in W;change(YI(While Yar YV))with 4 in W.
destruct(YaN YI Yca u)as[h H].
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[apply YkjK in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9p _ _ _ B)].
change(While Yar YV)with Yca in E,W;rewrite H in W.
change(Some(4+(j+h))=Some k)in W;apply YkjK in W;subst k.
pose proof(Once head u(Yn _ _ _ _ _ _ Top At)Done C B)as Off.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(Idle u h Off Hu E H)as(A&Ha);split;[lia|exact Ha].
Qed.
End Once.
End Qdz6.

Module Qdz7.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi Qxi QdG QeZ QaJ Qac QzB QaMR QJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeT Qak QaZ Qbeg QkY Qgu QT QU QIG QcLW QyR Qb3 QcOS QFn QxI QAe QJ Qac Qag Qbo Qaa QN QM6 QcN1 Qef Qhh Qb6.
Import lemmas.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qbet Qbeu QY QT QU QcZ QQ QAe Qac Qag QN QaG QaK Qak Qgp Qbo Qa2 Qjh Qax QjV Qao QdG QkY QFn Qmi Qgu Qa3 Qmp QJ Qa5x Qa6 QyW QdT3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbu QbX Qrg QN QT Qa2 QjV QaU Qao QJ Qaf Qag.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi Qxi QdG QeZ QaJ Qac QzB QbAB QJ Qdis Q1l Qdh QkG QyW QHM Qa2 QaT.

Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
 
Definition Ylxw(p:prog 64):bool:=match p with panLang.Return(panLang.Const w)=>bool_decide(w=n2w 1)|_=>false end.
 
Fixpoint gives f(p:prog 64):bool:=negb(hasc f p) ||match p with
|Seq a b=>negb(hasc f a) &&gives f b||negb(hasc f b) &&(gives f a||falls_through a&&Ylxw b)
|If _ a b=>gives f a&&gives f b
|Dec _ _ _ q=>gives f q
|DecCall _ _ g _ q=>negb(bool_decide(g=f)) &&gives f q
|_=>false end.
Definition Ylxx(r:option(result 64)):Prop:=match r with None=>False|Some(panSem.Return v)=>v=ValWord(n2w 1)|_=>True end.
Lemma Ylxy p:Ylxw p=true ->forall {F}(s t:state 64 F)r,evaluate(p,s)=(r,t) ->Ylxx r.
Proof.
intros O F s t r E;destruct p;try discriminate O;cbn[Ylxw]in O;destruct e;try discriminate O;apply bool_decide_spec in O;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- _;[reflexivity|exact Logic.I].
Qed.
Theorem Ylxz f p:gives f p=true ->forall {F}(s t x:state 64 F)c args r,
lreach p s c x ->YN c f args ->evaluate(p,s)=(r,t) ->Ylxx r.
Proof.
induction p;intros Ok F sa ta xa ca aa rr L Here E;
(cbn[gives]in Ok;lazymatch type of L with lreach ?q _ _ _=>destruct(hasc f q)eqn:Has end;[cbn[negb orb]in Ok|exfalso;exact(YgA _ _ _ _ _ _ L Here Has)]);try discriminate Ok;
destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(q&u&Step&In)].
 
- contradiction Here.
- inversion Step;subst;clear Step.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
lazymatch goal with V:eval ?z _=Some ?v|- _=>rewrite V in E end.
rewrite(proj2(bool_decide_spec _))in E by(symmetry;reflexivity||reflexivity).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- <-.
exact(IHp Ok _ _ _ _ _ _ _ In Here Run).
 
- contradiction Here.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
apply orb_true_iff in Ok as[Ok|Ok];apply andb_true_iff in Ok as[O1 O2];apply negb_true_iff in O1.
+inversion Step;subst;[no_such|].
lazymatch goal with V:evaluate(_,_)=(None,_) |- _=>rewrite V in E end.
exact(IHp2 O2 _ _ _ _ _ _ _ In Here E).
+inversion Step;subst;[|no_such].
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end.
apply orb_true_iff in O2 as[O2|O2].
*pose proof(IHp1 O2 _ _ _ _ _ _ _ In Here Run)as Q;destruct r1 as[r1|];[injection E as<- <-;exact Q|contradiction Q].
*apply andb_true_iff in O2 as[O2 O3];pose proof(Yio _ O2 _ _ _ Run)as Q.
destruct r1 as[r1|];[injection E as<- <-;destruct r1;try exact Logic.I;contradiction Q|exact(Ylxy _ O3 _ _ _ E)].
 
- contradiction Here.
- apply andb_true_iff in Ok as[O1 O2].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
inversion Step;subst;lazymatch goal with V:eval ?s1 _=Some _|- _=>rewrite V in E end.
cbv beta iota delta[ValWord]in E;destruct(negb _);[exact(IHp1 O1 _ _ _ _ _ _ _ In Here E)|exact(IHp2 O2 _ _ _ _ _ _ _ In Here E)].
 
- cbn[YN]in Here;destruct Here as[-> ->];rewrite(proj2(bool_decide_spec _)eq_refl)in Ok;discriminate Ok.
- inversion Step;subst;clear Step;apply andb_true_iff in Ok as[_ Ok].
lazymatch goal with B1:evaluate(_,_)=(Some(panSem.Return ?v),_),En1:entry_call _ ?g _ _ _ _|- _=>
destruct En1 as(vs&Args&Look&Tick);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look in E;rewrite ?fix_clock_evaluate in E;
rewrite(proj2(N.eqb_neq _ _)Tick)in E;rewrite B1 in E end.
cbn in E;rewrite ?(proj2(bool_decide_spec _)eq_refl)in E.
repeat(destruct(bool_decide _)in E;[|injection E as<- <-;exact Logic.I]).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- <-.
exact(IHp Ok _ _ _ _ _ _ _ In Here Run).
Qed.
Example prologue_gives:gives(strlit "run_precompile")prologue=true.
Proof. vm_compute;reflexivity. Qed.
 
Local Abbreviation YjW:=(Yh guestFn_frame_start).
Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Definition Yly0(p:prog 64):bool:=match p with Seq(If(Cmp _(Var Local i)_)_ _)_=>bool_decide(i=strlit "idx") &&hasc(strlit "pre_ecrecover")p|_=>false end.
Definition Yly1:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_precompile"].
Definition no_run f:=negb(in_list Yly1 f).
Example run_closed:forallb(YaG Yly0 no_run)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example start_single:Yly0 run_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma to_run names root {F}(s u:state 64 F):code s=Yi ->excludes_site Yly0(fun f=>named names f||no_run f)root=true ->reached root s run_body u ->
exists f c x args b ls rt,named names f=true/\lreach root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\reached b(set_locals ls(dec_clock x))run_body u.
Proof. intros C O R;exact(Yop Yly0(named names)no_run run_closed root s _ u C O R start_single). Qed.
Lemma Yly2 a f:named[a]f=true ->f=a.
Proof. unfold named;cbn[existsb];intro N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;auto. Qed.
Definition opened {F}(s:state 64 F):=set_var(strlit "done")(ValWord(n2w 0))(set_var(strlit "err")(ValWord(n2w 0))s).
Theorem Yly3 {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists(entry z before last:state 64 F),Yl entry=Yl s/\code entry=Yi/\ (exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\entry=set_locals ls(dec_clock(opened s))) /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\FLOOKUP(locals before)(strlit "done")=Some v/\Yl before=Yl z) \/
(exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err/\Yl handler=Yl z/\code handler=Yi/\evaluate(Y0d,handler)=(None,before))) /\
evaluate(Y39,before)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool eqn:Sh in B2;[|discriminate B2].
destruct(clock _=?0)eqn:Tick in B2;[discriminate B2|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
assert(Inside:exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\entry=set_locals ls(dec_clock(opened s))).
{ do 2 eexists;split;[exists[];split;[reflexivity|split;[unfold lookup_code;change(code(opened s))with(code s);rewrite C,Fn;rewrite Sh;reflexivity|exact Tick]]|reflexivity]. }
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[left;exists v;split;[exact Run|split;reflexivity]|auto]]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y0d in B2 end.
destruct(evaluate(Y0d,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(Yio Y0d eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
Theorem Yly4 {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YRL t \/exists en z,(exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\en=set_locals ls(dec_clock(opened s))) /\ Yl en=Yl s/\
evaluate(prologue,en)=(Some(panSem.Return(ValWord(n2w 0))),z) /\Yl t=Yl z.
Proof.
intros C E;destruct(Yly3 _ _ _ C E)as(en&z&before&last&Entry&Code&Inside&Path&Tail&End).
destruct(YfBP before last ret Tail)as[Stop|(Done&SameTail)].
- left;change(YRL(Yl t));rewrite End;exact Stop.
- destruct Path as[(v&B&Local&Same)|(err&handler&B&Loc&H&Ch&Catch)].
+right;rewrite Done in Local;injection Local as<-;exists en,z;exact(conj Inside(conj Entry(conj B(eq_trans End(eq_trans SameTail Same))))).
+left;destruct(Yhs handler before err Ch Loc Catch)as(word&ls&u&rv&_&_&Hand&Res).
change(YRL(Yl t));rewrite End,SameTail,Res;exact(YahF _ _ _ Hand).
Qed.
Lemma Yly5 {F}(s x:state 64 F)c args:lreach(Yh guestFn_frame_start)s c x ->YN c(strlit "frame_prologue")args ->
x=opened s/\args=[].
Proof.
intros L Here;cbn[Yh guestFn_frame_start body]in L.
destruct(YlP _ _ _ _ _ _ _ L)as[(-> &_)|(v&Ev&_&L1)];[contradiction Here|].
destruct(YlP _ _ _ _ _ _ _ L1)as[(-> &_)|(v1&Ev1&_&L2)];[contradiction Here|].
destruct(YeD _ _ _ _ _ L2)as[(-> &_)|[In|(z&_&Bad)]];[contradiction Here| |exfalso;exact(YgA _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))].
destruct(YXi _ _ _ _ In)as[(-> & ->)|(a&y&Down&Later)].
- cbn[eval]in Ev,Ev1;injection Ev as<-;injection Ev1 as<-;split;[reflexivity|exact(eq_sym(proj2 Here))].
- exfalso;inversion Down;subst;exact(YgA _ _ _ _ _ _ Later Here ltac:(vm_compute;reflexivity)).
Qed.
Theorem Yly6 {F}(s t u:state 64 F)ret:code s=Yi ->reached YjW s run_body u ->
evaluate(YjW,s)=(Some(panSem.Return ret),t) ->YRL t.
Proof.
intros C R E;destruct(Yly4 s t ret C E)as[Stop|(en&z& (l0&r0&Ent& ->) &Same&Run&_)];[exact Stop|exfalso].
destruct(to_run[strlit "frame_prologue"]YjW s u C ltac:(vm_compute;reflexivity)R)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Yly2 in N;subst f.
pose proof(YP _ _ C _ _(Yac _ _ _ _ L))as Cx.
assert(b=prologue)as ->by(rewrite(Qci.entry_body x _ _ _ _ _ Cx En);reflexivity).
destruct(Yly5 _ _ _ _ L Here)as(-> & ->).
assert(l0=ls)as ->.
{ destruct Ent as(v1&A1&K1&_),En as(v2&A2&K2&_);rewrite A1 in A2;injection A2 as<-;rewrite K1 in K2;injection K2 as<- _;reflexivity. }
destruct(to_run[strlit "run_precompile"]prologue _ u(Cx:code(set_locals ls(dec_clock(opened s)))=Yi)ltac:(vm_compute;reflexivity)In)as(f&c2&x2&a2&b2&l2&r2&N&L2&Here2&_&_).
apply Yly2 in N;subst f.
pose proof(Ylxz _ _ prologue_gives _ _ _ _ _ _ L2 Here2 Run)as Bad;cbn[Ylxx]in Bad;injection Bad as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Lemma Yly7 {F}(s:state 64 F):YRL s ->YnR s.
Proof.
unfold YRL,YnR,Yba,Yfn,Yj;cbn[eval extra.OPT_MMAP].
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| |]|]eqn:R;try discriminate.
intro E;exists rec;split;[reflexivity|].
cbn in E;destruct(classical_dec _)in E;[|discriminate E].
destruct(memory s _)as[w]eqn:M in E;injection E as ->;first[exact M|rewrite<-M;f_equal;unfold word_add;reflexivity].
Qed.
End Qdz7.

Module Qdz8.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbu QbX Qrg QN QT Qa2 QjV QaU Qao QJ Qaf Qag.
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
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
Import Lia.
Import Ast HostMemory.
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QG Qaf Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qaw QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu Qdx QcY Qby Qf2 QbE QbH QfC Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW QaT QdL7 QdLm QdLn QdLl QdMi QdN7 Q4v QvA QdMh Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QUS QdNX Q1N QdRG QdSE Qa1 QU QT QbS Qc9 QQ QN Qc2 Qc7 QaE QJ Qaa QEM QkJ QeS Qae Qg1 QaP QbK QAQ Qah QsD Qgk Qfp Qld QdN8 QaS QmV Qav Qdo Qcs Qat.

Import QdcR QdSF QsZ QYA Qdan Qdao QdZw Qb7 QaL Qfc QbE Qa6i Qdk QN Qdvb.

Import panSem.
Import Qdvj Qdz6 Qdz7 QkG Qa2 QyW QHM Qdh Qak Qbe QaX QdVj.

Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
 
Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
Definition Yly8:mlstring*N:=(strlit "run_precompile",0).
Definition Yly9 base seed:=match way_rows(Yja(Yly8::base))seed[strlit "frame_prologue";strlit "frame_start"]with
|Some l=>Ylu0(Yja(Yly8::base))l start_call|None=>None end.
Definition YlyA base n:=Ylu0(Yja base) [(strlit "run_frames",n)]Yu8.
Definition most(a b:option N):=match a,b with Some x,Some y=>Some(N.max x y)|_,_=>None end.
Lemma YlyB a b n:most a b=Some n ->exists x y,a=Some x/\b=Some y/\n=N.max x y.
Proof. destruct a,b;try discriminate;intros[= <-];eauto. Qed.
Definition split_quote base seed terminal:=plus(Some 1) (most(plus(Ylu6 base seed) (YlyA base(Ylxu terminal)))
(plus(Yly9 base seed) (Ylu0(Yja base)seed Yu8))).
 
Definition driver_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "go") &&hasc(strlit "frame_epilogue")p|_=>false end.
Definition YlyC:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_frames"].
Definition YlyD f:=negb(in_list YlyC f).
Example driver_closed:forallb(YaG driver_mark YlyD)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example driver_inside:match driver with Dec _ _ _ p=>excludes_site driver_mark YlyD p|_=>false end=true/\driver_mark driver=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YjMy {F}(s e:state 64 F):code s=Yi ->reached driver s driver e ->e=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof(proj1 driver_inside)as In;pose proof(proj2 driver_inside)as Mk;pose proof(Yfb _ _ _ _ C Edge)as Cu.
destruct driver eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT driver_mark YlyD driver_closed _ _ _ _ Cu In Tail)as Bad;rewrite Mk in Bad;discriminate Bad.
Qed.
Lemma tail_entry {F}(u e:state 64 F):code u=Yi ->reached Yu8 u driver e ->Yy e=Yy u.
Proof.
intros C R;destruct(Yop driver_mark(named[strlit "run_frames"])YlyD driver_closed Yu8 u _ e C ltac:(vm_compute;reflexivity)R(proj2 driver_inside))
as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Yly2 in N;subst f.
assert(x=u)as ->.
{ change(lreach(Seq drive(panLang.Return(loc "child")))u c x)in L.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[Way|(z&_&Bad)]];[contradiction Here| |exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl)].
refine(proj2(plain_call _ _ _ _ _ _ _ Way));exact Logic.I. }
assert(b=driver)as ->by(rewrite(Qci.entry_body u _ _ _ _ _ C En);reflexivity).
pose proof(YjMy(set_locals ls(dec_clock u))e C In)as ->;reflexivity.
Qed.
Lemma done_frame {F}(s t:state 64 F):Yy t=Yy s ->YnR s ->YnR t.
Proof. intros Eq(rec&G&K);pose proof(f_equal fst Eq)as M;pose proof(f_equal snd Eq)as Gl;change(memory t=memory s)in M;change(globals t=globals s)in Gl;exists rec;unfold Yj in*;rewrite M,Gl;auto. Qed.
Theorem YlyE {F}(s u e:state 64 F):code s=Yi ->reached start_call s run_body e ->evaluate(start_call,s)=(None,u) ->YnR u.
Proof.
intros C R E.
destruct(to_run[strlit "frame_start"]start_call s e C ltac:(vm_compute;reflexivity)R)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Yly2 in N;subst f.
assert(Q:c=start_call/\x=s)by(refine(plain_call _ _ _ _ _ _ _ L);exact Logic.I);destruct Q as(-> & ->).
assert(b=YjW)as ->by(rewrite(Qci.entry_body s _ _ _ _ _ C En);reflexivity).
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&p&l1&sh&ret&z&Args&Look&Body&_& ->).
injection Args as<-.
destruct Here as(_&Ar);cbn in Ar;subst args;destruct En as(v2&A2&K2&_);injection A2 as<-.
rewrite K2 in Look;injection Look as<- <- <-.
pose proof(Yly6 _ _ _ _(C:code(set_locals ls(dec_clock s))=Yi)In Body)as Stop.
exact(done_frame z _ eq_refl(Yly7 z Stop)).
Qed.
Section Row.
Context {F:Type}(C:N).
Local Opaque exit_price YMs Ycq Yja.
Theorem split_launch base seed terminal b start0 root(x s:state 64 F):reached QG.entry_call start0 root x ->Ylxs start0 ->
Yb7 C root x YV terminal ->reached root x Ycg s ->mapped s ->has_heap s ->
List.Forall(YbV root x)base ->Yeh C root x(Ycq seed) ->
(forall en,reached Ycg s(Yh guestFn_frame_start)en ->Yl en=Yl s ->Qdan.pairs_ok(Yh guestFn_frame_start)en) ->
split_quote base seed terminal=Some b ->Yfx C s Ycg b.
Proof.
intros Top Once Dear Rs Ms Hs G R Pairs Qb.
pose proof(YHM root x base G)as E.
unfold split_quote in Qb;apply YiR in Qb as(one&rest& [= <-] &Qb& ->).
apply YlyB in Qb as(p1&p2&Q1&Q2& ->).
apply YiR in Q1 as(f&d&Qf&Qd& ->);apply YiR in Q2 as(l&w&Ql&Qw& ->).
change Ycg with(Seq start_call Yu8)in Rs|-*.
assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(More:forall n m,n<=m ->Yfx C s(Seq start_call Yu8)n ->Yfx C s(Seq start_call Yu8)m).
{ intros n m Le P r t k Ev Nt W;destruct(P r t k Ev Nt W)as(A&B);split;[lia|exact B]. }
destruct(classic(exists e,reached start_call s run_body e))as[(e&Yes)|No].
- apply(More(1+(f+d)));[lia|];refine(YluD C s start_call Yu8 f d Ms Hs _ _).
+assert(Gs:List.Forall(YbV start_call s) (pair_row::base)).
{ apply List.Forall_cons;[|exact(YluC _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst pair_row]in D.
assert(Fn:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros u r t k Hu Mu;exact(Qdvi.tight_pairs_work start_call s u Hu Mu(launch_pairs s Cs Pairs u Hu)r t k). }
pose proof(YHM _ _ _ Gs)as Es.
unfold Ylu6 in Qf;destruct(way_rows _ seed Ylu1)as[l1|]eqn:Q3;[|discriminate Qf].
pose proof(Ylu9 C start_call s _ Ylu1 Es seed l1(YluB C _ _ _ _ _ As R)Q3)as Rl.
exact(YluA C start_call s _ l1 start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
pose proof(YlyE s u e Cs Yes Ev)as Done.
assert(Au:reached root x Yu8 u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
assert(Gu:List.Forall(YbV Yu8 u)base)by exact(YluC _ _ _ _ _ Au G).
refine(YluA C Yu8 u _[(strlit "run_frames",Ylxu terminal)]Yu8 d(YHM _ _ _ Gu)_ Qd u(reached_root _ _)Mu Hu).
refine(YHV C Yu8 u[] (strlit "run_frames") (Ylxu terminal) (Yko2 _ _ _)_).
intros ps p rt D;assert(Fn:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae Me He.
exact(Ylxv C terminal start0 root x Once Top Dear en(Yn _ _ _ _ _ _ Au Ae)Me He(done_frame u en(tail_entry u en(proj1 Mu)Ae)Done)).
- apply(More(1+(l+w)));[lia|];refine(YluD C s start_call Yu8 l w Ms Hs _ _).
+assert(Gs:List.Forall(YbV start_call s) (Yly8::base)).
{ apply List.Forall_cons;[|exact(YluC _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst Yly8]in D.
assert(Fn:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "run_precompile"))=Some run_body)by(vm_compute;reflexivity).
rewrite D in Fn;cbn in Fn;injection Fn as ->.
intros u r t k Hu;exfalso;exact(No(ex_intro _ u Hu)). }
pose proof(YHM _ _ _ Gs)as Es.
unfold Yly9 in Ql;destruct(way_rows _ seed _)as[l1|]eqn:Q3;[|discriminate Ql].
pose proof(Ylu9 C start_call s _ _ Es seed l1(YluB C _ _ _ _ _ As R)Q3)as Rl.
exact(YluA C start_call s _ l1 start_call l Es Rl Ql s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x Yu8 u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(YluA C root x _ seed Yu8 w E R Qw u Au Mu Hu).
Qed.
Theorem split_row base seed terminal a b n root start0(x:state 64 F):reached QG.entry_call start0 root x ->Ylxs start0 ->
Yb7 C root x YV terminal ->panSem.code x=Yi ->
(forall p u q,reached root x q u ->List.In q(YeZ p QG.entry_call) \/p q=false) ->
List.Forall(YbV root x)base ->Yeh C root x(Ycq seed) ->
(forall p,reached root x preparation p ->Yb2 preparation p(Yh guestFn_state_restore)QWu.YLU) ->
(forall s en,reached root x Ycg s ->reached Ycg s(Yh guestFn_frame_start)en ->Yl en=Yl s ->
Qdan.pairs_ok(Yh guestFn_frame_start)en) ->
prep_quote base seed=Some a ->split_quote base seed terminal=Some b ->Ylu8 a b base seed=Some n ->
Yb7 C root x Ych n.
Proof.
intros Top Once Dear C0 Sel G R Undo Pairs Qa Qb Q.
pose proof(YHM root x base G)as E.
refine(Qdv4.deep_quote_ok Ylty _ _ _(Ycq seed)400%nat C root x(YWi root x[] (Yja base)E(List.Forall_nil _))E R _ Ych n Q).
intros p Mk s Rs Ms Hs;destruct Yltz as(S1&S2&N1&Y1);unfold Ylty in Mk.
destruct(prep_mark p)eqn:Mp.
- destruct(Sel prep_mark s p Rs)as[In|No];[|congruence].
rewrite S1 in In;destruct In as[<-|[]].
assert(Gs:List.Forall(YbV preparation s) (undo_row::base)).
{ apply List.Forall_cons;[|exact(YluC _ _ _ _ _ Rs G)].
intros ps q sh D;cbn[fst undo_row]in D.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-;exact(Undo s Rs). }
exact(YluA C preparation s _(Ylu2 seed)preparation a(YHM _ _ _ Gs) (fun f ps p sh n D Q=>YluB C _ _ _ _ _ Rs R f ps p sh n D(Ylu5 seed f n Q))Qa s(reached_root _ _)Ms Hs).
- destruct(Sel start_mark s p Rs)as[In|No];[|congruence].
rewrite S2 in In;destruct In as[<-|[]].
exact(split_launch base seed terminal b start0 root x s Top Once Dear Rs Ms Hs G R(fun en=>Pairs s en Rs)Qb).
Qed.
End Row.
End Qdz8.

Module Qdz9.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Import Qd3b Qb9x Qll Qci QaP QaK Q9K Qab QaG Qag QaO Qaq Qap QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel QDz QdZ Qpt QbQy QAA QaF Qac Qb6 QmE QMf.

Import QOe QjB Qpe QpO Qak Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qix QdND Qf0 Qcy QbP QfN Qzg Qdg Qet Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB QbC QbY QjF QBx Q21 Qq1 QBZ QdNE QdNH QeM QeO Qfm QiJ Qlh QdE4 QvD Qxc Qpj QlB QPW QN QT QJ Qck QU QQ QY QcO QkG QbW QXb Qat QaE Qai Qd3f Qaf Qaa QAQ QbD Qao Qde Qau QdNF Qcn Qik Qln QwU Qcf QjD Q9f Qm0 QaT Qax Qam Qa2 QaX Qcm QCP QdST QdUz QdV1 Q1U QbT QdVU QWu QdVV.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP Q0f Qam Qbe QfU QaX Qb0.
Import panProps.
Import words.
Import Qdz3 Qdz6 Qb0 Qam Qgk Qfp.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
 
Theorem YlyF rate terminal:
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx rate s YV terminal) ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Ylxs start/\
forall row fin sys,reached QG.entry_call start Ydv row ->evaluate(Ydv,row)=(None,fin) ->
reached Ydv row Yal sys ->Yb7 rate Yal sys YV terminal).
Proof.
intro Dear;refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _ Ylxt Dear))).
intros input ctxt s0 k(Facts&Once&Row);unfold Yf2 in Facts;cbv zeta in Facts|-*;destruct Facts as(M&_).
split;[exact Once|].
intros row fin sys Root Run Site a R Ma Ha.
pose proof(Yn _ _ _ _ _ _ Root Site)as Top.
destruct(Ylxq row fin a(YP _ _(proj1 M)_ _ Root)Run(Yn _ _ _ _ _ _ Site R))as(y&Y).
exact(Row a y(Yn _ _ _ _ _ _ Top R)Y Ma Ha).
Qed.
End Qdz9.

Module QdzA.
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

Import Qda5 QdcP Qdef QdMD.
Local Opaque evaluate Yi.
Definition YlyG:=(1%nat,(strlit "bn254_pairing_check",[top;top])).
Definition YlyH:=Eval vm_compute in Ykav Y0Y(zero_row::YlOA)YlyG.
Definition YlyI:=Yh guestFn_pre_alt_bn128_pairing_check.
Definition YlyJ t:=match record_body Y0Y t 400 YlyI[]with Some o=>rc o|None=>0 end.
Definition YlyK:=Eval vm_compute in YlyJ YlyH.
Print YlyK.
Eval vm_compute in YlyJ YlJd.
Eval vm_compute in YlyJ(zero_row::YlJd).
Lemma YlyL:list_eqb Ykaz(Ykav Y0Y(zero_row::YlOA)YlyG)YlyH=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlyM {F}:List.Forall(row_fine F)YlyH.
Proof.
rewrite<- (Ykb1 _ row_same _ _ YlyL).
exact(Ykb4 Y0Y _ YlyG YlJc(List.Forall_cons _(zero_row_fine F) (List.Forall_cons _(YlOF F)YlJf))).
Qed.
Theorem YlyN {F}:@Ycm F YI YlyI YlyK.
Proof. refine(YkcS Y0Y YlyH YlyI YlyK YlJc YlyM _). vm_cast_no_check(eq_refl true). Qed.
End QdzA.

Module QdzB.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc QdM8 Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import Qde0 QdZx Qddy Qda3.
Definition lean_rate:N:=32000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YDb root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YJ2 root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Import QJ6.
Definition YlyO:=least(known(Ydo nil)sharp_rows) (known(fst YlIp) (snd YlIp)).
Definition YlyP:=Eval vm_compute in tier lean_rate YlyO no_loops 100[] (Yh guestFn_pre_modexp).
Print YlyP.
Lemma YlyQ {F} root(start:state 64 F):
Yb7 lean_rate root start(Yh guestFn_pre_modexp)modexp_paid.
Proof.
refine(grown_paid root start YlyO _ _ _ _).
- apply least_holds;[exact(Ylj root start[] (List.Forall_nil _))|]. apply fine_rows;apply known_ok;exact(proj1(YlIq F))||exact(proj2(YlIq F)).
- vm_compute;reflexivity.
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
Import List.
Import QQ QJ Qfp QkL QmM Q6T QJ6 Qtl Qxn Qdel Q14 Qqt.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdYH QdYI QkU.
Definition YlyR:=known(setters|+ (strlit "htab_del",1255862677366)) [].
Definition YlyS:=YlDT(fun _ _ _=>None).
Definition YlyT:=Yl1 lean_rate YlyR YlyS[]200(List.firstn 4 tab_names) [(strlit "htab_grow",([top],0))].
Definition YlyU p:=awalk lean_rate YlyR YlyS[]YlyT 200[]p.
Definition YlyV:=Eval vm_compute in match YlyU journal_body with Some n=>n|None=>0 end.
Print YlyV.
Lemma YlyW:awalk lean_rate YlyR YlyS[]YlyT 200[]journal_body=Some YlyV.
Proof. vm_compute;reflexivity. Qed.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma YlyX:holds root start YlyR.
Proof.
apply fine_rows,known_ok;[|constructor].
refine(YmM _ _ _ _ _ _(YlG7 F)del_declared _).
exact(@restore_lookup_env F _ _ _ _ _ del_declared ltac:(vm_compute;reflexivity)).
Qed.
Lemma YlyY:YJ2 root start YlyS.
Proof. apply Ykbb,YlDU;intros l e q n Q;discriminate. Qed.
Lemma YlyZ:List.Forall(YdF lean_rate root start)YlyT.
Proof.
unfold YlyT;apply YlDo;[exact YlyX|exact YlyY|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque YlyT journal_body awalk YlyV YlyR YlyS.
Lemma Ylya s:reached root start journal_body s ->mapped s ->has_heap s ->YfJ lean_rate s journal_body YlyV.
Proof.
intros R M H;refine(YlDl lean_rate YlyR YlyS[]YlyT root start YlyX YlyY(List.Forall_nil _)YlyZ 200%nat journal_body[]YlyV s YlyW R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End QdzC.

Module QdzD.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QY Qxd Qds Qbw Qac Qay QaV QaZW Qbo QKg QaN Qdb QaB QaY QrM QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QaCw Qah QrR QbBQ Qab QbE.



Import QN QT Qc2 QJ Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMY Qfm Qoq Qlh QnU Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import QdMb QdVF QdUn QdUj Qfp Qgk QIV.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ6 Qtl QdYI QdzC.
Import Lia.
Local Opaque restore_pass YlyV.
Theorem Ylyb {F} root(start s:state 64 F):
reached root start YFB s ->mapped s ->has_heap s ->
Yfx lean_rate s YFB(restore_pass+4+(4+YlyV)*YDI s).
Proof.
intros At M Hp.
refine(paid_early_exit lean_rate root start journal_guard journal_body(fun st n=>n=YDI st)
YlyV restore_pass _ _ _(YDI s)s At M Hp eq_refl).
- apply YzW;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye6 F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x r t k R Map Heap E[->| ->]W.
+exact(proj1(Ylya root start x R Map Heap None t k E ltac:(discriminate)W eq_refl)).
+exfalso;exact(Yio journal_body eq_refl x t _ E).
- intros st n v res u _ Map ->Guard Nz Pos Run Nt.
assert(Positive:0<YDI st).
{ destruct(YapJ st v Guard Nz)as(snap&len&S&L&Less);unfold YDI,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(Yio journal_body eq_refl(dec_clock st)u _ Run).
+exists(YDI u);split;[exact(YapK(dec_clock st)u v Map Guard Nz Run)|reflexivity].
Qed.

Definition Ylyc:=restore_pass+4+(4+YlyV)*YbE.
Definition Ylyd:=Eval vm_compute in 1+(Ylyc+2).
Print Ylyd.
Theorem Ylye {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in
evaluate_decls before guestAst=Some initial ->mapped start ->
Yb7 lean_rate QG.entry_call start(Yh guestFn_state_restore)Ylyd.
Proof.
intros start Decl M.
change(Yb7 lean_rate QG.entry_call start(Seq YFB(panLang.Return(Const(n2w 0)))) (1+(Ylyc+2))).
apply paid_seq.
2:{ apply YzW;[vm_compute;reflexivity|].
intros x r t k _;refine(@Ye6 F _ restore_lookup_env _ _ _ x r t k);vm_compute;reflexivity. }
intros s At Ms Hs;destruct(Yebb before initial Decl)as(Count&Cap).
destruct(YebW start(proj1 M)Count)with(p:=YFB)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfJ0 start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfIs start u(proj1 M)R).
- exact At.

- intros r t k E G W;destruct(Ylyb _ _ _ At Ms Hs r t k E G W)as[B H].
split;[|exact H]. eapply N.le_trans;[exact B|]. unfold Ylyc;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l;exact(remaining_capacity s n C Le).
Qed.
End QdzD.

Module QdzE.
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
Import List.
Import QQ QJ Qfp QkL QmM Q6T QJ6 Qtl Qxn Qdel Q14 Qqt.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdYH QdYI QkU QdzC QdLm.
Definition Ylyf:=Eval vm_compute in match YlyU warm_body with Some n=>n|None=>0 end.
Definition key_fee:=Eval vm_compute in match YlyU YkYZ with Some n=>n|None=>0 end.
Print Ylyf.
Print key_fee.


Local Opaque YlyT awalk YlyR YlyS.
End QdzE.

Module QdzF.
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
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QvA QaP Qbl QdL7 QdL8 QdLl Q4v QaT Qck QsD QdLm.
Open Scope N_scope.
 
Import Q5E QduQ QduR QduS.

Import QduW QdzE QJ6 Qfp.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).




End Loops.
End QdzF.

Module QdzG.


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
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QduI Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS QUS QdNX Q1N QdRG QdSE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdSF QdWu.

Import QdWw QdX1 QdX0 QLC QdX4 QdX5 Qgk QdOR QXQ QsZ.

Import QdX6 QdXG QdXH QBx Qdmg QdXK QY4 QdSM Q4f QdXN QdXO QBZ QCP QNI QdXP QdmG QduJ Qde7 QdvD.

Import QdcR QduK QduO QdeM QduP Qdz5 Qb0.

 
Definition Ylyg:=Eval vm_compute in QdlI.YleZ.
Theorem tx_frame_seed:YjF YGy YFf ->YL7 ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall row fin sys,reached QG.entry_call start Ydv row ->
evaluate(Ydv,row)=(None,fin) ->reached Ydv row Yal sys ->(Yb7 Ywm Yal sys(Yh guestFn_run_frames)joint_frames_total/\
Qdz6.Ylxs start/\Yb7 Ywm Yal sys QaX.YV Ylyg)) /\
Yb7 Ywm QG.entry_call start(Yh guestFn_set_delegation)QdvS.YltO).
Proof.
intros A C;refine(YbZ _ _ _(YaA _ _(YaA _ _(joint_frames_hold Qddx.YlS2 A C)(Qdz9.YlyF _ _(QdlI.Ylef QEi.YL2(QCP.Yklv(QBZ.YklK QaX.YV _ _ A)C))))(QdvS.YltQ(Yklw(YklK(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k((R&Once&Dear) &D);split.
- intros row fin sys Root Run Site;exact(conj(R row fin sys Root Run Site)(conj Once(Dear row fin sys Root Run Site))).
- intros y At My Hy;refine(YME QdvD.auth_byte Ywm y _ _ _ _ My Hy(D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.

Import QduW Qduq Qdus Qdut Qdmh QdWg Qdmi QdvY Qduy Qdv1.
 
Definition way_price loops c l p:=exit_price(YMs loops c)c(Ycq l)p.
Fixpoint way_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>
match FLOOKUP Yi f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price YMs Ycq.
Theorem way_table_ok loops c names:YiY root start c ->Y9N root start loops ->forall l m,Yeh C root start(Ycq l) ->
way_table loops c l names=Some m ->Yeh C root start(Ycq m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[way_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YHV C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlOf _ c(Ycq l)C root start(YWi root start loops c E L)E R p n W).
Qed.
End Table.


Definition sign_tx:list(mlstring*N):=(strlit "pre_alt_bn128_pairing_check",QdzA.YlyK)::((strlit "state_restore",QdYI.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Ykms)::YlsO).

Lemma Ylyh:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "pre_modexp"))=Some(Yh guestFn_pre_modexp).
Proof. rewrite QJ6.decl_modexp;reflexivity. Qed.

Lemma Ylyi:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "state_restore"))=Some(Yh guestFn_state_restore).
Proof. vm_compute;reflexivity. Qed.
Definition pre_seed:list(mlstring*N):=(strlit "state_restore",QdzD.Ylyd)::((strlit "pre_modexp",QJ6.modexp_paid)::(strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",QdvS.YltO)]).
Import QcI Qdv4 QdvZ.

Definition tail_tx:=(strlit "state_restore",QWu.YLU)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (Yja tail_tx) []Yjk with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (Yja tail_tx) []Yjk=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Import Qdvb Qdvj Qdan QdZw Qdk Qb7 Qfc.
Definition early_rows:=Eval vm_compute in match way_table[] (Yja sign_tx)pre_seed[strlit "depth0_prepare"]with Some l=>l|None=>[]end.
Lemma early_checked:way_table[] (Yja sign_tx)pre_seed[strlit "depth0_prepare"]=Some early_rows.
Proof. vm_cast_no_check(eq_refl(Some early_rows)). Qed.
Definition prep_fee:=Eval vm_compute in match prep_quote sign_tx early_rows with Some n=>n|None=>0 end.
Lemma prep_checked:prep_quote sign_tx early_rows=Some prep_fee.
Proof. vm_cast_no_check(eq_refl(Some prep_fee)). Qed.
Definition launch_fee:=Eval vm_compute in match Qdz8.split_quote sign_tx early_rows Ylyg with Some n=>n|None=>0 end.
Lemma launch_checked:Qdz8.split_quote sign_tx early_rows Ylyg=Some launch_fee.
Proof. vm_cast_no_check(eq_refl(Some launch_fee)). Qed.
Definition message_fee:=Eval vm_compute in match Ylu8 prep_fee launch_fee sign_tx early_rows with Some n=>n|None=>0 end.
Lemma message_checked:Ylu8 prep_fee launch_fee sign_tx early_rows=Some message_fee.
Proof. vm_cast_no_check(eq_refl(Some message_fee)). Qed.
Definition depth_rows:list(mlstring*N):=(strlit "process_message",message_fee)::early_rows.
Print prep_fee. Print launch_fee. Print message_fee.

Lemma tail_position:Qdvk.stop_at 6%nat creation_body=Yjk.
Proof. reflexivity. Qed.
Definition creation_quote:=Qdvk.prefix_quote 10%nat tail_fee(YMs[] (Yja sign_tx)) (Yja sign_tx) (Ycq depth_rows)6%nat.
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (Yja sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (Yja sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Print tail_fee.
Print creation_fee.
Import QdzF Qdv4.
Definition live_mark(p:prog 64):=if warm_mark p then true else if YkYU p then true else YkYn p.
Definition live_fee(p:prog 64):=if warm_mark p then Qduq.warm_price
else if YkYU p then Qduq.slots_price
else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee(YMs tx_loops(Yja sign_tx)) (Yja sign_tx) (Ycq pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yja sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YUA(row_price[] (Yja sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YI YbfH+(YlEM+0)+exit_fee).
Import Qdv6 Qdv8 Qdv9 Qdvn.
Definition small_entry:=Eval vm_compute in 1+(YI YbN+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+YlEN.
Import Qdvu Qdvs.
Definition small_quote:=Qdvu.surcharge Ywm small_entry pre_plain(Yja sign_tx) (Ycq pre_rows).
Import Qdvv QdMf QdLo Qav.
Definition first_op:=Qc1.fresh_tx_call.
Definition later_op:=Yde false.
Definition first_quote:=row_price[] (Yja sign_tx) []first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YUA first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:YUA(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition credit_rate:=Eval vm_compute in 35360000000000-both_bytes.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Print small_flat.
Print first_cost. Print later_cost. Print credit_rate. Print both_bytes.
Eval vm_compute in((first_cost+later_cost+21999)/22000).
Eval vm_compute in(N.leb Ywm credit_rate).
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Qdvu.surcharge Yja YqS message_rows row_table way_table exit_price row_price row_quote YMs YeZ tx_loops copy_price warm_price slots_price Ykni Yknj del_paid_price deep_quote.
Theorem both_local:YluI QG.entry_call start ->(forall x,reached QG.entry_call start Yal x ->Y8 x) ->List.Forall(YbV QG.entry_call start)YqS ->Yb7 Ywm QG.entry_call start(Yh guestFn_set_delegation)QdvS.YltO ->
row_counts start ->Y9N QG.entry_call start tx_loops ->Yb2 QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->
Yb2 QG.entry_call start(Yh guestFn_state_restore)QdYI.capped_restore_price ->
Yb7 Ywm QG.entry_call start(Yh guestFn_state_restore)QdzD.Ylyd ->
(forall u,reached QG.entry_call start Yjk u ->Yb2 Yjk u(Yh guestFn_state_restore)QWu.YLU) ->
(forall sys s,reached QG.entry_call start Yal sys ->reached Yal sys merge_program s ->Qc9.YbL s merge_program Ykms) ->

Yb7 Ywm QG.entry_call start YkYq del_paid_price ->
forall x,reached QG.entry_call start Yal x ->mapped x ->has_heap x ->cheap_destroys Yal x ->(Yb7 Ywm Yal x(Yh guestFn_run_frames)joint_frames_total/\
Qdz6.Ylxs start/\Yb7 Ywm Yal x QaX.YV Ylyg) ->
(forall p,reached Yal x QaL.preparation p ->Yb2 QaL.preparation p(Yh guestFn_state_restore)QWu.YLU) ->
(forall s en,reached Yal x Ycg s ->reached Ycg s(Yh guestFn_frame_start)en ->Yl en=Yl s ->
Qdan.pairs_ok(Yh guestFn_frame_start)en) ->
forall d,Yb7 Ywm Yal x YcSl(low_builder+low_both*d) ->
Yb2 Yal x merge_program(YlEM+YlEN*d) ->
Yfx credit_rate x Yal(small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Restore Quick Merge Sweep x Rx Mx Hx Destroy(Frames&Once&Closing)PrepUndo Pairs d Builder Cheap.
assert(Gl:List.Forall(YbV Yal x)sign_tx).
{ apply List.Forall_cons;[refine(QdNX.put_given _ _ _ _ _ _(Yfi _ _ _ _ QdzA.YlyN));vm_compute;reflexivity|].
apply List.Forall_cons;[refine(QdNX.put_given _ _ _ _ _ _(Yknv _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ Yknr(Yknv _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ Ykns _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(YlsA _ _ _ M Rx);apply YlgL;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(Yknw _ _ _ _ Rx a). }
pose proof(YHM Yal x sign_tx Gl)as E.
assert(Seed:Yeh Ywm Yal x(Ycq pre_seed))by exact(Yko1 _ _ _ _ _ _ _ Ylyi(YlA _ _ _ _ _ _ _ Rx Restore) (Yko1 _ _ _ _ _ _ _ Ylyh(QdzB.YlyQ Yal x) (Yko1 _ _ _ _ _ _ _ Yl01 Frames(Yko1 _ _ _[]_ _ _ Yfvp(YlA _ _ _ _ _ _ _ Rx Rows) (Yko2 _ _ _))))).
pose proof(way_table_ok Ywm Yal x[] (Yja sign_tx)_ E(List.Forall_nil _)pre_seed early_rows Seed early_checked)as Early.
assert(Depth:Yeh Ywm Yal x(Ycq depth_rows)).
{ refine(YHV Ywm Yal x early_rows(strlit "process_message")message_fee Early _).
intros ps p rt Q;assert(Fn:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yh guestFn_process_message,One)))by(vm_compute;reflexivity).
rewrite Fn in Q;injection Q as<- <- <-.
refine(Qdz8.split_row Ywm sign_tx early_rows Ylyg prep_fee launch_fee message_fee Yal start x Rx Once Closing(YP _ _(proj1 M)_ _ Rx)_ Gl Early PrepUndo Pairs prep_checked launch_checked message_checked).
intros mk u q Rq;destruct(mk q)eqn:Mk;[left|right;reflexivity].
exact(Yc5 _ _ _ _ _(proj1 M) (Yn _ _ _ _ _ _ Rx Rq)Mk). }
assert(Tail:Yb7 Ywm Yal x Yjk tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(YbV Yjk u)tail_tx).
{ apply List.Forall_cons.
- refine(QdNX.put_given _ _ _ _ _ _(Quick u(Yn _ _ _ _ _ _ Rx Hit)));vm_compute;reflexivity.
- refine(List.Forall_impl _ _ Gl);intros a;exact(Yknw _ _ _ _ Hit a). }
pose proof(YHM _ _ _ Special)as ET.
exact(YlOf _ _ _ Ywm Yjk u(YWi _ _[]_ ET(List.Forall_nil _))ET(Yko2 _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Yeh Ywm Yal x(Ycq create_rows)).
{ refine(YHV _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as<- <- <-.
refine(Qdvk.prefix_ok 10%nat tail_fee _ _ _ Ywm Yal x
(YWi _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok Ywm Yal x[] (Yja sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Yb7 Ywm Yal x p(live_fee p)).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yknp as(_&R2&R3&_);destruct Yknq as(_&_&_&S4&S5&_).
pose proof(YHM QG.entry_call start YqS G)as Orig.
assert(Empty:Y9N QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc5 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(QdvC.YlsU Ywm start Loops s Rs). }
destruct(YkYU p)eqn:Sl.
{ pose proof(Yc5 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(QdvC.YlsV Ywm start Loops s Rs). }
pose proof(Yc5 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite Yl2z in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Yb7 Ywm Yal x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ycq pre_rows)400%nat Ywm Yal x(YWi Yal x tx_loops(Yja sign_tx)E(Yknz _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Yb7 Ywm Yal x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Yb7 Ywm Yal x short_exit exit_fee).
{ exact(Ykid Ywm Yal x[] (Yja sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Yko2 _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Yb7 Ywm Yal x YlEB(small_exit+YlEN*d)).
{ eapply YkgP;[refine(paid_seq _ _ _ YbfH short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(YlEM+YlEN*d)0).
+intros ps body rt H;pose proof Ykns as D;rewrite H in D;injection D as ->.
exact(YzW Ywm Yal x merge_program(YlEM+YlEN*d)ltac:(vm_compute;reflexivity)Cheap).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold small_exit,YbfH;lia. }
eapply YkgP;[refine(paid_seq _ _ _ YbN YlEB _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+intros ps body rt H;pose proof Yknt as D;rewrite H in D;injection D as ->;exact Builder.
+vm_compute;reflexivity.
+intros;discriminate.
- change small_entry with(1+(YI YbN+(low_builder+0)+small_exit)).
unfold YbN,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Yb7 c Yal x first_op first_cost).
{ intro c;exact(Ykid c Yal x[] (Yja sign_tx) []first_op first_cost E(List.Forall_nil _) (Yko2 _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:YluI Yal x).
{ intros pp uu h rr;exact(Hot pp uu h(Yn _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(Qdvu.surcharge_ok Ywm small_entry pre_plain(Yja sign_tx) (Ycq pre_rows)Yal x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:Yb7 credit_rate Yal x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(YME Ywm credit_rate z later_op _ ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Mz Hz(Later z Rz Mz Hz)). }
pose proof(YluO credit_rate Yal x first_op later_op first_cost(later_cost+both_bytes*d)first_cost
(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.

Import QdXP.
Definition both_rate:=credit_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price[] (Yja YqS)both_iteration_rows Ydv with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:YUA(row_price[] (Yja YqS)both_iteration_rows Ydv)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(YbV QG.entry_call start)YqS ->Yb7 both_rate QG.entry_call start Yal small_flat ->
Yb7 both_rate QG.entry_call start Ydv both_iteration_flat.
Proof.
intros G P;refine(Ykid both_rate QG.entry_call start[] (Yja YqS)both_iteration_rows Ydv both_iteration_flat(YHM _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(Yko1 _ _ _ _ _ _ _ Yknu P(Yko1 _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(Yko2 _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(YME decode_rate both_rate _ _ _ _ _ Ms Hs(QdSM.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.

Print both_iteration_flat.


Print both_iteration_flat.
End QdzG.

Module QdzH.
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
 
Import Qld Qae.

Import Qb5 QaB Qdw9 QaS QdMf Qdvy Qdwo Qdwp QddA Qdd4.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop,
(forall s,YlR4 start s ->I s 400000000) /\
(forall s t fuel,YlR4 start s ->I s fuel ->
reached QG.entry_call start Ydv(dec_clock s) ->
evaluate(Ydv,dec_clock s)=(None,t) ->
2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*8279+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
Yb7 C QG.entry_call start Ydv flat ->
(forall s u,reached QG.entry_call start Ydv s ->mapped s ->has_heap s ->
u<=16777216 ->debit s u ->Yfx C s Ydv(fixed+rate*u)) ->
live_debits start debit ->Yb7 C QG.entry_call start Yek(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(YlvT C QG.entry_call start tx_guard Ydv
(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))
with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap);
[|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Ydv(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YEd Ydv eq_refl _ _ Step).
- pose proof(YlRD _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YI(While tx_guard Ydv))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YI(While tx_guard Ydv))with 4 in X.
destruct(YluU input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8279).
{ unfold heap_rank,row_bytes;rewrite(Ykgh s hp Ph);change(w2n Yz)with 2952790016.
transitivity((2952790016-2717909712)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End QdzH.

Module QdzI.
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
 
Import Qld Qae.

Import Qb5 QaB Qdw9 QaS QdMf Qdvy Qdwp QddA Qdd4 QdzH QeM QeO Qfm Qau Qde Qcn.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>
forall s t,reached QG.entry_call(set_clock k s0)Ydv s ->
evaluate(Ydv,s)=(None,t) ->mapped s ->has_heap s ->Yfx C s Ydv b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:
covered_starts(fun _ _ s0 k=>Yb7 C QG.entry_call(set_clock k s0)Ydv flat) ->
normal_rows C fixed ->
covered_starts(fun _ _ s0 k=>Yb7 C QG.entry_call(set_clock k s0)Yek(4+calm_price flat fixed)).
Proof.
intros A B;refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qau.Yae _ _ _ D)as Base.
destruct(YgW(set_clock k s0)M Base(YgY _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(Ydv,s)=(None,t))
D M Base U P Flat _ _).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End QdzI.

Module QdzJ.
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
Import QdMf Qdvx QF7 Qdvy Qfp Qgk QdSM.
Lemma discounted C D a b ov p q r i j k:
D<=C ->q+400<=p ->
i+D*q<=a+D*p ->j+C*r<=b+C*q ->k=ov+i+j ->
k+C*r<=ov+a+b-(C-D)*400+C*p.
Proof. intros CD Grow I J Eq;pose proof(N.mul_le_mono_l _ _(C-D)Grow);nia. Qed.

 
Definition row_fee C b:=Yahd+transaction_paid+b-(C-decode_rate)*400.
Lemma row_paid {F} (start st u:state 64 F)C b:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Ydv st ->evaluate(Ydv,st)=(None,u) ->
has_heap st ->decode_rate<=C ->Yb7 C Ydv st Yal b ->
Yfx C st Ydv(row_fee C b).
Proof.
intros M B U P At Run Hs CD Pay r t k E Nt W.
rewrite Run in E;injection E as<- <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ykge start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yo st h)in Ph.
destruct(Yahe st u k(proj1 Ms)Run W)as
(decode&dend&entry&z&tx&rv&d&j&Dec&Dw&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&Jw&To&Sum).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yy snd]in G1,G2,G3.
assert(Pd:YaL decode h fp sp)by(unfold YaL;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Ycrf decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)
as(h1& (H1&_) & (_&Top&_) &Grow1&_).
assert(Hd:has_heap decode)by(unfold has_heap;rewrite G1;exact Hs).
destruct(QdSM.transaction_ok _ _ decode(reached_root _ _)Md Hd _ _ _ Dec ltac:(discriminate)Dw)as(X&Y).
assert(He:has_heap entry)by(unfold has_heap;rewrite G2;exact(Y eq_refl)).
destruct(Pay entry To(path_mapped _ _ _ _ Ms To)He _ _ _ Tx ltac:(discriminate)Jw)as(A&Z).
split;[|intros _;unfold has_heap;rewrite G3;exact(Z eq_refl)].
cbn[owed resumes]in X,A|-*.
unfold room in X,A|-*;rewrite G1 in X;rewrite G2 in A;rewrite G3.
apply(discounted C decode_rate transaction_paid b Yahd(room st)(room dend)(room z)d j k CD);[|exact X|exact A|exact Sum].
change(w2n h1<=w2n Yz)in Top.
rewrite(YDg st h Ph ltac:(lia)),(YDg dend h1 H1 Top);lia.
Qed.
Print decode_rate.
End QdzJ.

Module QdzK.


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
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QduI Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS QUS QdNX Q1N QdRG QdSE QdSF QdWu QdWw QdX1 QdX0 QLC QdX4 QdX5 Qgk QdOR QXQ QsZ QdX6 QdXG QdXH QBx Qdmg QdXK QY4 QdSM Q4f QdXN QdXO QBZ QCP QNI QdmG QduJ Qde7 QduK QduO QdeM QduP QduW Qduq Qdus Qdut Qdmh QdWg Qdmi QdvY Qduy Qdv1 QdzF Qdv4 Qdv6 Qdv8 Qdv9 Qdvn QdXP QdzG QdzI Qdvs Qdvz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qde Qcn QdLo QeO.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.



Definition row_fee:=Eval vm_compute in QdzJ.row_fee both_rate small_flat.
Print row_fee.
Theorem warm_tx_paid(Scan:Qdn4.Ylgc):YjF YGy YFf ->YL7 ->normal_rows both_rate row_fee.
Proof.
intros G Bl;
assert(D:Ykne)by(refine(YbZ _ _ _(Yknb Yc3 YfK));intros input ctxt s0 k H u R _;exact(H u R)).

refine(YbZ _ _ _(YaA _ _(YaA _ _(YaA _ _(YaA _ _ Yhr Yc3)Ylrp) (Ylro Yc3 YfK))(YaA _ _(YkmE G Bl)(YaA _ _(YaA _ _ covered_row_counts Qduh.YlrI)(YaA _ _(YaA _ _ covered_receipt(YaA _ _ QdYI.state_restore_covered(YaA _ _ QdvZ.Yltc(YaA _ _ Qdyo.YlxV Qdyq.YlxY))))(YaA _ _(transaction_merge_work Yc3 YfK)(YaA _ _(low_heap_at Scan Yc3 YfK Ywm ltac:(vm_compute;discriminate))(YaA _ _(YaA _ _(YlEP Yc3 YfK)D)(YaA _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k((((Setup&Facts) &Destroy) &Log) & (L&_) & (Counts&WarmLoops) & (Receipt&Undo&Quick&Rollback&PairInputs) &Merge&Bld& (Mrg&Dels) & (Frames&Rows) &Sweep).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
unfold start_setup in Setup;pose proof(Yae _ _ _ Setup)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros row fin Site Run Map Heap.
assert(InnerL:List.Forall(YbV Ydv row)YqS).
{ refine(List.Forall_impl _ _ L);intros a;exact(Yknw _ _ _ _ Site a). }
assert(Pay:Yb7 both_rate Ydv row Yal small_flat).
{ intros x Seen Mx Hx;pose proof(Yn _ _ _ _ _ _ Site Seen)as Rx;refine(YlsT credit_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M(YluJ _ M B U P) (fun x R=>YkYz _ x 0 M B U P(N.le_0_l _)R)L Rows Counts(tx_loops_ok _ M WarmLoops Counts Dels L Log)Receipt Undo(QdzD.Ylye _ _ k Setup M)Quick Merge Sweep x Rx Mx Hx(Destroy x Rx) (Frames row fin x Site Run Seen) (fun p R=>Rollback x p Rx R) (fun s en R=>PairInputs x s en Rx R)d(Bld x Rx d _ _)_).
- intros z Rz;exact(Acc(Yhw 1 z)(Yos 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(Yhw 1 z)(Yos 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j). }
exact(QdzJ.row_paid _ row fin both_rate small_flat M B U P Site Run Heap ltac:(vm_compute;discriminate)Pay).
Qed.
End QdzK.

Module QdzL.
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
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base.
Import words alignment.
Import alist.
Import asm.

Import finite_map alist.
Import Ast HostMemory.
Import option.
Import ffi.
Import QdRT QdNa Qrm Qb5 QaB Qb0 Qbk QaT Qax QcU Qeq QcY Qdx QcG Qab Qaa QG QN QT QJ Qaf QQ QaS Qai QbH Qiz QOG Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdw8 Qdw QcHF QgW QaM Qdw9.

Theorem Ylyj input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
~Qdwt.Ylva start ->reached QG.entry_call start Yek s ->YaJ 2749148992(globals s).
Proof.
intros D start M U P Large At;pose proof(proj1 M)as C.
destruct hit_checks as(T&I&O&Closed&Check&X&Off).
destruct(Yfm _ _ _ T _ _ _ _ C I O At)as(q&b&Mark&R&Path).
pose proof(Yc5 YIh _ _ _ _ C R Mark)as Z;rewrite Yl0m in Z;destruct Z as[<-|[]].
pose proof(YP _ _ C _ _ R)as Cb.
refine(Yo9 YluS YaV b s Yek 2749148992 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaT _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(Yj2,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;
destruct(YZy b _ YkN Cb Run)as(ls&rv&fin&Done&Eq&Reach&_)end.
assert(Root:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction) (set_locals ls(dec_clock b))).
2:{ destruct(Qdwt.journal_floor input ctxt s0 k _ 0 D Root(N.le_0_l _)U P b R)as[_[Small|Big]];[contradiction|exact Big]. }
eapply Yn;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End QdzL.

Module QdzM.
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
 
Import Qld Qae.

Import Qb5 QaB Qdw9 QaS QdMf Qdvy Qdwo Qdwp QddA Qdd4 QdzL.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop,
(forall s,YlR4 start s ->I s 400000000) /\
(forall s t fuel,YlR4 start s ->I s fuel ->
reached QG.entry_call start Ydv(dec_clock s) ->
evaluate(Ydv,dec_clock s)=(None,t) ->
2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*7178+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
Yb7 C QG.entry_call start Ydv flat ->
(forall s u,reached QG.entry_call start Ydv s ->mapped s ->has_heap s ->
u<=16777216 ->debit s u ->Yfx C s Ydv(fixed+rate*u)) ->
live_debits start debit -> ~Qdwt.Ylva start ->Yb7 C QG.entry_call start Yek(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)Large s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(YlvT C QG.entry_call start tx_guard Ydv
(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))
with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap);
[|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Ydv(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YEd Ydv eq_refl _ _ Step).
- pose proof(YlRD _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YI(While tx_guard Ydv))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YI(While tx_guard Ydv))with 4 in X.
destruct(Ylyj input ctxt s0 k s D Ms U P Large At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=7178).
{ unfold heap_rank,row_bytes;rewrite(Ykgh s hp Ph);change(w2n Yz)with 2952790016.
transitivity((2952790016-2749148992)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End QdzM.

Module QdzN.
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
 
Import Qld Qae.

Import Qb5 QaB Qdw9 QaS QdMf Qdvy Qdwp QddA Qdd4 QdzM QeM QeO Qfm Qau Qde Qcn.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>
forall s t,reached QG.entry_call(set_clock k s0)Ydv s ->
evaluate(Ydv,s)=(None,t) ->mapped s ->has_heap s ->Yfx C s Ydv b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:
covered_starts(fun _ _ s0 k=>Yb7 C QG.entry_call(set_clock k s0)Ydv flat) ->
normal_rows C fixed ->
covered_starts(fun _ _ s0 k=> ~Qdwt.Ylva(set_clock k s0) ->Yb7 C QG.entry_call(set_clock k s0)Yek(4+calm_price flat fixed)).
Proof.
intros A B;refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small)Large.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qau.Yae _ _ _ D)as Base.
destruct(YgW(set_clock k s0)M Base(YgY _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(Ydv,s)=(None,t))
D M Base U P Flat _ _ Large).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End QdzN.

Module QdzO.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr QJ QU QpD QxH.
Import Ast.

Import QdNn QdwV QOZ.

Local Opaque Yi evaluate source_work.
Import QkL Qpw QdxA QcV.
Open Scope hol_string_scope.
Definition boxes:=take[] (fast_leaves,[]) (Row 21 "htr_pcontainer" [top;(0,19);top]).
Lemma Ylyk F:good F boxes.
Proof. apply take_good;[constructor|split;[apply fast_sound|constructor]]. Qed.
Eval vm_compute in snd boxes.
Definition Ylyl(p:prog 64):option N:=match p with
|panLang.Call _ f _=>if bool_decide(f=strlit "htr_pcontainer")then
option_map rc(plan_price[]boxes 1 p[])else None
|_=>None end.
Lemma Ylym {F} p n:Ylyl p=Some n->@Ycm F YI p n.
Proof.
destruct p;try discriminate;unfold Ylyl.
destruct(bool_decide _);[|discriminate].
destruct(plan_price _ _ _ _ _)as[quote_result|]eqn:B;[|discriminate].
intros[= <-]s r t k M E Nt W.
destruct(Ylyk F)as[Env All].
exact(proj1(price_sound _ _ 1 F(known_ok F(fst boxes) (snd boxes)Env All)
(any_loop_ok F[] (List.Forall_nil _) (fst boxes)Env)_ s[]quote_result M(knows_none F s)B r t k E Nt W)).
Qed.
End QdzO.

Module QdzP.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr QJ QU QpD QxH.
Import Ast.

Import QcV QdxB QdxC QdNn QdxA QdwV QOZ.

Local Opaque Yi evaluate source_work.
Import QdxD.
Import lemmas.
Import QdxE QdzO.
Definition sites p:=match Ylyl p with Some n=>Some n|None=>Ylvx list_fee p end.
Lemma Ylyn {F} p n:sites p=Some n->@Ycm F YI p n.
Proof.
unfold sites;destruct(Ylyl p)eqn:B.
- intros[= <-];exact(Ylym _ _ B).
- exact(Ylvy list_fee(@list_work)p n).
Qed.
Definition total_requests:=Eval vm_compute in match call_site_quote sites(YaX fast_leaves)QdNo.requests with Some n=>n|None=>0 end.
Print total_requests.
Lemma requests_work {F}:@Ycm F YI QdNo.requests total_requests.
Proof. refine(Yaak sites Ylyn _ fast_sound _ _ _);vm_compute;reflexivity. Qed.
End QdzP.

Module QdzQ.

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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qgq QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqG.


Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.

Import QdLK QJ Qaa Qav Qae QeS Qgk Qfp QdNc QdSH Qcz QdqW QdqR Qdqa Qdqb QdqF QdxA QdxF Qlh Qau Qaj.
 
Import QdxG QdxH Qdxs Qvx QdzO QdzP.
Definition thin_payload_fee:N:=Eval vm_compute in match region_quote Ylyl thin_loop_fee(YaX fast_leaves)payload with Some n=>n|None=>0 end.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",QdzP.total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Definition thin_merkle:N:=Eval vm_compute in match YdJ(YaX thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Print thin_merkle.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:forall u,reached QG.entry_call start YlmI u ->Qdx5.funded start.
Lemma tx_loop_reached:Yb2 QG.entry_call start YlmI Qdx5.fee.
Proof. intros u r t k At;exact(Qdx5.Ylvn start Ms Base(Fund u At)u r t k At). Qed.
Lemma payload_reached:Yb2 QG.entry_call start payload thin_payload_fee.
Proof.
refine(Y5W Ylyl thin_loop_fee _(reached QG.entry_call start) (fun _=>true)_(leaves_reached _ start)_ _ _ _ _).
- intros;eapply reached_child;eassumption.
- generalize payload;fix IH 1;intro p;destruct p;cbn[region_checks];
destruct(Ylyl _)eqn:E;try solve[apply Yfi;eapply Ylym;exact E|exact I|apply IH|split;apply IH].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
- repeat split;intros price P.
+assert(E:price=Qdx5.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
+apply Yfi;change(leaf_loop_fee(Ykqj YlmJ) (loop_part YlmJ)=Some price)in P.
exact(root_loop(Ykqj(site Ykqi payload))_(Ykqk(site Ykqi payload))_ price YkqX(proj2(proj2(proj2 Ykql)))P).
- vm_compute;reflexivity.
Qed.
Lemma thin_env:YiY QG.entry_call start(YaX thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaX,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct Ykr6 as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Yfi,QdzP.requests_work. }

apply Yfi;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Theorem path_merkle_phase:forall input ctxt s0 k,
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
Yb2 QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(Qau.Yae _ _ _ D)as B.
refine(YNN _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B(fun u=>Ylwa input ctxt s0 k u D))_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
End QdzQ.

Module QdzR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfg QaX3 QaO4 Qhf Qbk Qa9 Qf2 Qaa QJ Qaf Qao Qax QaT QG Qfz QaP QcD Qag QT QN QU QcX Qbl Qp4 QY QcS Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY QaYz.
Lemma route_after_seq {F} p q ds(s h:state 64 F)target:
follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->
exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b&u&D&E&Rest)Diff;injection D as<-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds(s h:state 64 F)target:
follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->
exists v,eval s e=Some v/\follows_route ds p(set_var k v s)target h.
Proof. intros(b&u&D&E&Rest);injection D as<-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:
code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->follows_route YcyJ Yem s YxJ h ->
Ycpw h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold Ycq1,YcyJ in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(Yg0 _ _ _ Read)as(w& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(Yg0 _ _ _ ReadN)as(w& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in*end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid&Scan&Suffix).
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Ycpz entry mid arr n Cap T Nn I Scan)as(Pos&Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last&End& [_ Eq]);rewrite evaluate_eqn in End;injection End as<-;subst h.
pose proof(Yf5 _(@Yg5 F)Y3h eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybk(strlit "si")Y3h eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import SourceSemantics.
Import QaX2 Qdm QcE Qan Qad Qae QeU Qgz QgJ QaX4 Qaj Qha.

Import GasLimit.
End QdzR.

Module QdzS.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfg QaX3 QaO4 Qhf Qbk Qa9 Qf2 Qaa QJ Qaf Qao Qax QaT QG Qfz QaP QcD Qag QT QN QU QcX Qbl Qp4 QY QcS Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY QaYz.
Import SourceSemantics.
Import asm.
Import QaX2 QdzR Qck QaIk QaIn QdY Qaa QQ.
Import extra.
Definition Ylyo:=Seq Y3h(Seq panLang.Skip YxJ).
Definition Ylyp:=[seq_second;declaration_tail;declaration_tail;declaration_tail].
Definition Ylyq(p:prog 64):bool:=match p with
|While(Cmp Less _(Var Local k)) (Seq(If _(Raise _ _)_)_) =>bool_decide(k=strlit "ntx")
|_=>false end.
Definition Ylyr(p:prog 64):=match p with Seq a _=>Ylyq a|_=>false end.
Lemma parents:
unique_route Ylyp Ylyr Yem Ylyo/\
YeZ(YiZ Ylyq)QG.entry_call=[Ylyo;Y3h] /\
forallb(YqF Ylyq(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition count {F} n(s:state 64 F):=Ya s(strlit "ntx")(n2w n) /\exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma next_count {F} (s t:state 64 F)n j w r:
n<=2^32 ->j<=n ->Ya s(strlit "ntx")(n2w n)->Ya s(strlit "i")(n2w j)->
eval s Ycpt=Some(ValWord w)->w<>n2w 0 ->
evaluate(Ycpv,dec_clock s)=(r,t)->(r=None \/r=Some panSem.Continue)->
j<n/\Ya t(strlit "ntx")(n2w n) /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Cap Le Ns Is G V E Active.
split;[exact(Yc7p s "ntx" j n w Le Cap Is Ns G V)|].
pose proof(YhS(strlit "i")Ycpv 1 eq_refl(dec_clock s)(n2w j)Is)as Inc.
pose proof(YhS(strlit "ntx")Ycpv 0 eq_refl(dec_clock s)(n2w n)Ns)as Save.
rewrite E in Inc,Save;destruct Active as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in Save;rewrite word_add_n2w in Inc;split;assumption.
Qed.

Lemma seed input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ylyo h ->exists n,n<=2^32/\count n h.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeF _ _ _ _ _ _(proj1 parents)C Root)as(st&Reach&Route).
destruct(Ycps input ctxt s0 k st D Reach)
as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Alloc&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
rename st into s. rename Route into Path. rename Num into Count.
rewrite checked_header_scan_shape in Path;unfold Ycq1,Ylyp in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(Yg0 _ _ _ Read)as(w& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(Yg0 _ _ _ ReadN)as(w& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
destruct P4 as[_<-].
exists n;split;[change(n<=4294967296);lia|]. unfold count;split;[|exists 0;split;[lia|]].
all:unfold s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdzS.

Module QdzT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfg QaX3 QaO4 Qhf Qbk Qa9 Qf2 Qaa QJ Qaf Qao Qax QaT QG Qfz QaP QcD Qag QT QN QU QcX Qbl Qp4 QY QcS Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY QaYz.
Import SourceSemantics.
Import asm.
Import QaX2 QdzR Qck QaIk QaIn QdY Qaa QQ.
Import extra.
Import QdzS.
Lemma Ylys {F} p q(s t:state 64 F):
code s=Yi ->child_run p s q t ->Ylyq q=true ->YiZ Ylyq p=true.
Proof.
intros C Edge M;destruct Edge;try solve[exact M].
- cbn[YiZ];rewrite M;reflexivity.
- cbn[YiZ];rewrite M;apply orb_true_r.
- cbn[YiZ];destruct(negb _)in M;rewrite M;[reflexivity|apply orb_true_r].
- exfalso;assert(false=true)by(eapply(Yb2W Ylyq(fun _=>false) (proj2(proj2 parents)));eassumption);discriminate.
- exfalso;assert(false=true)by(eapply(Yb2W Ylyq(fun _=>false) (proj2(proj2 parents)));eassumption);discriminate.
- cbn[YiZ];rewrite M;reflexivity.
- cbn[YiZ];rewrite M;apply orb_true_r.
Qed.
Theorem Ylyt input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Y3h h ->exists n,n<=2^32/\count n h.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(I:forall q v,reached QG.entry_call start q v ->q=Y3h ->exists n,n<=2^32/\count n v).
2:{ exact(I _ _ Root eq_refl). }
clear Root h. intros q v P.
induction P as[|p s q t At IH Edge];intro Eq.
- discriminate Eq.
- subst q.
pose proof(Ylys _ _ _ _(YP _ _ C _ _ At)Edge eq_refl)as M.
pose proof(Yc5(YiZ Ylyq)_ _ _ _ C At M)as Z.
rewrite(proj1(proj2 parents))in Z;destruct Z as[<-|[<-|[]]].
+change(child_run(Seq Y3h(Seq panLang.Skip YxJ))s Y3h t)in Edge. inversion Edge;subst;exact(seed input ctxt s0 k _ D At).
+destruct(IH eq_refl)as(n&Cap&Ns&j&Le&Is).
change(child_run(While Ycpt Ycpv)s(While Ycpt Ycpv)t)in Edge.
inversion Edge;subst.
match goal with E:evaluate(Ycpv,_)=(?r,_),K:?r=None \/_,G:eval _ Ycpt=Some(ValWord ?w),V:?w<>_|- _=>
destruct(next_count _ _ _ _ _ _ Cap Le Ns Is G V E K)as(L&H&J);
exists n;split;[exact Cap|split;[exact H|exists(j+1);split;[lia|exact J]]]end.
Qed.
End QdzT.

Module QdzU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfg QaX3 QaO4 Qhf Qbk Qa9 Qf2 Qaa QJ Qaf Qao Qax QaT QG Qfz QaP QcD Qag QT QN QU QcX Qbl Qp4 QY QcS Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY QaYz.
Import SourceSemantics.
Import asm.
Import QaX2 QdzR Qck QaIk QaIn QdY Qaa QQ.
Import extra.
Import QdzS QdzT QbW QaE Qat Qa4 QbS Qaj Qab.
Definition round_fee:=Eval vm_compute in match YdJ(fun _=>None)Ycpv with Some n=>n|None=>0 end.
Lemma row_bound F:@Ycm F YI Ycpv round_fee.
Proof.
refine(Ye6(fun _=>None)_ _ _ _).
- intros f args p sh n D Bad;discriminate.
- vm_compute;reflexivity.
Qed.
Definition Ylyu:=(YI Y3h+round_fee)*4294967296.
Theorem length_price input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yb2 QG.entry_call start Y3h(YI Y3h+Ylyu).
Proof.
intros D start s r t cost At Map Run Good W.
destruct(Ylyt input ctxt s0 k s D At)as(n&Cap&Ns&j&Le&I).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR guestAst _ s0 D)]).
set(g:=Ycpt). set(b:=Ycpv).
unfold Ylyu;eapply N.le_trans.
- refine(Ynt YI g b(fun x l=>reached QG.entry_call start Y3h x/\
Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=n-i/\Ya x(strlit "i")(n2w i))
round_fee _(n-j)s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good cost W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(row_bound _(dec_clock x)z y h(path_mapped _ _ _ _ M Here)Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<n-i/\reached QG.entry_call start Y3h y/\
Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=n-j/\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(Decr&N1&I1).
exists(n-(i+1));split;[lia|split].
- change Y3h with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc7p x "ntx" i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;change(n<=4294967296)in Cap;lia.
Qed.
End QdzU.

Module QdzV.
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

Import QdMc Qij QeM QeO Qlh Qo8 Qoq QdPD QdPE.


Import Qdu0.

Import Qdu1 Qyz Qdx3 QdzU QaX3.
Definition YTJ(_:exp 64)(_:prog 64):=Some Ylyu.
Fixpoint scan_quote(env:mlstring->option Y9W) (p:prog 64):option Y9W:=
YamC(YI p) (match p with
|Dec _ _ _ q=>scan_quote env q
|Seq a b=>YamB(scan_quote env a)(scan_quote env b)
|If _ a b=>YamA Yam9(scan_quote env a)(scan_quote env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>YamB(env f)(scan_quote env q)
|panLang.Call _ f _=>env f
|While g b=>option_map Y10(YTJ g b)
|_=>Some(Y10 0)end).
Theorem Ylyv prices env callee:(forall f,YTy prices(env f)(callee f)) ->
forall p,YTy prices(scan_quote env p)(normal_quote_using YTJ callee p).
Proof.
intros Calls;fix IH 1;intro p;destruct p;apply YamE;try solve[exact(YamD prices(Some 0))|apply YamD|apply IH|apply YamG;apply IH|apply YamH;apply IH|apply YamG;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply YamG;[apply Calls|apply IH].
Qed.
Definition scan_rest:N:=21500464783103105465.
Print scan_rest.
Example scan_structure:scan_quote fast_phase_open(Yh guestFn_run_attempt)=Some(scan_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_cast_no_check(eq_refl(Some(scan_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]))). Qed.
Theorem scan_affine vh si ph eb:normal_quote_using YTJ(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(scan_rest+vh+si+ph+eb).
Proof.
pose proof(Ylyv _ _ _(fast_phase_agree vh si ph eb)_ _ scan_structure)as Eq.
rewrite Eq;change(Some(scan_rest+(si+(ph+(vh+(eb+0)))))=Some(scan_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Theorem Ylyw {F} root(start:state 64 F)vh si ph eb:
Yb2 root start Y3h(YI Y3h+Ylyu) ->
Yb2 root start(Yh guestFn_nodedb_build)returning_price ->
Yb2 root start YJM vh ->
Yb2 root start(Yh guestFn_state_init)si ->
Yb2 root start(Yh guestFn_payload_header)ph ->
Yb2 root start(Yh guestFn_execute_block)eb ->
Yb2 root start(Yh guestFn_run_attempt) (scan_rest+vh+si+ph+eb).
Proof.
intros Loop Db Vh Si Ph Eb;refine(YWx root start YTJ(fast_phase_prices vh si ph eb)_ _ _ _(scan_affine vh si ph eb)).
2:{ unfold guestFn_run_attempt;cbv beta iota zeta delta[reached_loops Yh body];repeat split;intros j[= <-];exact Loop. }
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qa3f Qzl Qgq Qa4v Qsj Qyz QGq Qb0 Qwc Qw8 Qij QeM QeO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qlh.
Import Classical_Prop.
Import QduA Qdx3 Qdqj QdxH.


Import Qdx2 Qa4y Qb0 Qdxu.

Definition full(p:prices)hashes block:=QdzV.scan_rest+hashes+p Init+p Header+block.
Definition cost(p:prices)hashes block:=1+(p Main+QdzQ.thin_merkle+(full p hashes block+119)).
 
Fixpoint intervals(p:prices) (cuts:list(N*N))hashes block:=
match cuts with
|nil=>cost p hashes block
| (cap,small)::rest=>N.max(cost p hashes small) (intervals p rest(before_price cap)block)
end.
Definition Ylyx p cuts block:=N.max(p Oversized) (intervals p cuts Qdqj.hashes_price block).
Theorem Ylyy p cuts n:YJp p ->
List.Forall(fun row=>Ylwb p(fst row)(snd row))cuts ->
Ylq8 p n ->Yhuj(Ylyx p cuts n).
Proof.
unfold Ylyx;intros H Low BlockReady input Gas out events E O.
destruct(N.ltb_spec 1073741808(Yzu input))as[Big|Fits].
{ apply(Yhuk input out(p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
eapply Yhuk;[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Use:Yc9Q input=true ->forall Q,covered_starts Q ->Q input ctxt s0 k).
{ intros Allowed.
unfold Yc9Q in Allowed;apply andb_true_iff in Allowed as(Hdr&S);apply andb_true_iff in Hdr as(A&P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000)by(change(le64 input(YR7 input+412)<=200000000)in Gas;rewrite P in Gas;exact Gas).
intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome). }

assert(Both:forall hashes block,
(Yc9Q input=true ->Yb2 QG.entry_call(set_clock k s0)YJM hashes) ->
(Yc9Q input=true ->YanT QG.entry_call(set_clock k s0)(Y0B p) ->
Yb2 QG.entry_call(set_clock k s0)YiK block) ->
j<=cost p hashes block).
{ intros hashes block Hash Bk.
assert(Try:Yb2 QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt) (full p hashes block)).
{ destruct(Yc9Q input)eqn:Allowed.
2:{ intros u r v w Path;pose proof(Yc9R input ctxt s0 k u D Path);congruence. }
specialize(Use eq_refl).
intros a x z l Reach M Ev Ok W.
refine(QdzV.Ylyw _ _ _ _ _ _(QdzU.length_price input ctxt s0 k D) (Qdxj.YlwI input ctxt s0 k D Gas)
(Hash eq_refl) (Use _(H Init)) (Use _(H Header))_ a x z l Reach M Ev Ok W).
apply(Bk eq_refl).
- exact(Yhus(set_clock k s0)p(Use _(H PayloadTrie)) (Use _(H SystemCall)) (Use _(H Withdrawals)) (Use _(H Requests))
(Use _(H AccessList)) (Use _(H AccessCheck)) (Use _(H StateRoot))).
}
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _
(QdzQ.path_merkle_phase input ctxt s0 k D) (Yaj8 _ _ _ Try))as Whole.
exact(Yhut(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work). }
assert(First:Yc9Q input=true ->Yb2 QG.entry_call(set_clock k s0)YJM Qdqj.hashes_price)
by(intros A;exact(Use A _ Qdqj.hashes_covered)).
revert First;generalize Qdqj.hashes_price.
induction Low as[|[cap small]rest Low More IH];intros hashes Hash.
- apply Both;[exact Hash|intros A;exact(Use A _ BlockReady)].
- cbn[intervals]. destruct(classic(limited(set_clock k s0)cap))as[L|L].
+eapply N.le_trans;[|apply N.le_max_l]. apply Both;[exact Hash|intros A;exact(Use A _ Low L)].
+eapply N.le_trans;[|apply N.le_max_r]. apply IH;intros A;exact(Use A _(Ylvk cap)L).
Qed.
End QdzW.

Module QdzX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=
if bool_decide(f=strlit "bswap64")then 1%nat else
if bool_decide(f=strlit "st_le32")then 1%nat else
if bool_decide(f=strlit "st_be32")then 1%nat else
if bool_decide(f=strlit "u256_from_word")then 1%nat else
if bool_decide(f=strlit "u256_is_zero")then 1%nat else
if bool_decide(f=strlit "u256_bit")then 0%nat else
if bool_decide(f=strlit "u256_add_carry")then 1%nat else
if bool_decide(f=strlit "u256_add")then 1%nat else
if bool_decide(f=strlit "u256_sub")then 2%nat else
if bool_decide(f=strlit "mul64x64")then 1%nat else
if bool_decide(f=strlit "u256_mul")then 2%nat else
if bool_decide(f=strlit "u256_mul_full")then 4%nat else
if bool_decide(f=strlit "u256_divmod")then 1%nat else
if bool_decide(f=strlit "u256_div")then 1%nat else
if bool_decide(f=strlit "u256_to_be32")then 1%nat else
if bool_decide(f=strlit "sha256_block")then 66%nat else
if bool_decide(f=strlit "sha256_pair")then 107%nat else
if bool_decide(f=strlit "keccak_f1600")then 220%nat else
if bool_decide(f=strlit "htab_item")then 1%nat else
if bool_decide(f=strlit "fp_mul")then 20%nat else
if bool_decide(f=strlit "fp_sqr")then 13%nat else
if bool_decide(f=strlit "mod_half")then 1%nat else
if bool_decide(f=strlit "ec_double")then 1%nat else
if bool_decide(f=strlit "ec_add_affine")then 1%nat else
if bool_decide(f=strlit "lst_push")then 1%nat else
if bool_decide(f=strlit "stack_pop")then 1%nat else
if bool_decide(f=strlit "rmd_f")then 2%nat else
if bool_decide(f=strlit "blake2_g")then 1%nat else
if bool_decide(f=strlit "p256_fp_mul")then 19%nat else
if bool_decide(f=strlit "p256_fp_sqr")then 11%nat else
if bool_decide(f=strlit "p256_ec_double")then 1%nat else
if bool_decide(f=strlit "p256_ec_add_affine")then 1%nat else
if bool_decide(f=strlit "fq_mul")then 35%nat else
if bool_decide(f=strlit "bls_fp_add_raw")then 1%nat else
if bool_decide(f=strlit "bls_fp_sub_raw")then 1%nat else
if bool_decide(f=strlit "bls_fp_add")then 1%nat else
if bool_decide(f=strlit "bls_fp_sub")then 1%nat else
if bool_decide(f=strlit "bls_fp_mul")then 22%nat else
if bool_decide(f=strlit "bls_fp_shr1")then 1%nat else
if bool_decide(f=strlit "bls_fp_half_can")then 1%nat else
if bool_decide(f=strlit "bls_fp_from_be48")then 2%nat else
if bool_decide(f=strlit "fp2_set_one")then 1%nat else
if bool_decide(f=strlit "fp2_add")then 2%nat else
if bool_decide(f=strlit "fp2_mul")then 1%nat else
if bool_decide(f=strlit "fp2_mul_xi")then 1%nat else
if bool_decide(f=strlit "fp2_scale")then 1%nat else
if bool_decide(f=strlit "fp6_sub")then 1%nat else
if bool_decide(f=strlit "g1_add")then 1%nat else
if bool_decide(f=strlit "withdrawal_rlp_len")then 2%nat else
if bool_decide(f=strlit "fn_mul")then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["extract_deposit_data";"bal_sort_gt";"keccak256";"_collapse_branch";"bal_sort_gt";"bn_divmnu";"_node_rlp_begin";"ssz_check_offsets";"ssz_fixed_list_count"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["ssz_split_var_list"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["nlz32";"rlp_read_length"]then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["tx_scalar_word";"hdr_word_field";"tx_scalar_u256";"hdr_u256_field"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bal_sort_gt";"tx_scalar_item";"hdr_uint_field"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_step";"_resolve_step";"finish_child"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["is_valid_delegation";"finish_child"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bswap64";"u256_from_word";"u256_add_carry";"u256_divmod";"ec_set_infinity";"ec_set_affine";"p256_set_infinity";"bls_fp_add_raw";"bls_fp_sub_raw";"bls_fp_shr1"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["rmd_f"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bls_fp_mul"]then 6%nat else
if bool_decide(f=strlit "u256_sub")then 1%nat else
if bool_decide(f=strlit "mul64x64")then 1%nat else
if bool_decide(f=strlit "sha256_block")then 49%nat else
if bool_decide(f=strlit "sha256_pair")then 79%nat else
if bool_decide(f=strlit "keccak_f1600")then 137%nat else
if bool_decide(f=strlit "fp_mul")then 15%nat else
if bool_decide(f=strlit "fp_sqr")then 11%nat else
if bool_decide(f=strlit "blake2_g")then 1%nat else
if bool_decide(f=strlit "p256_fp_mul")then 13%nat else
if bool_decide(f=strlit "p256_fp_sqr")then 7%nat else
if bool_decide(f=strlit "fq_mul")then 27%nat else
if bool_decide(f=strlit "op_dispatch")then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memcpy";"memzero";"memeq";"rlp_item";"htab_find_leaf";"u256_lt"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"memzero";"u256_is_zero";"u256_lt";"nlz32";"bit_length64";"rlp_read_length";"rlp_item_header";"htab_find_leaf";"_collapse_branch";"_node_rlp_finish";"rmd_f";"bls_fp_lt_raw"]then 1%nat else O.
Definition reserve(f:funname) :nat:=
if List.existsb(fun n=>bool_decide(f=strlit n))["modexp"]then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sort_elems";"is_valid_versioned_hashes";"_rlp_validate_items_body";"_node_rlp_fill";"run_frames";"execute_block";"u256_exp";"htab_first_diff";"htab_truncate";"fp_pow";"fn_pow";"_node_rlp_finish";"state_restore";"set_delegation";"ripemd160_block";"fq12_sqr";"ecp_mul"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_witness_node_body";"htr_request_list";"encode_execution_requests"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bn254_pairing_check";"bn254_pairing_check";"bls_fp_inv_raw";"run_frames"]then 3%nat else
if bool_decide(f=strlit "merkleize")then 4%nat else
if bool_decide(f=strlit "compute_jumpdests")then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["divmnu";"bn_divmnu";"modinv_bin";"trie_walk";"bls_fp_inv_raw";"modexp";"merkleize_progressive";"_decode_witness_node_body"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_mpt_insert_node";"bn254_pairing_check";"block_rlp_length";"is_valid_versioned_hashes";"u256_from_be";"ssz_check_offsets";"ssz_split_var_list";"fq12_mul";"memeq";"divmnu";"run_frames";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with
|Dec _ _ _ q=>calls_pair q
|Seq a b|If _ a b=>calls_pair a||calls_pair b
|Call _ f _=>bool_decide(f=strlit "sha256_pair")
|DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q
|_=>false end.
Definition cheap(q:prog 64):bool:=match q with
|Seq(Assign _ x _)_=>bool_decide(x=strlit "again")
|Seq(Store(Op _(Var _ x::_))_)_=>bool_decide(x=strlit "q")
|Dec x _ _ _=>bool_decide(x=strlit "left")
|_=>false end.
Fixpoint short_go(q:prog 64):bool:=match q with
|If _ p r=>short_go p||short_go r
|Assign _ x _=>bool_decide(x=strlit "go")
|_=>false end.
Fixpoint delay(q:prog 64):prog 64:=match q with
|If e p r=>If e(delay p)(delay r)
|Assign _ _ _=>q
|_=>Seq Tick q end.
Definition later_tick(q:prog 64):prog 64:=match q with
|Seq(If e(panLang.Return v)panLang.Skip)t=>Seq(If e(panLang.Return v)panLang.Skip)(Seq Tick t)
|_=>Seq Tick q end.
Fixpoint late_many(i:nat) (q:prog 64):=match i with O=>q|Datatypes.S j=>later_tick(late_many j q)end.
Definition sparse(l:nat)(q:prog 64):prog 64:=
match l with O=>q|Datatypes.S i=>if short_go q then prefix i(delay q)else late_many l q end.
Definition extra_loop(p:prog 64):bool:=match p with
|Dec x _ _ _=>bool_decide(x=strlit "mid")
|Seq(If _(panLang.Return _)panLang.Skip) (Seq(If _(panLang.Return _)panLang.Skip)_)=>true
|_=>false end.
Definition toll n q:=if cheap q then O else if match q with Dec x _ _ _=>bool_decide(x=strlit "nd")|_=>false end then 2%nat else if Nat.eqb n 2&&extra_loop q then 3%nat else if Nat.eqb n 1&&extra_loop q then 3%nat else if Nat.eqb n 5 then 4%nat else if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Definition settle(p:prog 64):nat:=match p with
|If(Cmp asm.NotEqual(Var Local x)_)_ _=>if bool_decide(x=strlit "result")then 2%nat else O
|If(Cmp asm.Lower(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "op") &&N.leb(w2n v)96 then 1%nat else O
|Assign Local x(panLang.Const v)=>if bool_decide(x=strlit "adv") &&N.eqb(w2n v)2 then 1%nat else O
|If(Cmp asm.NotEqual(panLang.Load _(Var Local x)) (panLang.Load _(Var Local y))) (panLang.Return _)panLang.Skip=>if bool_decide(x=strlit "a") &&bool_decide(y=strlit "b")then 2%nat else O
|If(Cmp asm.Equal(Op asm.And(Op asm.Or _::_))_)_ _=>O
|If(Cmp asm.Equal(Var Local x) (panLang.Const v))_ _=>
if bool_decide(x=strlit "child")then 1%nat else if bool_decide(x=strlit "result")then 2%nat else if(bool_decide(x=strlit "k") &&N.eqb(w2n v)0)then 2%nat else if(bool_decide(x=strlit "op") &&List.existsb(fun k=>N.eqb(w2n v)k) [2;5;8;10;16;21;26;49;52;55;57;65;69;74;80;82;87;92;241;245]) ||
(bool_decide(x=strlit "n") && (N.eqb(w2n v)20||N.eqb(w2n v)32))then 1%nat else O
|If _(Seq(Assign _ x _)_)_=>if bool_decide(x=strlit "adv")then 1%nat else O
|_=>O end.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with
|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(prefix(settle a) (mark n b))
|If e a b=>If e(mark n a)(mark n b)
|While e q=>While e(sparse(toll n q)(mark n q))
|Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es
|DecCall v sh f es q=>DecCall v sh f es(mark n q)
|_=>p end.
Definition stamp(d:decl 64):=match d with
|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;
body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End QdzX.

Module QdzY.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Import QdzX QcJ7.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YI p end.
Fixpoint straight(p:prog 64):bool:=match p with
|panLang.Break=>false
|Seq x y|If _ x y=>straight x&&straight y
|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q
|Call(Some(_,Some(_,(_,h))))_ _=>straight h
|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with
|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with
|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with
|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>
bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24)
|_,_=>false end.
Import Qdt9.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with
|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0
|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=
let own:=Z.of_N(bare p)in
match p with
|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),
own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r))
|If _ x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r))
|Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z)
|While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in
(g,if straight q then own else g,own+snd z-b)
|Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in
match k with
|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h))
|Some(_,None)=>(g,d,10000)
|None=>(g,10000,d)end
|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in
(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z)
|Tick=>(own-b,own-b,10000)
|panLang.Return _=>(own,10000,own)
|panLang.Raise _ _=>(own,10000,10000)
|_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with
|panLang.Continue=>false
|Seq x y|If _ x y=>safe b allow x&&safe b allow y
|Dec _ _ _ q=>safe b allow q
|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q
|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h
|DecCall _ _ _ _ q=>safe b allow q
|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).


Import SourceDeclarations.
Local Open Scope Z_scope.
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions sourceDeclarations))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QcJ7.guest_allow f,QcJ7.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 10 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 10 a5.

Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:
List.forallb(ok b allow)fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->
safe b allow p=true/\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 10 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->
valid p=true/\ fst(a5 name)<=fst(surplus 10 a5 p) /\ snd(a5 name)<=snd(surplus 10 a5 p).
Proof. exact(checked_lookup fs 10 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:
code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->
valid p=true/\ fst(a5 name)<=fst(surplus 10 a5 p) /\ snd(a5 name)<=snd(surplus 10 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End QdzY.

Module QdzZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Import QdzX QcJ7.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YI p end.
Fixpoint straight(p:prog 64):bool:=match p with
|panLang.Break=>false
|Seq x y|If _ x y=>straight x&&straight y
|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q
|Call(Some(_,Some(_,(_,h))))_ _=>straight h
|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with
|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with
|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with
|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>
bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24)
|_,_=>false end.
Import Qdt9.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with
|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0
|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=
let own:=Z.of_N(bare p)in
match p with
|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),
own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r))
|If _ x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r))
|Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z)
|While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in
(g,if straight q then own else g,own+snd z-b)
|Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in
match k with
|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h))
|Some(_,None)=>(g,d,10000)
|None=>(g,10000,d)end
|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in
(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z)
|Tick=>(own-b,own-b,10000)
|panLang.Return _=>(own,10000,own)
|panLang.Raise _ _=>(own,10000,10000)
|_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with
|panLang.Continue=>false
|Seq x y|If _ x y=>safe b allow x&&safe b allow y
|Dec _ _ _ q=>safe b allow q
|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q
|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h
|DecCall _ _ _ _ q=>safe b allow q
|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).


Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QcJ7.guest_allow f,QcJ7.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 9 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 9 a5.

Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:
List.forallb(ok b allow)fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->
safe b allow p=true/\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->
valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof. exact(checked_lookup fs 9 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:
code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->
valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End QdzZ.

Module Qdza.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import QdzX QdzZ Qc7.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered(x:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(args,(p,sh))):=x in(args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front(p:prog 64):N:=match p with
|Seq x y=>front x+N.of_nat(settle x)+front y
|If _ x y=>N.max(front x)(front y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>front q
|_=>0 end.
Fixpoint plain(p:prog 64):bool:=match p with
|Tick=>false
|Seq x y|If _ x y=>plain x&&plain y
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>plain q
|While _ q=>plain q&& (front q<=?128)
|_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name(vs:list(v 64))p ls sh:
lookup_code orig_table name vs=Some(p,(ls,sh)) ->
(plain p=true/\ front p<=128) /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
Proof.
unfold lookup_code;rewrite<-altered_code,FLOOKUP_FMAP_MAP2.
destruct(FLOOKUP orig_table name)as[[args[q r]]|]eqn:L;[|discriminate].
cbn[altered OPTION_MAP];destruct(andb _ _)eqn:D;[|discriminate].
intros[= <- <- <-];split;[|reflexivity].
unfold orig_table in L;rewrite FLOOKUP_FUPDATE_LIST in L.
destruct(ALOOKUP _ _)as[v0|]eqn:A;[|discriminate].
injection L as ->;apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof table_plain as H;rewrite List.forallb_forall in H;specialize(H _ A);rewrite Bool.andb_true_iff,N.leb_le in H;exact H.
Qed.
Local Opaque orig_table shadow_table.
Section Map.
Context {F:Type}.
Lemma stamp_decls ds(s t:state 64 F)c:
evaluate_decls s ds=Some t ->
evaluate_decls(set_code c s)(List.map stamp ds)=Some(set_code(FUPDATE_LIST c(functions(List.map stamp ds)))t).
Proof.
revert s c;induction ds as[|d ds IH];intros s c E.
- injection E as<-;reflexivity.
- destruct d;cbn[stamp List.map evaluate_decls functions]in E|-*;
try rewrite eval_set_code;try exact(IH s c E).
all:try change(set_locals FEMPTY(set_code c s))with(set_code c(set_locals FEMPTY s));rewrite ?eval_set_code.
all:cbn[structs eshapes globals set_code]in*;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E.
all:try solve[match type of E with evaluate_decls ?u _=_=>exact(IH u c E)end].
cbn[name params body fun_decl_return];rewrite Heqb.
match type of E with evaluate_decls ?u _=_=>exact(IH u(c|+ (name f,(params f,(prefix(levy(name f))(mark(reserve(name f))(body f)),fun_decl_return f))))E)end.
Qed.
End Map.
End Qdza.

Module Qdzb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import QdzX QdzZ Qc7.
Local Open Scope fmap_scope.
Import Qdza.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted(s:state 64 F)k:=set_clock k(set_code shadow_table s).
Definition advances n p(s:state 64 F):=forall r t k pad,plain p=true ->code s=orig_table ->
evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->
exists l,400*clock t+pad<=l/\ evaluate(mark n p,painted s k)=(r,painted t l) /\
source_work bare(mark n p)(painted s k)=source_work YI p s.
Lemma painted_eval(s:state 64 F)k:eval(painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma bare_same n p:plain p=true ->bare(mark n p)=YI p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
- destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
Qed.
Lemma paid_prefix n p(s:state 64 F)k:
N.of_nat n<=k ->
evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\
source_work bare(prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn(k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite Ybb;cbn[work_layer];rewrite T,<-Ybb,B.
change(YjB 0(Yp7(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End Qdzb.

Module Qdzc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import QdzX QdzZ Qc7.
Local Open Scope fmap_scope.
Import Qdza Qdzb.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma delay_run p(s:state 64 F)k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error ->a<>Some panSem.TimeOut ->
exists h,j<=h/\ evaluate(delay p,painted s(k+1))=(a,painted m h) /\
source_work bare(delay p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve[
match type of E with evaluate(?q,_)=_=>destruct(paid_prefix 1%nat q s(k+1)ltac:(cbn;lia))as[A W]end;
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+exact(evaluate_add_clock_eq _ _ _ _ 1(conj E N)).
+rewrite !Ybb;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !Ybb;cbn[work_layer];rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
+destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!Ybb,W;reflexivity]].
+destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!Ybb,W;reflexivity]].
Qed.
Lemma late_run p(s:state 64 F)k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error ->a<>Some panSem.TimeOut ->
exists h,j<=h/\ evaluate(later_tick p,painted s(k+1))=(a,painted m h) /\
source_work bare(later_tick p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N.
assert(D:evaluate(Seq Tick p,painted s(k+1))=(a,painted m j) /\
source_work bare(Seq Tick p)(painted s(k+1))=source_work bare p(painted s k)).
{ destruct(paid_prefix 1%nat p s(k+1)ltac:(cbn;lia))as[A W].
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;rewrite E in A;exact(conj A W). }
destruct p;try solve[exists j;split;[lia|exact D]].
destruct p1;try solve[exists j;split;[lia|exact D]].
destruct p1_1;try solve[exists j;split;[lia|exact D]].
destruct p1_2;try solve[exists j;split;[lia|exact D]].
clear D;cbn[later_tick].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ybb;cbn[work_layer].
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s k))in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s(k+1))),(evaluate_eqn(If e(Return e0)Skip) (painted s k));cbn[evaluate_body].
rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
- destruct(evaluate(Return e0,painted s k))as[[v|]u]eqn:R.
+injection E as<- ->.
exists(j+1);split;[lia|].
change(evaluate(Return e0,painted s(k+1)))with(evaluate(Return e0,set_clock(clock(painted s k)+1)(painted s k))).
rewrite(evaluate_add_clock_eq _ _ _ _ 1(conj R N));split;reflexivity.
+rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
- rewrite(evaluate_eqn Skip(painted s k))in E|-*;rewrite(evaluate_eqn Skip(painted s(k+1)));cbn[evaluate_body]in E|-*.
assert(T:evaluate(Tick,painted s(k+1))=(None,painted s k)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s(k+1)))with(k+1);rewrite(proj2(N.eqb_neq(k+1)0)ltac:(lia));change((@None(result 64),painted s(k+1-1))=(None,painted s k));replace(k+1-1)with k by lia;reflexivity. }
exists j;split;[lia|split].
+rewrite evaluate_eqn;cbn[evaluate_body];now rewrite fix_clock_evaluate,T.
+rewrite T;destruct(work_layer bare(source_work bare)p2(painted s k));reflexivity.
Qed.
Lemma many_run n p(s:state 64 F)k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error ->a<>Some panSem.TimeOut ->
exists h,j<=h/\ evaluate(late_many n p,painted s(k+N.of_nat n))=(a,painted m h) /\
source_work bare(late_many n p)(painted s(k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma sparse_run n p(s:state 64 F)k a m j:
N.of_nat n<=k ->evaluate(p,painted s(k-N.of_nat n))=(a,painted m j) ->
a<>Some panSem.Error ->a<>Some panSem.TimeOut ->
exists h,j<=h/\ evaluate(sparse n p,painted s k)=(a,painted m h) /\
source_work bare(sparse n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
intros K E G N;destruct n as[|n].
- change(N.of_nat O)with 0 in*;rewrite N.sub_0_r in*;exists j;split;[lia|exact(conj E eq_refl)].
- unfold sparse;destruct(short_go p).
+destruct(paid_prefix n(delay p)s k ltac:(lia))as[A W];rewrite A,W.
replace(k-N.of_nat n)with(k-N.of_nat(Datatypes.S n)+1)by lia;exact(delay_run _ _ _ _ _ _ E G N).
+pose proof(many_run(Datatypes.S n)_ _ _ _ _ _ E G N)as X.
replace(k-N.of_nat(Datatypes.S n)+N.of_nat(Datatypes.S n))with k in X by lia;exact X.
Qed.
End Marked.
End Qdzc.

Module Qdzd.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import QdzX QdzZ Qc7.
Local Open Scope fmap_scope.
Import Qdzc Qdza Qdzb.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia. Qed.
Lemma while_run n e p(s:state 64 F):
(n<=5)%nat ->
advances n p(dec_clock s) ->
(forall m:state 64 F,clock m<clock s ->advances n(While e p)m) ->
advances n(While e p)s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn[plain]in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn[front]in L;pose proof(bare_same n(While e p)Orig)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ybb;cbn[work_layer];unfold Yao;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|injection E as<- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with|-context[if ?b then _ else _]=>destruct b end;lia).
rewrite<-!Ybb.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1-N.of_nat(toll n p))pad Plain C B ltac:(intros ->;injection E as<- _;contradiction)
ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
destruct(sparse_run(toll n p)(mark n p)(dec_clock s)(k-1)a m j ltac:(lia)R ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[Yli];try solve[injection E as<- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia)r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark]in Y,U;
exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End Qdzd.

Module Qdze.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import QdzX QdzZ Qc7.
Local Open Scope fmap_scope.
Import Qdza Qdzb.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple(p:prog 64):Prop:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False
|_=>True end.
Lemma simple_run n p(s:state 64 F):simple p ->advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof(bare_same n p P)as H.
destruct p;try contradiction;try discriminate P;
cbn[mark]in H|-*;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;
rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;
unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;
cbn[painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];
repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;
injection E as<- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock]in Mon|-*;lia|split;[reflexivity|rewrite !Ybb;cbn[work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End Qdze.

Module Qdzf.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import QdzX QdzZ Qc7.
Local Open Scope fmap_scope.
Import Qdza Qdzb.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q(s:state 64 F):
advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n(Seq p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ybb;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k(pad+N.of_nat(settle p)+front q)U C A ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as<- <-;exists j;split;[lia|split;[reflexivity|now rewrite<-!Ybb,D]].
- destruct(paid_prefix(settle p) (mark n q)m j ltac:(lia))as[PE PW].
destruct(Q m eq_refl r t(j-N.of_nat(settle p))pad V(eq_trans(evaluate_code_invariant _ _ _ _ A)C)E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite<-!Ybb,PW,D,W]].
Qed.
Lemma if_run n e p q(s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybb;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!Ybb,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!Ybb,W]].
Qed.
Lemma dec_run n x sh e p(s:state 64 F):
(forall v,advances n p(set_locals(locals s|+ (x,v))s)) ->advances n(Dec x sh e p)s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybb;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as<- _;contradiction].
destruct(bool_decide _);[|injection E as<- _;contradiction].
set(z:=set_locals(locals s|+ (x,v))s)in*.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as<- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite<-!Ybb,W]].
Qed.
End Marked.
End Qdzf.

Module Qdzg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import QdzX QdzZ Qc7.
Local Open Scope fmap_scope.
Import Qdza Qdzb Qdzd.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p(m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.

rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybb;cbn[work_layer];unfold Yih;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front q)Pl C Body
ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
destruct(andb _ _)eqn:D;[|injection E as<- _;contradiction].
set(y:=set_var x v(set_locals(locals s)m))in*.
destruct(evaluate(q,y))as[a u]eqn:Y;injection E as<- <-.
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)a u j pad Plain CM Y Good Nt ltac:(change(clock y)with(clock m);lia))as(l&V&U&G).
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j).
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
Definition mkind n(o:option(option(varkind*varname)*option(panLang.eid*(varname*prog 64)))):=
match o with Some(dst,Some(tag,(x,h)))=>Some(dst,Some(tag,(x,mark n h)))|_=>o end.
Lemma call_run n kind f es(s:state 64 F):prior s->(n<=5)%nat->advances n(Call kind f es)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H.
assert(Ak:mark n(Call kind f es)=Call(mkind n kind)f es)by(destruct kind as[[dst[[tag[x h]]|]]|];reflexivity).
rewrite Ak in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybb;cbn[work_layer];unfold Yih;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front(Call kind f es))Pl C Body
ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct kind as[[dst[[tag[x q]]|]]|];cbn[mkind]in*;try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:try match goal with|-context[negb ?b]=>destruct(negb b);[injection E as<- _;contradiction|]end.
all:try destruct dst as[[rk rt]|];try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:assert(Val:forall a b,is_valid_value(painted s k)a b=is_valid_value s a b)
by(intros;unfold painted;rewrite is_valid_value_set_clock,is_valid_value_set_code;reflexivity).
all:rewrite !Val.
all:try solve[destruct(is_valid_value s rk rt v);[injection E as<- <-;exists j;destruct rk;split;try exact J0;split;reflexivity|injection E as<- _;contradiction]].
all:change(eshapes(painted s k))with(eshapes s);destruct(bool_decide(m0=tag));[|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct(FLOOKUP(eshapes s)m0);[|injection E as<- _;contradiction].
all:destruct(andb _ _);[|injection E as<- _;contradiction].
all:set(y:=set_var x v(set_locals(locals s)m))in*;
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)r t j pad Plain CM E Good Nt ltac:(change(clock y)with(clock m);cbn[front]in J;lia))as(l&V&U&G);
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j);
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
End Marked.
End Qdzg.

Module Qdzh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import QdzX QdzZ Qc7.
Local Open Scope fmap_scope.
Import Qdza Qdzb Qdzd Qdze Qdzf Qdzg.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Theorem marked_runs n p(s:state 64 F):(n<=5)%nat->advances n p s.
Proof.
assert(B:forall cap n p(s:state 64 F),clock s<N.of_nat cap ->(n<=5)%nat ->advances n p s).
{ induction cap as[|cap IH];[intros;lia|].
intros i q;induction q;intros x L N;
try solve[apply simple_run;exact Logic.I].
all:assert(Sm:prior x)by(intros j b u NJ Lx;apply IH;lia).
- apply dec_run;intros;apply IHq;[exact L|exact N].
- apply seq_run;[apply IHq1;assumption|]. intros m E;apply IHq2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact N].
- apply if_run;[apply IHq1|apply IHq2];assumption.
- apply while_run;[exact N|apply IHq;[change(clock(dec_clock x))with(clock x-1);lia|exact N]|].
intros;apply Sm;assumption.
- apply call_run;assumption.
- apply deccall_run;assumption. }
exact(B(Datatypes.S(N.to_nat(clock s)))n p s ltac:(lia)).
Qed.
End Marked.
End Qdzh.

Module Qdzi.
 
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4G Qa4H QG QfG Qaj.
Local Opaque structured simplified guestAst sourceDeclarations.

Import Qa4I QdzX.

Import panProps.
Lemma nonfailure(s:panSem.state 64 HostMemory)k r t out:
evaluate(entry_call,set_clock k s)=(r,t) ->YTP r out ->
semantics s(strlit "main") <>Fail.
Proof.
intros E O. assert(Nt:r<>Some panSem.TimeOut)by(intros ->;exact O).
unfold semantics;cbv zeta;destruct(classical_dec _)as[[j Bad]|Ok].
- change(Call None(strlit "main") [])with entry_call in Bad.
destruct(evaluate(entry_call,set_clock j s))as[a u]eqn:A.
assert(Na:a<>Some panSem.TimeOut)by(intros ->;exact Bad).
pose proof(evaluate_add_clock_eq _ _ _ _ j(conj E Nt))as Ej.
pose proof(evaluate_add_clock_eq _ _ _ _ k(conj A Na))as Ak.
change(set_clock(clock(set_clock k s)+j)(set_clock k s))with(set_clock(k+j)s)in Ej.
change(set_clock(clock(set_clock j s)+k)(set_clock j s))with(set_clock(j+k)s)in Ak.
rewrite N.add_comm,Ak in Ej;injection Ej as<- _.
destruct a as[[]|];exact(False_rect _ ltac:(first[exact Bad|exact O])).
- destruct(some _)as[b|]eqn:Chosen;[|discriminate].
apply targetProps.some_SOME in Chosen. destruct Chosen as(?&?&?&?&_&_&->);discriminate.
Qed.
Lemma early_context:decs_stcnames[]early=Some[].
Proof. vm_compute;reflexivity. Qed.
Lemma early_names:ALL_DISTINCT(MAP FST(functions early)).
Proof.
replace(MAP FST(functions early))with(MAP FST(functions structured));[exact Yakf|].
vm_cast_no_check(eq_refl(MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End Qdzi.

Module Qdzj.
 
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4G Qa4H QG QfG Qaj.
Local Opaque structured simplified guestAst sourceDeclarations.

Import Qa4I QdzX.

Import panProps.
Import Qdzi.
Theorem early_entry input s0 k r t:
evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 ->
evaluate(entry_call,set_clock k s0)=(r,t) ->r<>Some panSem.Error ->
exists c0 ct,evaluate_decls(set_structs[] (sourceInitialState input))early=Some c0/\
evaluate(entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t/\ ffi ct=ffi t.
Proof.
intros D E good. unfold early.
set(initial:=set_structs[] (sourceInitialState input))in*.
assert(start_rel:pan_simpProof.state_rel initial initial(code initial)).
{ split; [unfold initial;reflexivity|]. split; [auto|].
intros f ps p sh lookup. change(FLOOKUP FEMPTY f=Some(ps,(p,sh)))in lookup;discriminate lookup. }
destruct(pan_simpProof.state_rel_evaluate_decls_aux shadow initial initial s0 start_rel D)as[c0[decls rel]].
destruct rel as[R[_ translated]]. exists c0,(set_code(code c0)t). split; [exact decls|].
split; [|split;reflexivity].
replace(set_clock k c0)with(set_code(code c0) (set_clock k s0))by(rewrite R at 2;destruct s0;reflexivity).
exact(pan_simpProof.compile_correct_aux entry_call(set_clock k s0)r t(code c0)E good translated).
Qed.


Definition shadow_run input out events cap:=exists s0 res t,
evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0/\
evaluate(entry_call,set_clock cap s0)=(res,t) /\ YTP res out/\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
semantics_decls(sourceInitialState input) (strlit "main")early<>Fail ->
YakW k(sourceInitialState input) (strlit "main")early=
YakW(SUC k) (Yakd input mem ls) (strlit "main")later.
Proof.
intros memory_ok src. unfold later.
pose proof(source_globals_allocatable input)as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc;cbn[THE]in alloc. rewrite source_globals_size in alloc.
destruct alloc as(_&disjoint&outside&fits).
apply(Yakc k _ _ _ _(bytes_in_word*n2w globalsWords)%w
(addresses(top_addr(sourceInitialState input))globalsWords)mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute;reflexivity|]. split; [vm_compute;intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm;exact fits|]. split.
- rewrite early_identity;apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
shadow_run input out events cap ->
exists ctx s r t,
decs_stcnames[]later=Some ctx/\
evaluate_decls(set_structs ctx(Yakd input mem ls))later=Some s/\
evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YTP r out/\ events=io_events(ffi t).
Proof.
intros M(s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert(priced:YakW cap(sourceInitialState input) (strlit "main")early=Some(r,events)).
{ unfold YakW;rewrite early_context,D. unfold YakV;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(Yakh _ _ _ _ _ _ priced)as(ctx&s&u&C&A&R&same).
exists ctx,s,r,u;repeat split;try assumption;symmetry;exact same.
Qed.
End Qdzj.

Module Qdzk.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Import Qdt9 QdzY QO8.
Local Opaque evaluate.
Lemma loop_consumes_break {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)%N eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;
pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma no_brk {F} p:straight p=true ->
forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[straight];intros C st u E;try discriminate C.
all:try exact(loop_consumes_break _ _ _ _ E).
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
|context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->
forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;
try solve[exact(YaIS _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
|context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.

Local Open Scope Z_scope.
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with
|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) &&doubles x q)then
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 10 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 10 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 10 q else 0
else 0
|_=>0 end.
Lemma second_nonnegative {F} e q(st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with
|Seq x _=>bonus x st
|While e q=>match eval st e with Some(Val(Word w))=>if negb(bool_decide(w=n2w 0))then award 10 q+second e q st else 0|_=>0 end
|_=>0 end.
Lemma positive {F} p(st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in*;
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g:hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;
repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;
rewrite !Bool.andb_true_iff;intros[[A B]C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p(st:state 64 F)v:eval st e=Some v ->
credit 10 x e p<=bonus p(set_locals(locals st|+ (x,v))st).
Proof.
intro E;destruct p;try exact(positive _ _).
destruct p1;try exact(positive _ _).
unfold credit;destruct(hits _ _ _)eqn:B;[|exact(positive _ _)].
apply hit_guard in B as[-> ->].
cbn[eval]in E;injection E as<-.
cbn[bonus guard eval locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
change(award 10 p1+ (if doubles x p1 then 3*award 10 p1 else 0) <=award 10 p1+second(guard x)p1(set_locals(locals st|+ (x,Val(Word(n2w 0))))st)).
cbn[second guard locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
unfold guard;repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end;destruct(doubles x p1);apply Z.le_refl.
Qed.
Lemma plain_cost p:plain p=true ->snd(fst(flows 10 a5 p))=base p.
Proof.
induction p;cbn[plain];intro H;try discriminate;cbn[flows base fst snd].
- rewrite IHp by assumption. assert(credit 10 m e p=0)by(destruct p;try reflexivity;destruct p1;try reflexivity;discriminate).
lia.
- lia.
- apply Bool.andb_true_iff in H as[A B];rewrite IHp1,IHp2 by assumption;lia.
Qed.
Lemma plain_result {F} p(st u:state 64 F)r:plain p=true ->
evaluate(p,st)=(r,u) ->r=None \/r=Some panSem.Error.
Proof.
revert st u r;induction p;intros st u z H E;try discriminate H;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as<- _;auto).
destruct(evaluate(p,_))as[r t]eqn:R;injection E as<- _;eapply IHp;eassumption.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto.
- apply Bool.andb_true_iff in H as[A B].
destruct(evaluate(p1,st))as[[w|]t]eqn:R;[injection E as<- _;eapply IHp1|eapply IHp2];eassumption.
Qed.

Lemma second_paid {F} e p(st t:state 64 F):evaluate(p,dec_clock st)=(None,t) ->
second e p st<=bonus(While e p)t.
Proof.
intro E;unfold second.
destruct e;try apply positive;destruct e1;try apply positive;destruct v;try apply positive.
destruct(_&&_)%bool eqn:B;[|apply positive].
apply Bool.andb_true_iff in B as[D W];apply bool_decide_spec in D.
pose proof W as W0;unfold doubles in W.
destruct(walk m p false)as[[]|]eqn:J;try discriminate W.
rewrite D.
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 0)))))eqn:A0.
{ apply bool_decide_spec in A0.
pose proof(advance 0%N ltac:(auto)_ _(dec_clock st)t _ _ J A0 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(3*award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 1)))))eqn:A1.
{ apply bool_decide_spec in A1.
pose proof(advance 1%N ltac:(auto)_ _(dec_clock st)t _ _ J A1 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(2*award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 2)))))eqn:A2.
{ apply bool_decide_spec in A2.
pose proof(advance 2%N ltac:(auto)_ _(dec_clock st)t _ _ J A2 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
- apply positive.
Qed.
Lemma second_zero {F} e p(st:state 64 F):award 10 p=0 ->second e p st=0.
Proof. unfold second;intro A;rewrite A;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia. Qed.
End Qdzk.

Module Qdzl.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Import QdzY QO8.
Local Opaque evaluate.
Import Qdzk.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 10 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=
fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->
let balance:=(Z.of_N k+10*Z.of_N(clock(snd out))-10*Z.of_N(clock st)-bonus p st)%Z in
(fst(fst(flows 10 a5 p))<=balance)%Z/\
(fst out=None -> (snd(fst(flows 10 a5 p))<=balance)%Z) /\
(forall v,fst out=Some(panSem.Return v) -> (snd(flows 10 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=env defs ->
f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:
is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut \/r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=
repeat multimatch goal with H:paid ?p ?s _ _|- _=>
match goal with _: (0<=bonus p s)%Z|- _=>fail 1|_=>pose proof(positive p s)end end;
unfold paid in*;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;
let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];
repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence)ltac:(congruence))end;
repeat match goal with H:_/\ _|-_=>destruct H end;
try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T;
[try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;
try match goal with B:straight _=_|-_=>rewrite B in*end;
(split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);
repeat match goal with H:forall v,?r=Some(panSem.Return v) ->_|- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;
repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower: (forall p,priced_run lower p) ->
forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;
lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>
pose proof(YDQ q 0 eq_refl st)end;
cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;
cbn[work_layer]in W.
- destruct(eval st e)as[v|]eqn:Ex; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer charge lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(after_zero m _ p _ _ Ex)as Bonus;pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer charge lower p1 st)as[n|]eqn:A;
destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;
pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer charge lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>
destruct(work_layer charge lower q t)eqn:A; [|discriminate W];
match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;
injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yao in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:A;
destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 10 p=0%Z \/ (r=None/\ (award 10 p<=snd(fst(flows 10 a5 p))-10)%Z) \/r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite(plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)10);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[Yli]in W;
try solve[injection W as<-;assert(award 10 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];
try solve[injection W as<-;cash].
all:destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all:first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];
pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold Yih in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;
try solve[injection W as<-;cash].
all:repeat match goal with
| |- context[if ?test then _ else _] =>destruct test
|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|]
| |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)
end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;
try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>
destruct(lower h u)as[more|]eqn:B; [|discriminate W];
pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;
injection W as<-;cash.
- rename V into V2. unfold Yih in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;
try solve[injection W as<-;cash].
destruct(andb _ _); [|injection W as<-;cash].
match type of W with context[lower ?q ?u] =>
destruct(lower q u)as[more|]eqn:B; [|discriminate W];
pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cash.
- injection W as<-;destruct(clock st=? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k:
valid p=true ->code s=env defs ->source_work charge p s=Some k ->
paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(YbL charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End Qdzl.

Module Qdzm.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QdzY QdzX.
Import SourceDeclarations.
Lemma allowance_ok:List.forallb(ok 10 a5)(functions sourceDeclarations)=true/\ fst(a5(strlit "main"))= (-5)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Definition unmarked_ok:=proj1 allowance_ok.
End Qdzm.

Module Qdzn.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3g Qa3h Qqo QaE Qat QG Qaj QN Q09 Qa4u Qnh.
Open Scope N_scope.
Import ZArith.
Import QcIY Qij Qlh QcJ6 QcJ7 QcJ8.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import QcJ9 QdzX Qdza Qdzb Qdzh Qdzj QdzY Qdzl Qdzm.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 10 a5 entry_call))=(-14)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+14)/10.
Lemma dominates p:bare p<=YI p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:
YajH input out budget ->Yhuv input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaN YI entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as<-.
rewrite<-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=orig_table)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(Qdzl.priced_work_clock _ unmarked_ok YI dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold Qdzl.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[Qdzk.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
End Qdzn.

Module Qdzo.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import loopLang pan_common.
Import loopSem pan_commonProps.
Open Scope N_scope.
Import loopProps.
 
Section Clock2.
Context {a:N} {ffi_t:Type}.
Implicit Types s t:state a ffi_t.

Lemma Ylyz l r s q s' ck:
cut_res l(r,s) = (q,s') ->q<>SOME TimeOut ->ck<=clock s' ->
cut_res l(r,set_clock(clock s - ck)s) = (q,set_clock(clock s' - ck)s').
Proof.
unfold cut_res;destruct(IS_SOME r); [intros H _;inversion H;reflexivity|].
rewrite cut_state_set_clock. destruct(cut_state l s)as[s0|]eqn:E;cbn[OPTION_MAP];
[|intros H _;inversion H;reflexivity].
pose proof(cut_state_clock _ _ _ E)as Hc.
destruct(N.eqb_spec(clock s0)0)as[Z|Z];intros H Hq L;inversion H;subst;cbn[clock dec_clock set_clock]in L; [congruence|].
cbn[clock set_clock]. destruct(N.eqb_spec(clock s - ck)0); [lia|].
f_equal. unfold dec_clock,set_clock;cbn[clock]. f_equal. lia.
Qed.
Ltac state_eq:=
unfold dec_clock,call_env,set_var,set_vars,set_globals,set_clock,set_locals,set_memory,set_ffi;
cbn[clock locals globals memory mdomain sh_mdomain code be ffi base_addr top_addr];
f_equal;lia.

Ltac rnt:=first[discriminate|assumption|congruence
|match goal with E:cut_res _(?r,_) = (?q,_) |- ?r<>_=>
eapply cut_res_not_timeout; [exact E|assumption]end].
Theorem Ylz0:forall(p:prog a)t res st ck,
evaluate(p,t) = (res,st) /\ res<>SOME TimeOut ->ck<=clock st ->
evaluate(p,set_clock(clock t - ck)t) = (res,set_clock(clock st - ck)st).
Proof.
enough(G:forall x:prog a*state a ffi_t,forall res st ck,
evaluate x= (res,st) ->res<>SOME TimeOut ->ck<=clock st ->
evaluate(fst x,set_clock(clock(snd x) - ck) (snd x)) =
(res,set_clock(clock st - ck)st))
by(intros p t res st ck[H1 H2];exact(G(p,t)res st ck H1 H2)).
intros x;induction x as[[p t]IH]using(well_founded_induction eval_lt_wf).
intros res st ck H Hres Left;cbn[fst snd]in*.
destruct p;unfold_eval_in H;unfold_eval.
all:repeat first
[rewrite fix_clock_evaluate in H
|split_nonrec H
|match type of H with
|evaluate _=_=>fail 1
|context[evaluate ?x] =>
let r:=fresh "r" in let t:=fresh "t" in let E:=fresh "Ev" in
destruct(evaluate x)as[r t]eqn:E;cbn beta iota zeta in H
end].
all:try match type of H with(_,_) = (_,_) =>injection H as<- <- end.
all:unfold exit_loop in Hres;cbn beta iota in Hres.
all:try(exfalso;apply Hres;reflexivity).
all:repeat match goal with
|E: (?k=? 0)%N=false|- _=>
let c:=fresh "C" in pose proof(proj1(N.eqb_neq _ _)E)as c;revert E
end;intros.
all:repeat match goal with
|E:loop_arith _ _=SOME _|- _=>
let c:=fresh "C" in pose proof(loop_arith_clock _ _ _ E)as c;revert E
|E:mem_store _ _ _=SOME _|- _=>
let c:=fresh "C" in pose proof(mem_store_clock _ _ _ _ E)as c;revert E
|E:cut_state _ _=SOME _|- _=>
let c:=fresh "C" in pose proof(cut_state_clock _ _ _ E)as c;revert E
|E:sh_mem_op _ _ _ _= (_,_) |- _=>
let c:=fresh "C" in pose proof(sh_mem_op_clock _ _ _ _ _ _ E)as c;revert E
end;intros.
all:repeat match goal with
|E:evaluate _= (_,_) |- _=>pose proof(evaluate_clock _ _ _ _ E);revert E
|E:cut_res _(_,_) = (_,_) |- _=>pose proof(cut_res_clock _ _ _ _ _ E);revert E
end;intros.
all:cbn[dec_clock call_env set_clock set_locals set_var set_vars set_globals set_memory set_ffi clock]in Left.
all:repeat first
[progress(autorewrite with clk)
|progress(cbn beta iota zeta)
|rewrite fix_clock_evaluate
|progress(unfold exit_loop)
|progress(cbn[option_map fst snd])
|match goal with
|E: ?x=_|- context[?x] =>
tryif is_var x then fail else
lazymatch x with evaluate _=>fail|cut_res _ _=>fail|_=>rewrite E end
end
|match goal with
| |- context[(?k - ?c=? 0)%N] =>rewrite(proj2(N.eqb_neq(k - c)0))by(state_cbn;lia)
end
|match goal with
| |- context[evaluate(?c, ?X)] =>
match goal with
|Ev:evaluate(c, ?s') = (?r, ?s'') |- _=>
replace X with(set_clock(clock s' - ck)s')by state_eq;
let HH:=fresh "HH" in
pose proof(IH(c,s')ltac:(prove_lt)r s'' ck Ev ltac:(rnt)ltac:(state_cbn;lia))as HH;
cbn[fst snd]in HH;rewrite HH;clear HH
end
end
|match goal with
| |- context[cut_res ?l(?r, ?X)] =>
match goal with
|E:cut_res l(r, ?Y) = (?q, ?Y') |- _=>
replace X with(set_clock(clock Y - ck)Y)by state_eq;
rewrite(Ylyz _ _ _ _ _ ck E ltac:(rnt)ltac:(state_cbn;lia))
end
end].
all:try solve[first[reflexivity|f_equal;state_eq]].
Qed.

End Clock2.
End Qdzo.

Module Qdzp.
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
Import Qa4K QcIY QcIZ Qdr5 Qdr6 QdsF Qdqk QdsI QdsL.
Lemma simplified_billed:billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep))=
FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Ylmu).
Proof.
apply fmap_ext;intro f;unfold billed,Ylmu;rewrite !FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
generalize FrontendCrep.crep;induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map]. destruct(decide(g=f));[subst g|exact IH].
assert(E:forall n,cticks n(crep_arith.simp_prog p)=crep_arith.simp_prog(cticks n p)).
{ induction n;[reflexivity|cbn[cticks crep_arith.simp_prog];rewrite IHn;reflexivity]. }
change(Some(ns,cticks(entry_fee f)(crep_arith.simp_prog p))=Some(ns,crep_arith.simp_prog(cticks(entry_fee f)p))).
rewrite E;reflexivity.
Qed.

Theorem Ylz1 input mem target_mem out events cap pad(base:N) :
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
mem_rel mem target_mem(crepSem.memaddrs(YDC input mem)) ->
Yhuv input out cap ->sourceBehaviour input=Terminate out events ->
let k:=SUC cap+pad in
exists ck r u,ck<=guest_entry_grade input mem k/\
evaluate(loopLang.Call None(Some first_name) []None,set_clock(SUC cap+ck) (metered_initial input mem base target_mem))=(r,u) /\
Yaks r out/\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Yhuy input mem out events cap source_mem priced src)as(r&u0&E0&O&obs).
assert(Nt:r<>Some crepSem.TimeOut)by(intros ->;exact O).
pose proof(crepProps.evaluate_add_clock_eq _ _ _ _ pad(conj E0 Nt))as E.
set(u:=crepSem.set_clock(crepSem.clock u0+pad)u0)in*.
assert(ok:r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YDC input mem))in*.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YID s)=(r,YID u))in simp.
set(t:=set_clock k(metered_initial input mem base target_mem)).
assert(R:rels(YID s)t Yako LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(crep_to_loopProof.code_rel Yako(billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code(YDC input mem)))) (fromAList Ylmv)).
rewrite Yakm,simplified_billed;exact Ylmx.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck&final&B&run&S&rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] =>change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,Yakp in run.
assert(Z:pad<=clock final).
{ rewrite<-(proj1(proj2(proj2 S)));change(pad<=crepSem.clock u0+pad);lia. }
assert(NT:nc_res r<>Some loopSem.TimeOut)by(clear - Nt;destruct r as[[]|];first[discriminate|exfalso;apply Nt;reflexivity]).
pose proof(Qdzo.Ylz0 _ _ _ _ pad(conj run NT)Z)as Short.
exists ck,(nc_res r),(set_clock(clock final-pad)final);split; [exact B|]. split.
{ assert(reset:forall(z:loopSem.state 64 HostMemory)j m n,
set_clock(clock(set_clock(clock(set_clock j z)+m)(set_clock j z))-n)
(set_clock(clock(set_clock j z)+m)(set_clock j z))=set_clock(j+m-n)z)by reflexivity.
unfold t in Short;rewrite reset in Short.
replace(k+ck-pad)with(SUC cap+ck)in Short by(unfold k;lia);exact Short. }
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.

Import Qa4o QdsE QdsS.
End Qdzp.

Module Qdzq.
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
Import Qa4K QcIY QcIZ Qdr5 Qdr6 QdsF Qdqk QdsI QdsL QdsT Qdt7.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import Qnh Qa4o QdsE QdsS.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 ->forall out events,
sourceBehaviour input=Terminate out events ->coveredOutcome out ->
exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],
crepSem.set_clock(SUC cap) (Ylox input Y21))=(q,v) /\
q<>Some crepSem.Error/\ q<>Some crepSem.TimeOut.
Import Qa4o QdsE QdsS Qdzp.
Definition tight cap large:=SUC cap+5*SUC large.
Lemma charged_inputs cap large:cap<=large ->covered_clock cap ->local_runs large ->Ylnw(tight cap large).
Proof.
intros Small P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(Ylp3 _ _ _ _ _ E O Nt)as grade.
destruct(Ylz1 input Y21 target_mem out events cap(large-cap)base YalZ T price src)
as(extra&r&u&bound&run&outcome&trace).
cbn zeta in bound.
replace(SUC cap+(large-cap))with(SUC large)in bound by lia.
unfold tight. exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
End Qdzq.

Module Qdzr.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QcIV QyL Qnh Qlh Qij QcJ4 QcJ9 QdOd QdPE QdPH QdR2 QdPD QdRF QdRG QdRJ QdRj QdS6 QBZ QUS Qq1 QaX QJ QeM QeO Qfm QiJ.
Open Scope N_scope.

Import Qzl QdS7 QdSG QdSN QdST Qzq QdTD QZx Q2k QdTi QL5 QdU9 QdUA QdNd QdNY QdNc QdOc QdUE QMR QdUN QMZ.

Import QdUP QdXQ QdY3 QdYA QdYR Qdns QdXV QdXW.
Definition Ylz2:=replaced(replaced YlFx
SystemCall small_system)Requests Qdns.requests_price.


Section StorageScans.
Hypothesis Ready:QdpB.YlkI.

Hypothesis TxScan:Qdn4.Ylgc.
Lemma Ylz3:YJp Ylz2.
Proof.
refine(YCN _ _ _ _(Qdns.requests_phase(YkmB Yl6D YkzT)sharp_blob_price YlGI precise_builder_ok)).
exact(YCN _ _ _ YlFy(small_system_phase(YkmB Yl6D YkzT)sharp_blob_price YlGI precise_builder_ok)).
Qed.
Import QdpS QdpK.
Definition Ylz4:=replaced Ylz2 Withdrawals QdpK.withdrawal_cost.
Lemma Ylz5:YJp Ylz4.
Proof. refine(YCN _ _ _ _(QdpS.withdrawal_phase Yc3 YfK)). exact Ylz3. Qed.
Import Qdpe QdqA.
Definition union_phases:=replaced(replaced Ylz4 StateRoot Qdpe.YlkS)AccessList QdqA.few_list_literal.
Lemma union_phases_ok:YJp union_phases.
Proof. exact(YCN _ _ _(YCN _ _ _ Ylz5 Qdpe.state_root_low)QdqA.access_list_few). Qed.
Import QdqQ Qdqc.
Definition Ylz6:=replaced union_phases Merkle thin_merkle.
Lemma Ylz7:YJp Ylz6.
Proof. exact(YCN _ _ _ union_phases_ok Qdqc.thin_merkle_phase). Qed.
Import Qdqj QdsT QdsX.
Definition Ylz8:=replaced Ylz6 Attempt(fast_attempt_rest+Qdqj.hashes_price).
Lemma Ylz9:YJp Ylz8.
Proof. exact(YCN _ _ _ Ylz7(Ylo6 _ Qdqj.hashes_covered)). Qed.
Import Qdsc.


Definition YlzA:=replaced Ylz8 Init Qdsp.capped_state_init.
Lemma init_ok:YJp YlzA.
Proof. exact(YCN _ _ _ Ylz9 Qdsp.init_capped). Qed.
Definition YlzB:=replaced YlzA Main(Qdsi.short_price+Qdsh.main_tail_fixed).
Lemma YlzC:YJp YlzB.
Proof. exact(YCN _ _ _ init_ok(proj2 Qdsi.startup_phases)). Qed.
Definition YlzD:=replaced YlzB Block Qdsc.log_block_price.
Lemma YlzE:YJp YlzD.
Proof. exact(YCN _ _ _ YlzC Qdsc.log_block_closed). Qed.
Import Qdt8 QdtO QdtP Qa4o QdtS Qdu7.
Definition YlzF:=replaced(replaced YlzD Header Qdu7.payload_price)PayloadTrie Qdu7.trie_price.
Lemma YlzG:YJp YlzF.
Proof. exact(YCN _ _ _(YCN _ _ _ YlzE Qdu7.wd_header_phase)Qdu7.sharp_trie_phase). Qed.
Import QdsF QdsE Qdu8 Qdu9 QduA Qdy1 QdwA Qdvy Qfp Qld QXQ QJ6 Qdvw Qdyr Qdyw Qb5 Qvx.

Definition YlzH:N:=35360000000000.

Definition YlzI:=Eval vm_compute in match Qdz1.Ylxn Qdns.system_flat with Some k=>k|None=>0 end.
Definition YlzJ:=Eval vm_compute in match QdNc.YkoS YlzI with Some k=>k|None=>0 end.
Print YlzI.
Print YlzJ.
Lemma check_ok:Qdz1.Ylxn Qdns.system_flat=Some YlzI.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_ok:QdNc.YkoS YlzI=Some YlzJ.
Proof. vm_compute;reflexivity. Qed.
Definition request_fee:=200+QdU8.receipt_extra+YlzJ.
Lemma YlzK:YFT YlzH YsD Qdns.system_flat.
Proof.
refine(YbZ _ _ _(Qdns.system_paid(YkmB Yl6D YkzT)sharp_blob_price YlGI precise_builder_ok)).
intros input ctxt s0 k Paid s At M H.
exact(YME QJ6.lean_rate YlzH s YsD Qdns.system_flat ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(Paid s At M H)).
Qed.
Lemma YlzL:YFT YlzH request_program request_fee.
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ QdMN.covered_table Qdz1.Ylxm) (YaA _ _ YlzK QdU9.Yl6A))).
intros input ctxt s0 k((Env&Recent) &Sys&Scan).
exact(QdUA.requests_paid YlzH _ _ Env YlzI YlzJ Scan
(Qdz1.checked_paid YlzH _ _ Recent Qdns.system_flat YlzI Sys check_ok)tail_ok).
Qed.





Definition live_loop:=Eval vm_compute in(4+calm_price both_iteration_flat QdzK.row_fee).

Definition pooled:=Qdy0.pool(Qdy1.last YlzF)Qdxy.withdrawal_cost(Y0B YlzF)Qdns.system_flat live_loop request_fee 15%nat YaV.
Definition allowance:=Eval vm_compute in match pooled with Some n=>n|None=>0 end.
Print allowance.
Lemma YlzM:Qdy0.pool(Qdy1.last YlzF)Qdxy.withdrawal_cost(Y0B YlzF)Qdns.system_flat live_loop request_fee 15%nat YaV=Some allowance.
Proof. vm_cast_no_check(eq_refl(Some allowance)). Qed.
Definition spent:=Eval vm_compute in allowance+YlzH*234880305.
Lemma small_ok:allowance+YlzH*234880305<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Definition YlzN:=Eval vm_compute in match pre_quote spent with Some n=>n|None=>0 end.
Print YlzN.
Lemma YlzO:region_quote(from_beacon spent)silent Qdsc.block_known Qb0.YiK=Some YlzN.
Proof. vm_cast_no_check(eq_refl(Some YlzN)). Qed.
Lemma offset_ok:1000<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.

Theorem YlzP:Ylq8 YlzF YlzN.
Proof.
apply Qdy1.Ylws.
refine(Qdy1.Ylwq Ready YlzF 234880305 YlzH Qdns.system_flat live_loop request_fee allowance spent YlzN
Qdwn.YlvF ltac:(vm_compute;discriminate)YlzK(Qdyw.priced_live_loop both_rate both_iteration_flat QdzK.row_fee(Qdyr.warm_tx_paid TxScan(YkmB Yl6D YkzT)sharp_blob_price)(QdzK.warm_tx_paid TxScan(YkmB Yl6D YkzT)sharp_blob_price))YlzL YlzM small_ok offset_ok YlzO).
Qed.
Import Qdxu.


Import QdzW.
Import ListNotations.
Definition YlzQ cap:=allowance+YlzH*cap.
Definition cuts:=Eval vm_compute in
List.map(fun c:N=>(c,match pre_quote(YlzQ c)with Some n=>n|None=>0 end))
[174792287;219510735;230951398;233878350;234627175;234818753;234867765].
Print cuts.
Definition YlzR(x:option N) (v:N):bool:=match x with Some n=>N.eqb n v|None=>false end.
Definition YlzS(row:N*N):bool:=
let amount:=YlzQ(fst row)in
andb(N.leb 1000 amount) (YlzR(pre_quote amount) (snd row)).
Lemma YlzT:List.forallb YlzS cuts=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlzU(v:N) (x:option N) (price:N):
andb(N.leb 1000 v) (match x with Some n=>N.eqb n price|None=>false end)=true ->
1000<=v/\ x=Some price.
Proof. destruct x as[n|];rewrite Bool.andb_true_iff,N.leb_le;intros[A B];[apply N.eqb_eq in B;subst;auto|discriminate]. Qed.
Local Opaque region_quote.
Lemma YlzV:List.Forall(fun row=>Ylwb YlzF(fst row)(snd row))cuts.
Proof.
apply List.Forall_forall;intros[cap small]InCut.
pose proof YlzT as Valid. rewrite List.forallb_forall in Valid.
specialize(Valid _ InCut).
destruct(YlzU(YlzQ cap) (pre_quote(YlzQ cap))small Valid)as(Gap&Eq).
unfold pre_quote,YlzQ in Eq;unfold YlzQ in Gap.
change(Ylwb YlzF cap small).
apply Qdy1.Ylwr.
refine(Qdy1.Ylwq Ready YlzF cap YlzH Qdns.system_flat live_loop request_fee allowance(allowance+YlzH*cap)small
Qdwn.YlvF ltac:(vm_compute;discriminate)YlzK(Qdyw.priced_live_loop both_rate both_iteration_flat QdzK.row_fee(Qdyr.warm_tx_paid TxScan(YkmB Yl6D YkzT)sharp_blob_price)(QdzK.warm_tx_paid TxScan(YkmB Yl6D YkzT)sharp_blob_price))YlzL YlzM(N.le_refl _)Gap Eq).
Qed.

Lemma YlzW n:Qdzn.budget_ticks n<=QdtO.budget_ticks n.
Proof. unfold Qdzn.budget_ticks,QdtO.budget_ticks;lia. Qed.
Definition union_quote:=QdsE.Ylnt(Qdzq.tight(Qdzn.budget_ticks(QdzW.Ylyx YlzF cuts YlzN))(QdtO.budget_ticks(QdzW.Ylyx YlzF cuts YlzN))).

Definition lowered_bound:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(YVt baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;apply QdsE.Ylnu,QdsF.clock_word_inputs,Qdzq.charged_inputs.
- apply YlzW.
- intros input gas out events src ok.
apply Qdzn.work_clock;intros c st k r t n D I E O W.
exact(QdzW.Ylyy _ _ _ YlzG YlzV YlzP input gas out events src ok c st k r t n D I E O W).
- intros input gas out events src ok.
pose proof(QdtO.Ylp6 input out events _ src(QdzW.Ylyy _ _ _ YlzG YlzV YlzP input gas out events src ok))as Run.
destruct(Ylp9 input Y21 out events _ YalZ Run)as(r&u&E&O&_).
exists r,u;split;[exact E|split;intros ->;exact O].
Qed.
Print lowered_bound.
Eval vm_compute in QdzW.Ylyx YlzF cuts YlzN.
Print both_iteration_flat.
Print YlzH.


















End StorageScans.
Check lowered_literal_certificate.
End Qdzr.

Module Qdzs.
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
Import QL1 Qb5 QT Qcc Qai QJ QeW Qaa QN QG Qlr.
Import words.
Import Q6V Qahk QqF QrW Qlr Qanu Qana QuS QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qcc Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbD QU QaY.

Import Qbx QjY Qaz Qdn QiB Qc1 Qb1 Qca QaV QBs Qu0 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 Qb0W QcSi QaA Ql7 Qjg QhF QBA QY Qks QvT Qbh QDQ QaH QQ QaL Qdk Qe3 Qmb Qab Qbn Qjs Qf8 QJ Qac Qag QZT Q7i QcW Qfc Qaa QN Qad Qbp QcL.
Import Base.
Import Qau Q7i QcSq QiW Qjg Qch QBA Qar QjP QY Qks Qan Qbh QDQ QaN QwM Qa8 QSH Qe3 Qmb Qaf Qcd Qfc Qas Qaz Qbi Qae QU QaG Qak QaK QaE Qat Qg7 Qyh QbZ Qbn QaV QZT Qbp QgN Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Import HostMemory.
Import pan_commonProps.
Import Ql7 QhF QpV QcT3 QcW Qbo Qfd QcT0 QcT4 Qck QYW QcT9 QTN QZn QNF Q4x Qdf QbR Qj5 Qkp Qes Qmt QL1 QND Qfe Qlr Qdq Qb0V Qc8 QL2 Qpf QOv QNV Qd7 QbA QOn Qrx Qje.


Import QcZs Qcah Qp7 Qkt Qvd Qr3 QuN QrT Qb9 Qcai Q8v Qee QVY Qsl QfJ Qcj QMh Q5S QcbQ QcbP QcbO QcbF QcbG Qdr Qv3 QpL QcZv QcbT Qq6 QcbS QcbN Qwv QaS QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y QAb QzO QBE QuM Q5x QeG Qq8 QnJ QaA Qb6 Qfn Q8T QbV Qar QdC Qcc Qfy QeW QrB Q2S Qca5 Qrz Qmq Qiv Qlg QdD Qj1 QkC QkK QcJ Qcf Qfc QhQ QbO Qct Q6X Qwy Q2A QsR Qra QbG Qd0 Qov QaI Qia QV6 QcTV QvL QfT Qcba QcbX QcbY QcbZ QdV QlD QmF QdA Qcbc Qcc0 Qm7.

Import QcZI QMf Qcc7 Q6Q Qie Qcc2 QcZO Qaq Qcc8 QccS QccR Qccc Qccl Qcd2 QLx QcZz QrH QrG Qca7 QcL Q84 QmL QlG Qca3 QrU QqX Qjf Qlq QkO Qcd3 Qcaf Qs9 QcM QcYr QYs Qoi QYt QcTT QH7 QT9 Qcd4 Qu6 QCt QcP1 QL6 QwT Qma Qj6 Qji.

Import Ql9.

Import QL9 Qk1 QN6 Quj QwM Qg7 QgH QPK Qt7 QI2 Qbg Q1l Qiu QbNp Qmi QLE Quh Qxm QgN.

Import QQN Q9U QbM0 Q6a QiW QZL QkT QoB.

Import QPD QCB Q7e Q9T Qm5 QaC Qa8 Q45 QdF Qaz Qby Q1R QnT Q98 QzM QAU Qcw QQx Q4y.




Import QXw Qq0 QdW QbDU QbAT QbAQ QjH Qe8 QbAS Qb7 QqR.

Import Qjt Qa2 Q1g QX7 QwJ QlL QcH QdP QV8 Qj3 Q81 QbPu QLR.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QaO QaU QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 Qjy QjU QNg Q6b Qiy QqT.

Import QDx Q2u Q2I QVk.

Import QbT QbDl QUf.


Import QGQ Qrb QwR QwY Qd3 QnO QBk QHS QNm QA5 QtM Qgy QLg.

Import QHT QO6 Q4T Qkn QKL QWo QBR Q9s QCm Qju QUl Qgn QCp QbDc Qjv Qqi Qi8 QEm Q4W QbDd QbDe QbDf QRi QbDg QbDj.

Import Q2p.

Import QbPO Qx9 QH5 QrL QbPd Q7f QbPv.

Import Qxl QvQ Qro QyA QmU Qew Q2z QbPT QbPU QbPV QwL QkA QbPS Qis QjC QjJ QjS QsH QeA Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 QQj Qmp QmD Qxv Qqv QNs QNJ Q89 QoH Qd9 QeC.

Import QoS Qde Qr7 Qep Q3r Qcm QnX Qvf Qwo Qh9 QAC QMS QuA Qy3 Qnc Qqm QJp Qk2 QqA QIT QFQ Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 Qqt QoW.



Import QpO.


Import Qhq.


Import Qpt Qce QCI QjB QbX Qrg Qcx QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB Qc4 QvX Qd1 QeF Qeo Qbq Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm QpC Qgl QhR QwW QBz Qmd QiG Qog QqM Ql5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QbF QnE QbI QCg Qqa QtD QEr QDF QCq QbZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qas Qa5 Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk.

Import QGT QjE Qf5 QBp QoU Qk5 Qbr QkG QEN QbU Qpa QEa Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf Qdg QbB.

Import QFh QdO QqN Qab Qnh Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qta Qwr QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY Q6r Qcy.


Import QaF4 QjD Qor Qda QlN Qbu QVF Qdv Q8r.

Import QeS QnF Qdo QbK.

Import Qgh QlM Qh6 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import QnG Qot QpZ Qo1 QaN QlX QoD Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.

Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 Qi5 Qsa QbQ3 Qsb QbQ4 QiR Qqk QbQ5 QbQ6 QbQ7 QUM Qlx QCZ QE0 QTj QoC Q0m.

Import QKL QagK QaqN Quh QaqP QadP QadO Qa9R.



Import QxW QV9 QVu QIu QGi QBl QpC QPs QI8 Qwf Qxq.

Import QIg QNf Qcv QiY QjX QfM QcT Qk8 QWp QbRD QCt QbRE Qcn QBK QyA Qh9 Qix Qnm QlQ Qdn QbC QaY QaM QDk QEW QaK8 QEX QXJ QfW Quj Qiy Ql9 Qjy Qyn QkN.

Import QX0 Qk4 QQt QFo Qgp.

Import Q1G Qnc.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a QbK QYn QX3.


Import QBu Qwr Qsg QxS QGE Qvf Qfa Qta QBW QBX QFt QGd QjQ Qye QiN Qdh.

Import QGx QIs QzB Qxi QqN QdO.


Import Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH Q2P QJA QKS Q3q QTe Qnu Q4a QaS Qmy QYO Q3T Qyy QZ4 Q4l QYC QLE QTJ QDa QLI Qf0 Q2f.

Import QdH QQC QSo Qmw QUU QU7 QSy QVb QSp QAC QA5 QtM Qi8 Qqi QBk QoN QgA Qqx QAY QuA Q8x.


Import QwT Qma Qj6 Qji QcO Qro QW4 QYE QAf Qh7 Qkn Qqm QKE Qrv Qzj QqV QayX QaMf QTG QWx QTp QakF QRK QOe QwB QQ5 QQF QC0 QDz QSR Q93 QS2 Qkk Qsk Qwk.

Import QWN Qy3 QbDZ QbbO QvS QbNi QbrY Qbfr QbiB QU2 QUD QRh QBM QbrZ QyU QBj Q87 Qbro.

Import Q5o Q6B QEk Qb9z Qb9w QzA QAw Q9f QRG Q2e QPV Qy0 QsJ QiP Q9K Q4n Qy8 QbQf QLD Qbi Qe7 QLn QkP Qi4 Qdg Qt4 Qvr Qc4 QjT QbB Qkt QPH QAu Qru Qjk Qiv QmG QDr QzR Q1K Qxf Qke QqH QXV Q6W Qr2 QwP QwH QMa QWY QCN Qgw Qj8 Qff QtZ QbP Qu5 QVE QwN.
Import Q3H BBCopy.
Import QSW Qyx Qyr QWE QQZ Qqn Qkw.

Import Qpm Qnk QcA QgL Q6P Qsu QpW Qsz QeI Qgr QaI Qmc QkE Qas QWR QgF Qjl Qfb Qid QjA Qb3 Qkb QdX Q1p QGL QIQ QVN QMM Q3y QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR Q8V QVd Qwg QbQJ Qa9e Qbrd Qyg Q2t QA9 Qbre Qd9 QbY Qjv Qwj QF9 QFR.

Import QbO Qbv Qai QbH QmA QYB QgV QjW Qde QNo QgS QY8 Qco Qjw Qgj Qc6 Qdp Qjn QZl Qdb QA4 QvJ QmW QcI Qzo Qaj Qau Q0t Qpx Qi1 Qfc Qvn Qeh Qmb QNE QJ7 QyC QnP Q0e Q5p QdG Qdk Qrq QSU QbQ QPJ QrA QTh QTk QE7 Qf8 QEg Q15 Qfu Qaab Qky QbD Qbl QL8 Qn4 QiB QgB QO8 QZX QtT QBJ Qbo Qo0 QdI Qabv QcN QeT QVW QcC Qqr Qlt QhR QgD Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qcp QhE Qacw QeP Qbj QkB QDO Qd3 QFZ QBF QaK Qpe Q7V QN5 QUw QdT QRn QaG.

Import Qcd5 Qb8W Qcd6 QOt Qb8V QbQI Ql5 Q7R Q6z QHJ Q2g Qan Qbfw Qbrq Qbrf Qbrg Qt7.

Import QpO QJB QcK.

Import Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QbR QfN QbM Qn5 QJN QbQt QOb Qb9q QUL QcZa QcZb QeN Qba Qgn Qd8 QcZZ QcZe Qm0 QvX Qrj Qxx QRa Qpd Qcg QwY QUs QbbN Qbrp Qbrc QcZf Qbft QcQd QbT QbQ8 Q7a Q5J Qb6 QHg Qqp Qb8 QcZ QcZc QcQ3 Qkm Q7b QcQR QcQU Q82 QcQ4 Q3a Qaz Qct Qfv QRv Qkz QaQ Q4A QjD QQO Q8s QZq QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QbAX Q78 Q9e QMu QhT QRb.

Import QbQS QQF QPh.


Import QSR QDz QBj Qd8 Qqg QQ5 QE9 Ql3 QiY QfO Qcq QaS QHY.

Import QkF QcW QdB Qlu Qf4 QjR QeF Qkf Qj7 QkW Qd4 QiV.
Import Qui QpU Que RunInvCont.
Import Qon Qum Qh2 Qtb.




Import QEO QBy QbO QFj Qdx QcG QcY Qcs Qft QHz QDR QG4 QHm Qxz QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 QaM Qva Qbl Qt1 Qdp Qih QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qq2 QfW Qdu QfC QEd QDC QbE QgN QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf QsS QyZ QC3 Qh8 QD4 QEx QGM Qdt Qgw QsK QoV Qpr QkY QbZ Qmp Qd9 QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QvU.
Import QAH QB3 QEC QF4 QGo LowCells QGr QGs QF5 QF8 QiU.
Import QFE QGF QFy Qi1 QAW QG3 Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qb1 Qaz QgZ Qfd Qkd QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR QiM QCr Qwk QCQ Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 Qdb Qfs Qf1 Qa7 QcT QbQ QdS QeK Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qf7 Qgg Qj0 QgK QlK QdE QuS QHG QnS QG9 Qv2 Qh3 QHE QIh QIx QIa QJq QJX QIO QJw QJy QJY QJz QJ9 Qnd QKk QJx QJW QJ3 Qmi QJi QJh QJV QiT Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QdY Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QyX QjW Qw0 QxT QfM Qyu QxD QyY QzN QAr QIm QIt QID QkQ QIv QI4 QJ4 Qi2 QJE QKi Qb7 QgH Qfa Qc5 QcI QlR Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul QKB QJF QIY QH2 QHO QHb QGn QHx Qtw Qow QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ Qjp QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qm9 QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QAK QDp QDD QDE QDL QDc QDd QKF.

Import Qx8 Qxt QwX QuC QFU QKN QKu Qqh Qor QqD QKl QE2 QGc QKc QKU QxC QH4 Qos QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QzP QKR QKX QJH QK7 QEI QLc QKY Qkq Qdj QoT QsT Qm4 QdM Qlw Qej Qec Qqu.

Import QAE QiZ QdI QjV.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD QcA Qc0 ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT.

Import Qde Qcn QrV Qau.



Import Q8g Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QaV QbQl QbQn Q29 QuU Qnm Qab QaJ Qdn QbC Qaj QpG Qqc Qah Qce QkB QQa QyA QaJs QlQ QU Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu Qag QEW QOa QbF.

Import Qpt Qbu QbX Qrg QDk Qkn QSx QCI QadJ QaU Qji QbI Qay Qdh Qac QaD QbL QeZ Qd1 QnV Qjo Qep Qps Qy8 Qb4 Qat QaE QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe QT QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qbi QaP Qak QaG QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS Qbz Qj6 Q0m QcO Qcm QiN QAY QwT Q3k QbKl QjD QRn Q6B Qcd7 Qcd8 Qbn Qh7 QZ QbP Qqi Qjv Qgn Qi8 QbrF Qnp Qga QcZ Qyn QbrG Qqp Qap Qae Qb3 Qqx Qcg QfA Qdg QY QgA Qc4 QaX Qbe QbY QaF QbB Qa4 QaL QJ Qba QbrH Qr9 Q5o QJR Qw1 Q4O QeC QuT QAi Q0n Qai Qer Qew QdK Qaa QN QZr QwO QBQ QjM QG Qil QlU.

Import QrL Qah QbZ Qda Qci QdO Qd9 Qce Qjt QlN QjU QmU QqQ Qiy QoB Qq5 QbI QaU QbT Qns Qdk Qk1 Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qs2 Qua QjM QvK Qu7 QpI Qil Quk Qvh Qvc QtU QvM QvO QvR Qrt QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai Qdg QjL Qn2 Qnp Qga Qhl.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QkR QvY QvZ.
Import Qjk QBQ Q1r.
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
Import Qk0 QkN QmY QuT QvQ QjC Qt4 Qvr Qb5f QAi QPB QeA QjT Qcn QjS QjJ Qyb QwL Qis QwO QjM Qxl Qru Qwo Qnh QuP Qil Q7j QCV Qri Qcdg QQE QCy QNU.



Import QcJU QcJN Qcdq Qcdi QyG.


Import Qjk QJl Q1r QrQ QhA Qw1 Q52 Qcnx Qcny Qcnz Qco0 Qwi Qco1 Qco2 QkR Qcnw Q4O Qco3 QH0 QJt.

Import QcYW QbM Qpu QPH Qfn QaA QeC QfY QiF Qb8 QhB QdC Qh0 QaJ QaX Qbe QoH Qa4 Qcm Qcu Qer Qew QdK QtQ QuG Qov Qjf Qso QqW QuQ Qu8 QkC Qcy QaR Qct QtO Qe4 Qsv Qq6 QrS QrT QfA QcQ1 Q7h Qzg QHC Qs6 Qid QcQt Q5n Qiv QiN Qjv Qdg Qkm QaE QlZ QoN QbP Qba QnY Qat Qc4 QMk QoM QLB QsR Qv0 QdD Q2S Qmq Qra QcVg QV6 Q2A Qp7 Qwy Qd0 Qlg QMf QbG Qd1 QcZF QbY QcVE Qtx QZH QeN Qj6 Qcx Qix QoR Qv8 QlD QrG Qm7 Qia QrH.
Import BBCopy.
Import Qe7 Qr3 Qlq QuV QrB QjL Qga Qhl QbB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm QcO Qkt QkO Qv5 Qv1 Qwa QuI Quv Qur Qut QCM Qant Q49 Q6L Qie Qj1 QkK QcJ QhQ QL2 Q9g Qgx Qcd4.


Import QRr QLh QbXE QcBo Qc2u QbWY Qcd9 QIW QpN Qug Qca QcHC QZQ QpR QqU QWP Qaz QcHF QcHJ QSE Qlr Q9a Q6O Qc2t Q4B QFP QcH7 QlU Qcdr QiK QHa Qzk Qcdv Qcdu QXF Qcf Q9Y Q7z QcC1 QUA.

Import QcoV Qt2 Q5x Qcgg QcpF.

Import Qm8 QT9 QcoG Q53 Q6R QcoH QcoI QcoJ QkG.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QmL QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.

Import Qby Qa1 QaT Qaj Qau QaB.


Import QgB.

Import QcB.

Import QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QVP QVI QZR QMJ Q00 Q0M Qh8 Q1n QVr QeQ Qwt Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qlz QgE Qbt QaO QuB QT Qah QU Qcc Qan QQ Qaf QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QoG Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qol Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcdz Qoi Qq8 QLx QnJ QeG QZE QaL QaF.

Import QtL Qcom Qc5U Qkx QTM QRd QMx QxN Qev QLW Qdw QIb QIM Qpp QM0 Qc1 Qb0 Qrm QmK Qea QTl Qv9 QcoN Qb1L QCA QfP QNh QcoO Q1j QQ3 Qcos Qvs QcpG.

Import QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.


Import QjY QEV Qwt QuB QIM Q2j Qcoq Qeq Qe0 Qfh QcU Qdu QdN Qa9 Qf2 QbH QfC Qa1 QbC Qf1 Qdi QeB Qbx Qa7 Qd2 Qdp Qc6 Qaw Qak Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 Qf9 Qbl QcS Qag Qge QaY Q7I Qgt QeD Qdw Qdq QaYE QPl Qc1 QaYK QaNR QaYb QmK.

Import QaYd Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2b QaZJ Qhc QaXx Qbf Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2V Qc2X Qc2l Qc2r QuX Qc2k QSG.


Import Qfs Qgx Qbk QaT.

Import QlS Qcp QY Qbj QjI QeP Qa5.

Import QbOV Qb1 QcR Qem Qaz Qkp QaO QU QaV Qdb Qay QbV Qaj QRp QS0 QeQ QDi Qjw QVr QbPG QbPH QfQ QfM Qsh Qbv QbX Qbu Qcv Qcs Qqh Qor QqD Qao Qla Qlm Qax Qaa QvE QMm QiO QyH QqZ Qql Qj2 QcT QFN Qam Qcb Ql3 QcY Qey Qgc QdR Qow QcG Qdx QiY Qgi QbOW Qang QsH QvQ Qcq Qft QfO QbN QanZ QanY QUg Qdf QbR Qje QdV Qd7 Qmt Qre Qcr QNB QF7 QmP QJ QaM Qac Qek QaK QQ QG QN QT Qaf Qab Qae Qdv Qby Qd6 QaS Qq4 QkZ QMB Qbb Qbd QbQ QaQ QaI QkI Qg6 Qcu5 Qcu7 QcsF QcGy Q9Y QMY Qc5U Q6O Qcc Qnl Qic Qas Qad QbOX QdGJ QdGM Qc2m Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qc2i Qcos QQ3 Qcor QdD QCA QdGR QdGS Qcty QcuB QcuC QdG4 QdG6 QdG7 QdG8 QdGI.
Import QiK Qcov Qv9 Qcot Qb5 Qev QhV Qco QbO Qaq QZ Qan QdE QcB QlK ProtectedGlobal Q3Q Qjb Qh8.
Import QcoN Qb1L Qc2s Qc2W Qc2f Qa2 QcpG QtL Q1j Qrm QWh QUC QCv Qvs Qkx QuY QTl Qlr QdGN QdG2 QdGT Qav Qcz Qai Qkh Qau QeA QaN QtS QOJ QanM QanX Qeu QanP QanN QanO QanS QjS QanT QanR QuS Qana QaH QdGL QdGP QdGQ QdGU QdGV QdGd QdGO Qah QdHQ QdHA QdHW QdHU QdIS.

Import QdIW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yal:=(Yh guestFn_process_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation rootbody:=(Yh guestFn_compute_state_root).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example list_after_requests:let f:=strlit "build_block_access_list_rlp" in
QdG2.mentions f YAo||QdG2.mentions f YyC=true/\QdG2.mentions f Yj2=false/\QdG2.mentions f YC4=false/\QdG2.mentions f Ygr=false/\
QdG2.mentions f Qc1.fresh_tx_call=false/\QdG2.mentions f YsW=false/\QdG2.mentions f Yek=false/\QdG2.mentions f YM4=false/\
QdG2.mentions f YiU=false/\QdG2.mentions f YAo=false.
Proof. repeat split;vm_compute;reflexivity. Qed.

 
Theorem YlzX input ctxt s0 k high b caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=QG.entry_call in
YD root start high ->YC root start high ->Yb1 start high ->
Yf4 start(high+1) ->transaction_low_words start(high+1) ->
reached root start YaV b ->lreach YaV b list_site caller ->high+1<=clock caller ->
exists bo arr pl rows n bs cell log,beacon_entered b(high+1) /\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\Ya b(strlit "pl")pl/\w2n cell+8<=w2n bs/\
YbP caller bo arr pl rows n bs cell/\FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\w2n log+YJ<=w2n bo/\
low_kept start cell b caller/\YiN start caller/\Yov start caller bo arr pl rows n bs cell.
Proof.
intros D start root U0 P0 Seeds Txs TxLow Rb L Tc;pose proof YkEU as Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(U:YD root start(high+1)).
{ intros p st f args0 bd ls sh Full R Call Entry Time A0;exact(U0 p st f args0 bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YC root start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(beacon_low_words_hold input ctxt s0 k high D U0 P0 Seeds)as BeaconLow.
pose proof(Yk46 input ctxt s0 k high D U0 P0 Seeds)as Inputs.
destruct list_after_requests as(N0&N1&N2&N3&N4&N5&N6&N7&N8&N9).
destruct(request_entry_low input ctxt s0 k high D U0 P0 Seeds Txs BeaconLow TxLow b list_site caller _[]Rb L Here Tc N0 N1 N2 N3 N4 N5 N6 N7 N8)
as(Entered&w&bo&arr&pl&rows&n&bs&cell& (Plb&Places&_) &Rw& (Cw&LowW) &Lw).
pose proof Places as(_&_&_&_&_&_&CellBs&_&KeyLo&BlockLow).
change request_site with(Seq YAo YyC)in Lw,Rw.
destruct(YKL _ _ _ _ _ _ _ Lw Here N9)as(y&Req&Ly).
assert(Rroot:reached YaV b YAo w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Rb Rroot)as Rq.
pose proof(path_mapped _ _ _ _ M Rq)as Mw.
destruct(YbC _ _ _ _ _ Req Logic.I)as(vs1&pc1&ls1&rt1&rv1&mid&Vals1&Look1&Body1&_&Ey).
assert(Fr:FLOOKUP Yi(strlit "process_general_purpose_requests")=Some([],(Yh1,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mw)Fr Look1)as ->.
assert(Entry1:QJ.entry_call w(strlit "process_general_purpose_requests")[]Yh1 ls1 rt1)
by(exists vs1;exact(conj Vals1(conj Look1(YkC _ _ _ _ Req)))).
pose proof(YbK _ _ _ _ _ _ _ _ _ Rroot(conj eq_refl eq_refl)Entry1)as Act1.
pose proof(Qvs.count_frame start bo arr pl rows n bs cell BlockLow KeyLo w(set_locals ls1(dec_clock w))Mw eq_refl Cw)as(Se&Ze).
pose proof(proj1(proj1 Se))as(_& (i&h&key&log&o&tab&_&_&Log&_&_&_&LogBo&_) &_).
pose proof(list_site_state y caller list_site[]Ly Here)as ->.
assert(Tm:high+1<=clock mid)by(rewrite Ey in Tc;exact Tc).
pose proof Places as(b1&Rb1&_&Ws0&Bsb&_).
pose proof(YfG start b b1(proj1 M)Rb Rb1)as<-.
destruct(witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws0 Bsb Entered)as(Room&Top).
destruct(Yk4N input ctxt s0 k high b _ mid rv1 bo arr pl rows n bs cell log(w2n cell+24)D U0 P0 Seeds Inputs Places Rb
Act1 Body1 Tm ltac:(lia)Top Ze Se Log)as(Sm&Keep).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rb Act1))as Me.
pose proof(YQ _ _ _ _ Body1 Me)as Mm.
pose proof(Yj45 start mid y bo arr pl rows n bs cell KeyLo Mm ltac:(rewrite Ey;reflexivity)Sm)as Sy.
assert(LowM:low_kept start cell b mid).
{ refine(low_kept_trans start b _ mid cell LowW _);intros a Spot Le;exact(Keep a(proj1 Spot)ltac:(lia)). }
assert(Journal:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(journal_run Yh1 _ mid _(proj1 Me)ltac:(vm_compute;reflexivity)Body1);exact Log. }
assert(Whole:YiN start mid).
{ destruct(ProofBatch0152.QdGT.YfDk Yh1 ltac:(right;right;now left))as(_&_&_&C4&C5).
pose proof Sm as((CatM&_&LinkM&_) &_).
refine(Yk4S input ctxt s0 k b high _ mid Yh1 rv1 bo arr pl rows n bs cell cell D U P Rb Entered Act1 Body1 C4 C5 Ws0 LowM _ CatM LinkM).
exact(Yk4R input ctxt s0 k(high+1)YAo w _[]Yh1 ls1 rv1 mid D U P Rq(conj eq_refl eq_refl)
ltac:(right;right;now left)(Yn _ _ _ _ _ _ Rb Act1)ltac:(right;right;now left)Body1 Tm). }
exists bo,arr,pl,rows,n,bs,cell,log;split;[exact Entered|split;[exact Ws0|split;[exact Bsb|split;[exact Plb|split;[exact CellBs|split;[|split;[|split;[exact LogBo|split]]]]]]]].
- exact(proj1(proj1 Sy)).
- rewrite Ey;exact Journal.
- rewrite Ey;exact LowM.
- rewrite Ey;split;[exact(Yth start mid(set_locals(locals w)mid)eq_refl Whole)|rewrite<-Ey;exact Sy].
Qed.
End Qdzs.

Module Qdzt.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Lia.
Import QG Qaa Qau Qaj Qaf QJ QT QaM Qai Qcn Qde QN QQ Qb5 QeA QjS QvQ Qagv QlU QvD QAk.

Import Qkx QMQ QdGe.

Import QdHW QdIV QdIW.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QL1 Qb5 QT Qcc Qai QJ QeW Qaa QN QG Qlr.
Import words.
Import Q6V QG Qahk QqF QrW Qa9 Qah QQ Qaf QJ QN QT QU Qlr Qanu Qana QuS QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qcc Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbD QU QaY.

Import Qbx QjY Qaz Qdn QiB Qc1 Qb1 Qca QaV QBs Qu0 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 Qb0W QcSi QaA Ql7 Qjg QhF QBA QY Qks QvT Qbh QDQ QaH QQ QaL Qdk Qe3 Qmb Qab Qbn Qjs Qf8 QJ Qac Qag QZT Q7i QcW Qfc Qaa QN Qad Qbp QcL.
Import Base.
Import Qau Q7i QcSq QiW Qjg Qch QBA Qar QjP QY Qks Qan Qbh QDQ QaN QwM Qa8 QSH Qe3 Qmb Qaf Qcd Qfc Qas Qaz Qbi Qae QU QaG Qak QaK QaE Qat Qg7 Qyh QbZ Qbn QaV QZT Qbp QgN Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Import HostMemory.
Import pan_commonProps.
Import Ql7 QhF QpV QcT3 QcW Qbo Qfd QcT0 QcT4 Qck QYW QcT9 QTN QZn QNF Q4x Qdf QbR Qj5 Qkp Qes Qmt QL1 QND Qfe Qlr Qdq Qb0V Qc8 QL2 Qpf QOv QNV Qd7 QbA QOn Qrx Qje.


Import QcZs Qcah Qp7 Qkt Qvd Qr3 QuN QrT Qb9 Qcai Q8v Qee QVY Qsl QfJ Qcj QMh Q5S QcbQ QcbP QcbO QcbF QcbG Qdr Qv3 QpL QcZv QcbT Qq6 QcbS QcbN Qwv QaS QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y QAb QzO QBE QuM Q5x QeG Qq8 QnJ QaA Qb6 Qfn Q8T QbV Qar QdC Qcc Qfy QeW QrB Q2S Qca5 Qrz Qmq Qiv Qlg QdD Qj1 QkC QkK QcJ Qcf Qfc QhQ QbO Qct Q6X Qwy Q2A QsR Qra QbG Qd0 Qov QaI Qia QV6 QcTV QvL QfT Qcba QcbX QcbY QcbZ QdV QlD QmF QdA Qcbc Qcc0 Qm7.

Import QcZI QMf Qcc7 Q6Q Qie Qcc2 QcZO Qaq Qcc8 QccS QccR Qccc Qccl Qcd2 QLx QcZz QrH QrG Qca7 QcL Q84 QmL QlG Qca3 QrU QqX Qjf Qlq QkO Qcd3 Qcaf Qs9 QcM QcYr QYs Qoi QYt QcTT QH7 QT9 Qcd4 Qu6 QCt QcP1 QL6 QwT Qma Qj6 Qji.

Import Ql9.

Import QL9 Qk1 QN6 Quj QwM Qg7 QgH QPK Qt7 QI2 Qbg Q1l Qiu QbNp Qmi QLE Quh Qxm QgN.

Import QQN Q9U QbM0 Q6a QiW QZL QkT QoB.

Import QPD QCB Q7e Q9T Qm5 QaC Qa8 Q45 QdF Qaz Qby Q1R QnT Q98 QzM QAU Qcw QQx Q4y.




Import QXw Qq0 QdW QbDU QbAT QbAQ QjH Qe8 QbAS Qb7 QqR.

Import Qjt Qa2 Q1g QX7 QwJ QlL QcH QdP QV8 Qj3 Q81 QbPu QLR.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QaO QaU QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 Qjy QjU QNg Q6b Qiy QqT.

Import QDx Q2u Q2I QVk.

Import QbT QbDl QUf.


Import QGQ Qrb QwR QwY Qd3 QnO QBk QHS QNm QA5 QtM Qgy QLg.

Import QHT QO6 Q4T Qkn QKL QWo QBR Q9s QCm Qju QUl Qgn QCp QbDc Qjv Qqi Qi8 QEm Q4W QbDd QbDe QbDf QRi QbDg QbDj.

Import Q2p.

Import QbPO Qx9 QH5 QrL QbPd Q7f QbPv.

Import Qxl QvQ Qro QyA QmU Qew Q2z QbPT QbPU QbPV QwL QkA QbPS Qis QjC QjJ QjS QsH QeA Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 QQj Qmp QmD Qxv Qqv QNs QNJ Q89 QoH Qd9 QeC.

Import QoS Qde Qr7 Qep Q3r Qcm QnX Qvf Qwo Qh9 QAC QMS QuA Qy3 Qnc Qqm QJp Qk2 QqA QIT QFQ Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 Qqt QoW.



Import QpO.


Import Qhq.


Import Qpt Qce QCI QjB QbX Qrg Qcx QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB Qc4 QvX Qd1 QeF Qeo Qbq Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm QpC Qgl QhR QwW QBz Qmd QiG Qog QqM Ql5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QbF QnE QbI QCg Qqa QtD QEr QDF QCq QbZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qas Qa5 Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk.

Import QGT QjE Qf5 QBp QoU Qk5 Qbr QkG QEN QbU Qpa QEa Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf Qdg QbB.

Import QFh QdO QqN Qab Qnh Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qta Qwr QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY Q6r Qcy.


Import QaF4 QjD Qor Qda QlN Qbu QVF Qdv Q8r.

Import QeS QnF Qdo QbK.

Import Qgh QlM Qh6 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import QnG Qot QpZ Qo1 QaN QlX QoD Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.

Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 Qi5 Qsa QbQ3 Qsb QbQ4 QiR Qqk QbQ5 QbQ6 QbQ7 QUM Qlx QCZ QE0 QTj QoC Q0m.

Import QKL QagK QaqN Quh QaqP QadP QadO Qa9R.



Import QxW QV9 QVu QIu QGi QBl QpC QPs QI8 Qwf Qxq.

Import QIg QNf Qcv QiY QjX QfM QcT Qk8 QWp QbRD QCt QbRE Qcn QBK QyA Qh9 Qix Qnm QlQ Qdn QbC QaY QaM QDk QEW QaK8 QEX QXJ QfW Quj Qiy Ql9 Qjy Qyn QkN.

Import QX0 Qk4 QQt QFo Qgp.

Import Q1G Qnc.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a QbK QYn QX3.


Import QBu Qwr Qsg QxS QGE Qvf Qfa Qta QBW QBX QFt QGd QjQ Qye QiN Qdh.

Import QGx QIs QzB Qxi QqN QdO.


Import Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH Q2P QJA QKS Q3q QTe Qnu Q4a QaS Qmy QYO Q3T Qyy QZ4 Q4l QYC QLE QTJ QDa QLI Qf0 Q2f.

Import QdH QQC QSo Qmw QUU QU7 QSy QVb QSp QAC QA5 QtM Qi8 Qqi QBk QoN QgA Qqx QAY QuA Q8x.


Import QwT Qma Qj6 Qji QcO Qro QW4 QYE QAf Qh7 Qkn Qqm QKE Qrv Qzj QqV QayX QaMf QTG QWx QTp QakF QRK QOe QwB QQ5 QQF QC0 QDz QSR Q93 QS2 Qkk Qsk Qwk.

Import QWN Qy3 QbDZ QbbO QvS QbNi QbrY Qbfr QbiB QU2 QUD QRh QBM QbrZ QyU QBj Q87 Qbro.

Import Q5o Q6B QEk Qb9z Qb9w QzA QAw Q9f QRG Q2e QPV Qy0 QsJ QiP Q9K Q4n Qy8 QbQf QLD Qbi Qe7 QLn QkP Qi4 Qdg Qt4 Qvr Qc4 QjT QbB Qkt QPH QAu Qru Qjk Qiv QmG QDr QzR Q1K Qxf Qke QqH QXV Q6W Qr2 QwP QwH QMa QWY QCN Qgw Qj8 Qff QtZ QbP Qu5 QVE QwN.
Import Q3H BBCopy.
Import QSW Qyx Qyr QWE QQZ Qqn Qkw.

Import Qpm Qnk QcA QgL Q6P Qsu QpW Qsz QeI Qgr QaI Qmc QkE Qas QWR QgF Qjl Qfb Qid QjA Qb3 Qkb QdX Q1p QGL QIQ QVN QMM Q3y QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR Q8V QVd Qwg QbQJ Qa9e Qbrd Qyg Q2t QA9 Qbre Qd9 QbY Qjv Qwj QF9 QFR.

Import QbO Qbv Qai QbH QmA QYB QgV QjW Qde QNo QgS QY8 Qco Qjw Qgj Qc6 Qdp Qjn QZl Qdb QA4 QvJ QmW QcI Qzo Qaj Qau Q0t Qpx Qi1 Qfc Qvn Qeh Qmb QNE QJ7 QyC QnP Q0e Q5p QdG Qdk Qrq QSU QbQ QPJ QrA QTh QTk QE7 Qf8 QEg Q15 Qfu Qaab Qky QbD Qbl QL8 Qn4 QiB QgB QO8 QZX QtT QBJ Qbo Qo0 QdI Qabv QcN QeT QVW QcC Qqr Qlt QhR QgD Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qcp QhE Qacw QeP Qbj QkB QDO Qd3 QFZ QBF QaK Qpe Q7V QN5 QUw QdT QRn QaG.

Import Qcd5 Qb8W Qcd6 QOt Qb8V QbQI Ql5 Q7R Q6z QHJ Q2g Qan Qbfw Qbrq Qbrf Qbrg Qt7.

Import QpO QJB QcK.

Import Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QbR QfN QbM Qn5 QJN QbQt QOb Qb9q QUL QcZa QcZb QeN Qba Qgn Qd8 QcZZ QcZe Qm0 QvX Qrj Qxx QRa Qpd Qcg QwY QUs QbbN Qbrp Qbrc QcZf Qbft QcQd QbT QbQ8 Q7a Q5J Qb6 QHg Qqp Qb8 QcZ QcZc QcQ3 Qkm Q7b QcQR QcQU Q82 QcQ4 Q3a Qaz Qct Qfv QRv Qkz QaQ Q4A QjD QQO Q8s QZq QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QbAX Q78 Q9e QMu QhT QRb.

Import QbQS QQF QPh.


Import QSR QDz QBj Qd8 Qqg QQ5 QE9 Ql3 QiY QfO Qcq QaS QHY.

Import QkF QcW QdB Qlu Qf4 QjR QeF Qkf Qj7 QkW Qd4 QiV.
Import Qui QpU Que RunInvCont.
Import Qon Qum Qh2 Qtb.




Import QEO QBy QbO QFj Qdx QcG QcY Qcs Qft QHz QDR QG4 QHm Qxz QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 QaM Qva Qbl Qt1 Qdp Qih QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qq2 QfW Qdu QfC QEd QDC QbE QgN QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf QsS QyZ QC3 Qh8 QD4 QEx QGM Qdt Qgw QsK QoV Qpr QkY QbZ Qmp Qd9 QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QvU.
Import QAH QB3 QEC QF4 QGo LowCells QGr QGs QF5 QF8 QiU.
Import QFE QGF QFy Qi1 QAW QG3 Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qb1 Qaz QgZ Qfd Qkd QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR QiM QCr Qwk QCQ Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 Qdb Qfs Qf1 Qa7 QcT QbQ QdS QeK Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qf7 Qgg Qj0 QgK QlK QdE QuS QHG QnS QG9 Qv2 Qh3 QHE QIh QIx QIa QJq QJX QIO QJw QJy QJY QJz QJ9 Qnd QKk QJx QJW QJ3 Qmi QJi QJh QJV QiT Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QdY Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QyX QjW Qw0 QxT QfM Qyu QxD QyY QzN QAr QIm QIt QID QkQ QIv QI4 QJ4 Qi2 QJE QKi Qb7 QgH Qfa Qc5 QcI QlR Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul QKB QJF QIY QH2 QHO QHb QGn QHx Qtw Qow QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ Qjp QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qm9 QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QAK QDp QDD QDE QDL QDc QDd QKF.

Import Qx8 Qxt QwX QuC QFU QKN QKu Qqh Qor QqD QKl QE2 QGc QKc QKU QxC QH4 Qos QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QzP QKR QKX QJH QK7 QEI QLc QKY Qkq Qdj QoT QsT Qm4 QdM Qlw Qej Qec Qqu.

Import QAE QiZ QdI QjV.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD QcA Qc0 ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT.

Import Qde Qcn QrV Qau.



Import Q8g Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QaV QbQl QbQn Q29 QuU Qnm Qab QaJ Qdn QbC Qaj QpG Qqc Qah Qce QkB QQa QyA QaJs QlQ QU Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu Qag QEW QOa QbF.

Import Qpt Qbu QbX Qrg QDk Qkn QSx QCI QadJ QaU Qji QbI Qay Qdh Qac QaD QbL QeZ Qd1 QnV Qjo Qep Qps Qy8 Qb4 Qat QaE QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe QT QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qbi QaP Qak QaG QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS Qbz Qj6 Q0m QcO Qcm QiN QAY QwT Q3k QbKl QjD QRn Q6B Qcd7 Qcd8 Qbn Qh7 QZ QbP Qqi Qjv Qgn Qi8 QbrF Qnp Qga QcZ Qyn QbrG Qqp Qap Qae Qb3 Qqx Qcg QfA Qdg QY QgA Qc4 QaX Qbe QbY QaF QbB Qa4 QaL QJ Qba QbrH Qr9 Q5o QJR Qw1 Q4O QeC QuT QAi Q0n Qai Qer Qew QdK Qaa QN QZr QwO QBQ QjM QG Qil QlU.

Import QrL Qah QbZ Qda Qci QdO Qd9 Qce Qjt QlN QjU QmU QqQ Qiy QoB Qq5 QbI QaU QbT Qns Qdk Qk1 Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qs2 Qua QjM QvK Qu7 QpI Qil Quk Qvh Qvc QtU QvM QvO QvR Qrt QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai Qdg QjL Qn2 Qnp Qga Qhl.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QkR QvY QvZ.
Import Qjk QBQ Q1r.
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
Import Qk0 QkN QmY QuT QvQ QjC Qt4 Qvr Qb5f QAi QPB QeA QjT Qcn QjS QjJ Qyb QwL Qis QwO QjM Qxl Qru Qwo Qnh QuP Qil Q7j QCV Qri Qcdg QQE QCy QNU.



Import QcJU QcJN Qcdq Qcdi QyG.


Import Qjk QJl Q1r QrQ QhA Qw1 Q52 Qcnx Qcny Qcnz Qco0 Qwi Qco1 Qco2 QkR Qcnw Q4O Qco3 QH0 QJt.

Import QcYW QbM Qpu QPH Qfn QaA QeC QfY QiF Qb8 QhB QdC Qh0 QaJ QaX Qbe QoH Qa4 Qcm Qcu Qer Qew QdK QtQ QuG Qov Qjf Qso QqW QuQ Qu8 QkC Qcy QaR Qct QtO Qe4 Qsv Qq6 QrS QrT QfA QcQ1 Q7h Qzg QHC Qs6 Qid QcQt Q5n Qiv QiN Qjv Qdg Qkm QaE QlZ QoN QbP Qba QnY Qat Qc4 QMk QoM QLB QsR Qv0 QdD Q2S Qmq Qra QcVg QV6 Q2A Qp7 Qwy Qd0 Qlg QMf QbG Qd1 QcZF QbY QcVE Qtx QZH QeN Qj6 Qcx Qix QoR Qv8 QlD QrG Qm7 Qia QrH.
Import BBCopy.
Import Qe7 Qr3 Qlq QuV QrB QjL Qga Qhl QbB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm QcO Qkt QkO Qv5 Qv1 Qwa QuI Quv Qur Qut QCM Qant Q49 Q6L Qie Qj1 QkK QcJ QhQ QL2 Q9g Qgx Qcd4.


Import QRr QLh QbXE QcBo Qc2u QbWY Qcd9 QIW QpN Qug Qca QcHC QZQ QpR QqU QWP Qaz QcHF QcHJ QSE Qlr Q9a Q6O Qc2t Q4B QFP QcH7 QlU Qcdr QiK QHa Qzk Qcdv Qcdu QXF Qcf Q9Y Q7z QcC1 QUA.

Import QcoV Qt2 Q5x Qcgg QcpF.

Import Qm8 QT9 QcoG Q53 Q6R QcoH QcoI QcoJ QkG.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QmL QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.

Import Qby Qa1 QaT Qaj Qau QaB.


Import QgB.

Import QcB.

Import QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QVP QVI QZR QMJ Q00 Q0M Qh8 Q1n QVr QeQ Qwt Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qlz QgE Qbt QaO QuB QT Qah QU Qcc Qan QQ Qaf QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QoG Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qol Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcdz Qoi Qq8 QLx QnJ QeG QZE QaL QaF.

Import QtL Qcom Qc5U Qkx QTM QRd QMx QxN Qev QLW Qdw QIb QIM Qpp QM0 Qc1 Qb0 Qrm QmK Qea QTl Qv9 QcoN Qb1L QCA QfP QNh QcoO Q1j QQ3 Qcos Qvs QcpG.

Import QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.


Import QjY QEV Qwt QuB QIM Q2j Qcoq Qeq Qe0 Qfh QcU Qdu QdN Qa9 Qf2 QbH QfC Qa1 QbC Qf1 Qdi QeB Qbx Qa7 Qd2 Qdp Qc6 Qaw Qak Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 Qf9 Qbl QcS Qag Qge QaY Q7I Qgt QeD Qdw Qdq QaYE QPl Qc1 QaYK QaNR QaYb QmK.

Import QaYd Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2b QaZJ Qhc QaXx Qbf Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2V Qc2X Qc2l Qc2r QuX Qc2k QSG.


Import Qfs Qgx Qbk QaT.

Import QlS Qcp QY Qbj QjI QeP Qa5.

Import QbOV Qb1 QcR Qem Qaz Qkp QaO QU QaV Qdb Qay QbV Qaj QRp QS0 QeQ QDi Qjw QVr QbPG QbPH QfQ QfM Qsh Qbv QbX Qbu Qcv Qcs Qqh Qor QqD Qao Qla Qlm Qax Qaa QvE QMm QiO QyH QqZ Qql Qj2 QcT QFN Qam Qcb Ql3 QcY Qey Qgc QdR Qow QcG Qdx QiY Qgi QbOW Qang QsH QvQ Qcq Qft QfO QbN QanZ QanY QUg Qdf QbR Qje QdV Qd7 Qmt Qre Qcr QNB QF7 QmP QJ QaM Qac Qek QaK QQ QG QN QT Qaf Qab Qae Qdv Qby Qd6 QaS Qq4 QkZ QMB Qbb Qbd QbQ QaQ QaI QkI Qg6 Qcu5 Qcu7 QcsF QcGy Q9Y QMY Qc5U Q6O Qcc Qnl Qic Qas Qad QbOX QdGJ QdGM Qc2m Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qc2i Qcos QQ3 Qcor QdD QCA QdGR QdGS Qcty QcuB QcuC QdG4 QdG6 QdG7 QdG8 QdGI.
Import QiK Qcov Qv9 Qcot Qb5 Qev QhV Qco QbO Qaq QZ Qan QdE QcB QlK ProtectedGlobal Q3Q Qjb Qh8.
Import QcoN Qb1L Qc2s Qc2W Qc2f Qa2 QcpG QtL Q1j Qrm QWh QUC QCv Qvs Qkx QuY QTl Qlr QdGN QdG2 QdGT Qav Qcz Qai Qkh Qau QeA QaN QtS QOJ QanM QanX Qeu QanP QanN QanO QanS QjS QanT QanR QuS Qana QaH QdGL QdGP QdGQ QdGU QdGV QdGd QdGO Qah QdHQ QdHA QdHW QdHU QdIS.


Import QdNf QdNg QdLp QsD Qa5j QdDH QaqI QsH Qas QaI QnM Qb8p QlS QaS QIZ Qan1 QaoO QaqC Qg6 QanR Qaku Qao2 QsT Qdz QdIi QdIX QdIW QdoN QdNh QLp QiJ Qfm QeO QeM QeW QCv QtL Qol QhF Qdzs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YlzY(y:S)(top:N)(s:S):=forall a,88<=w2n a ->w2n a+8<=top ->memory s a=memory y a.
Definition YlzZ(start en:S):Prop:=exists ws bs upper hi,Ycd en ws bs/\FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
Ya9 start ws/\hi<=w2n ws/\w2n bs+80<=w2n upper/\w2n upper<=w2n Yz/\YaJ(w2n bs)(globals en) /\Ykoo en upper hi.
Theorem Ylza input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YLM start ->YgD start ->
(forall b,reached QG.entry_call start YaV b ->YlC YaV b(YiN start)YduY) ->
forall en,reached QG.entry_call start replay en ->1<=clock en ->YlzZ start en.
Proof.
intros D start Meter Runs Pairs Frames en Re Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YgW start M Base(YgY _(proj1 M)Pairs))as(U&P).
assert(Lift:forall c,YD QG.entry_call start c/\YC QG.entry_call start c).
{ intro c;split.
- intros p st f args bd ls sh Full R Call Entry Time A0;exact(U p st f args bd ls sh Full R Call Entry ltac:(lia)A0).
- intros tag st scratch frame R Time X Y;exact(P tag st scratch frame R ltac:(lia)X Y). }
destruct(Runs 0(N.le_0_l _)(proj1(Lift(0+1)))(proj2(Lift(0+1))))as(Txs&_).
pose proof(proj2(proj2(Yk4j input ctxt s0 k 0 D Meter Lift))(N.le_0_l _))as Seeds.
pose proof(YkEa input ctxt s0 k D Meter Runs Lift)as TxLow.
pose proof(YkFI input ctxt s0 k D Pairs Meter Runs)as Lists.
destruct(Lift 1)as(U1&P1).
 
destruct(Ydtn start en(proj1 M)Re)as(e&site&caller&args&ls&rt&Block&At&Here&Enter&Een).
destruct(Ydtj e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before0&Beacon&Rs&Prefix0&End0).
pose proof(Yn _ _ _ _ _ _ Block Beacon)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
assert(L:lreach YaV b site caller)by exact(ProofBatch0064.QamL.lreach_compose _ _ _ _ _ _(YCp _ _ _ _ _ Prefix0)End0).
destruct before_root_checked as(Mark1&Mark2&Checked&Phrase).
destruct(Yyh list_mark(strlit "compute_state_root")YaV list_site b caller site args Mark1 L Here)as(y&PathY&Ly).
pose proof(YCp _ _ _ _ _ PathY)as Lb.
pose proof(Yn _ _ _ _ _ _ Rb(Yac _ _ _ _ Lb))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
assert(Alive:1<=clock caller).
{ destruct Enter as(vs&_&_&A);lia. }
assert(Tc:1+1<=clock caller)by(rewrite Een in Cut;change(1<=clock caller-1)in Cut;lia).
assert(Ty:1+1<=clock y)by(pose proof(YaE _ _ _ _(Yac _ _ _ _ Ly));lia).
 
destruct(Ydz1 input ctxt s0 k en D Re U P Frames)
as(ws&lo&hi&bs&storage&upper&cache&H&Al&Lim&Out&Placed&Gap&Layout).
pose proof Layout as(F1&F2&F3&F4&F5&Ws&F7&Bs&F9&_).
 
destruct(YlzX input ctxt s0 k 1 b y D U1 P1 Seeds Txs TxLow Rb Lb Ty)
as(bo&arr&pl&rows&n&bs1&cell&log&_&Ws0&Bs0&_&_&Cat&Log&_&_&_& ((_& (hp0&world&item&Hp0&Works&Live&Forest&_) &_) &_)).
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yn _ _ _ _ _ _(Yac _ _ _ _ Lb)(Yac _ _ _ _ Ly))as Rcaller.
assert(E1:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals b)(strlit "ws")).
{ rewrite Een;exact(proj2(Yak _ _ QdIS.witness_name_kept_here _ _ _ _(proj1 Mb)(proj1(proj2 YTd))Rcaller)). }
assert(E2:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals b)(strlit "bs")).
{ rewrite Een;exact(proj2(Yak _ _ CBs _ _ _ _(proj1 Mb)(proj2(proj2 YTd))Rcaller)). }
assert(E3:FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals b)(strlit "ws"))
by exact(proj2(Yak _ _ QdIS.witness_name_kept_here _ _ _ _(proj1 Mb)(proj1(proj2 YTd))(Yac _ _ _ _ Lb))).
rewrite Bs,Bs0 in E2;injection E2 as<-.
pose proof Live as(Wy&Slot&_&Above&_).
rewrite Wy,<-E1,Ws in E3;injection E3 as ->.
pose proof Cat as((By&_) & (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&_&_& (Oc&_&_&Fd) &_) &_).
 
destruct(Yyh Ydth(strlit "compute_state_root")list_site Ydti y caller site args Mark2 Ly Here)as(before&Path&End).
pose proof(Yn _ _ _ _ _ _ Ry(Yac _ _ _ _(YCp _ _ _ _ _ Path)))as Rbefore.
pose proof(path_mapped _ _ _ _ M Rbefore)as Mbefore.
set(P0:=YlzY y(w2n bs+80)).
assert(Frame:forall s t:S,Yl t=Yl s ->P0 s ->P0 t).
{ intros s t E K a A B;refine(eq_trans _(K a A B));exact(f_equal(fun st:S=>memory st a)E). }
assert(Calls:YlC list_site y P0 YkES).
{ intros q u f xs body ls1 rt1 Lq Hq Allowed Eq z r Body Own.
unfold YkES in Allowed;apply Bool.orb_true_iff in Allowed as[G|G];apply bool_decide_spec in G;subst f.
- destruct(YkEV y q u xs Lq Hq)as(-> & -> & ->).
apply(Frame z(Yl z)eq_refl).
pose proof(QdHW.Y1n y _[]body ls1 rt1 listbody My Eq ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ry Hq Eq)as Rl.
set(low:=n2w(w2n log+YJ):word 64).
assert(Lw:w2n low=w2n log+YJ).
{ unfold low;rewrite w2n_n2w;apply N.mod_small.
pose proof Cat as(_& (i2&h2&k2&l2&o2&t2&_&_&J2&_&_&_&LogBo&_) &_).
rewrite Log in J2;injection J2 as<-;pose proof(w2n_lt bo);lia. }
pose proof(Lists y[]ls1 rt1 bs bo arr log low Rl Eq Ty By Oc(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Log Lw)as Ready.
intros a A B;exact(YkAp start y z ls1 r bo arr pl rows n bs cell low M Base Rl Body Cat Ready a(or_introl(conj A B))).
- exact(Ydtc list_site y P0 _ q u _ xs body ls1 rt1(proj1 My)
(Ydtz list_site y P0 8(proj1 My))Lq Hq validation_preserves_block_state Eq z r Body Own). }
assert(Before:P0 before).
{ apply(Frame(Yl before)before eq_refl).
refine(Ydte list_site y P0(fun _=>false)Ydth YkES _ _ _ _(proj1 My)_ Calls Path Checked(lr0 _ _)_).
- intros p No;discriminate No.
- exact(Frame y(Yl y)eq_refl(fun a _ _=>eq_refl)). }
rewrite Phrase in End.
destruct(Ydtm before caller site args replay ls rt Mbefore End Here Enter)as(upper0&_&_&_&_&Mem&_).
rewrite<-Een in Mem.
assert(Base88:88<=w2n YG)by(vm_compute;discriminate).
exists ws,bs,upper,hi;split;[|split;[exact Ws|split;[exact Bs|split;[exact Works|split;[exact F4|split;[exact F9|split;[exact F1|split;[exists cache;split;[exact H|lia]|]]]]]]]].
- destruct Forest as(l0&h0&Min&Fr);exists l0,h0;split;[exact Min|].
pose proof Fr as(tab1&bd&ki&li&ch&Slot1&Room1&_).
refine(Yrg y en ws bs l0 h0 tab1 Fr Slot1 _ _).
+destruct Slot as(_&Sl);unfold Yj in Sl;rewrite Sl in Slot1;injection Slot1 as<-;exact Above.
+pose proof(proj1 Works);intros a A B;rewrite Mem;apply Before;lia.
- exact(replay_is_quiet start en cache upper bs storage ws lo hi M Base(YZg input ctxt s0 k D)U P Pairs Re H Al Lim Out Placed Gap Layout).
Qed.
Theorem Ylzb:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall en,reached QG.entry_call start replay en ->1<=clock en ->YlzZ start en).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ YfK YkOC)))).
intros input ctxt s0 k(D& (_&Sites&_) & (Meter&Runs&_) & (_&_&_&_&Frames&_)).
exact(Ylza input ctxt s0 k D Meter Runs Sites Frames).
Qed.
End Qdzt.

Module Qdzu.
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
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW.

Import QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO Qf5 Quq Qb8 QiE QbF QdF QEu QId QD7 QZx Qax Qtr Qmf QAd QPO.
Import byte.
Import QjA QOL QOk Qiz QMb QDo QLy QhT QpP QdP Qbq Qbg QEh QDX QPG QKq QgZ QxE Qca Qa8 Qc8 QdW QzM Qs5 QN8 Qaq Qby QmE QOE QGf QPw QNc QMc QcZ QiU Qgp QoQ QiT Qkg Qxm QxW QQP Qbp QOM QPq QON QQ0 QI0 Qtz QbF QAU QPv QC1 QRz Qni QRA QRB QRw QRC QaW Quf QNa QOo Qbo QRO QRj QxJ QJk Qmi Qa3 Qmp Qao QaK QaG Qqy Qvu QB2.
Import QFa QSm Q2q Qqa Qk4 QO1 Q2R Qs3 QcI MessageFields.
Import Qaw Qa7 QeJ Qa6 QpC Qgl Qa1 QME Qya QQQ QBd QRy QPc QN7 QBY QeE Qke QQG QIG QEF QQA QSh QyR Qu4 Qm5 Qkb QA1 QC7 QbL QTP Qvk QTX QUe QTY QTZ QRW Qog Ql5 QaP QkQ Qup Qjh QtD QqM Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Q37 QbK Qiq QQ4 Qdo QfM QJ8 QQH QaN Qbr QbU QfI Qbu Qgs QaZ QuA Qbz QeY QNd QGw QhL QMT QnE Qux Qhh Qxg QNP QM1 Qka Qbh Qf5 Qrk QPN Qwn QDv QOO QmS Qkl Qbi QiE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QuE QpV Qto Qfb QnZ QjZ QqG QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ Qpu QjT Qzx Qwi Qgd QeI QdF QBH Qv8 QlD QrG QfT Qm7 QrH Qvd Qr3 QuN QrT Qfn QaA Qb8 QhB QdC QoH Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso QqW QuQ Qu8 Qtx Qj1 QkC QkK QhQ QtO Qsv Qq6 QrS QuV QrB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm Qkt Qae Qap QiP QfN Qu6 Qma Qj6 Qji Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj Qtt QU Qbm Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt QrQ Qe4 QtJ QoF QnX.
Import QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA.
Import QvY QvZ Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV QyO QTH QOr QjE Qce QC2 QkE Qb3 QyW QjV QAl Qzq.

Import QHM QD7 Q2k Qtr Qmf Qyd QAd QA3 Qk5 QEw Qax QXZ QNx.
Import Parameters SourceSemantics.
Import QbgK Qfb Qb3 Qan QaJ Qap QSs QFs Qaj QgF Quo QQ QbT Qbm Qab Qai QJ Qag Q9q QS8 QUG Qaa QN Qaq QkE QG Qae Qd0 QuY Qcr2 QAA Q0R Q7Y Qef QA1 Q5v QVg QaR QL3 QgL QGU Q1v QNx QA3 Qyd Qa2 Q4u QdnH QdnF Q62 Qah Qfy QhF Qjg Qcd QRe QcqS QcM.
Import ListNotations.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbSf Qva Qah QjD Qac QQ QY QT QN QaS Qel QaVH QaVG QbSg QDP QEI Qav Qae Qad Quf QHM QyW QnW Qaw QNj Qdp5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Definition Ylzc n:exp 64:=RField n(Var Local(strlit "leaf")).
Definition decode_args:list(exp 64):=[Ylzc 1;Ylzc 2;Var Local(strlit "a")].
Definition no_leaf:prog 64:=panLang.If(Cmp asm.Equal(Ylzc 0)(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 1)))panLang.Skip.
Example optional_parts:YFr=DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[Var Local(strlit "addr")]
(Seq no_leaf(DecCall(strlit "a")One(strlit "alloc")[panLang.Const(n2w 56)](Seq(panLang.Call(Some(None,None))(strlit "decode_account_from_leaf")decode_args)(panLang.Return(Var Local(strlit "a")))))).
Proof. vm_compute;reflexivity. Qed.
Definition Ylzd:=strlit "decode_account_from_leaf".
Lemma Ylze:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(YbVO,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma decode_table:FLOOKUP Yi Ylzd=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(leaf_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma three_words(v:panSem.v 64):shape_of v=Comb[One;One;One] ->exists a b c,v=panSem.RStruct[ValWord a;ValWord b;ValWord c].
Proof.
intro H;destruct v as[w|fs|nm fs];try discriminate H.
cbn[shape_of]in H.
destruct fs as[|x fs];[discriminate H|].
destruct fs as[|y fs];[discriminate H|].
destruct fs as[|z fs];[discriminate H|].
destruct fs as[|z2 fs];[|discriminate H].
cbn[List.map]in H.
assert(X:shape_of x=One/\shape_of y=One/\shape_of z=One)by(injection H as A B C;auto).
destruct X as(X&Y&Z).
destruct x as[[xw]| |],y as[[yw]| |],z as[[zw]| |];try discriminate X;try discriminate Y;try discriminate Z.
exists xw,yw,zw;reflexivity.
Qed.
Lemma Ylzf {F}(m t:state 64 F)present ptr len:FLOOKUP(locals m)(strlit "leaf")=Some(panSem.RStruct[ValWord present;ValWord ptr;ValWord len]) ->
evaluate(no_leaf,m)=(None,t) ->t=m/\present<>n2w 0.
Proof.
intros L E;unfold no_leaf in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
assert(G:eval m(Cmp asm.Equal(Ylzc 0)(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(present=n2w 0)then n2w 1 else n2w 0))).
{ unfold Ylzc;cbn[eval extra.OPT_MMAP];rewrite L;reflexivity. }
rewrite G in E;cbn[ValWord]in E.
destruct(bool_decide(present=n2w 0))eqn:P.
- assert(X:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by(apply Bool.negb_true_iff,Bool.not_true_iff_false;intro B;pose proof(f_equal w2n(proj1(bool_decide_spec _)B))as Bad;vm_compute in Bad;discriminate Bad).
rewrite X in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=? _)in E;discriminate E.
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-.
split;[reflexivity|intro B;pose proof(proj2(bool_decide_spec _)B)as Q;rewrite Q in P;discriminate P].
Qed.
Theorem Ylzg {F}(e c0:state 64 F)c x args b ls rt lo hi n:
mapped e ->YgHv e lo hi ->YaJ n(globals e) ->hi<=n ->
lreach YFr e c x ->YN c Ylzd args ->QJ.entry_call x Ylzd args b ls rt ->
Y8(set_locals ls(dec_clock x)) ->Yljy(set_locals ls(dec_clock x)).
Proof.
intros M Span(hp&Hp&Grow&Lim)Hi L Here En Ar.
rewrite optional_parts in L.
destruct(YmY _ _ _ _ _ _ _ _ L)as[(-> &_)|(lb&ll&lt&leaf&z&Enter&Run&Sh&Rest)];[destruct Here as(Bad&_);discriminate Bad|].
assert(Lb:lb=YbVO).
{ destruct Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk;unfold lookup_code in Lk;rewrite Ylze in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- _ _;reflexivity|discriminate Lk]. }
subst lb;destruct(three_words leaf Sh)as(present&ptr&len& ->).
set(m:=set_var(strlit "leaf")_ _)in Rest.
pose proof(YQ _ _ _ _ Run M)as Mz.
destruct(QdG2.YKL _ _ _ _ _ _ _ Rest Here eq_refl)as(t&Skip1&Rest1).
assert(Lf:FLOOKUP(locals m)(strlit "leaf")=Some(panSem.RStruct[ValWord present;ValWord ptr;ValWord len]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ylzf m t present ptr len Lf Skip1)as(-> &Present).
destruct(Span(set_locals ll(dec_clock e))z present ptr len eq_refl Run Present)as(_&Fit).
pose proof(YbVU _ _ hp _(proj1 M:code(set_locals ll(dec_clock e))=Yi)Hp Run)as Hz.
destruct(YmY _ _ _ _ _ _ _ _ Rest1)as[(-> &_)|(ab&al&at0&cell&w&Enter2&Alloc&_&Rest2)];[destruct Here as(Bad&_);discriminate Bad|].
destruct(YpX m _ _ _ _ _ _ _ _[ValWord(n2w 56)](proj1 Mz)Yew Enter2 eq_refl)as(-> & ->).
assert(N56:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w 56)]))(dec_clock m))(strlit "n")(n2w 56)).
{ unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Alloc with evaluate(_,?y)=_=>set(ae:=y)in*end.
destruct(YdT ae w _ _(proj1 Mz)N56 Alloc)as(q&Q&Space&Top& -> &_&Gw).
assert(q=hp)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord q))in Q;rewrite Hz in Q;injection Q as<-;reflexivity);subst q.
set(m2:=set_var(strlit "a")_ _)in Rest2.
assert(X:x=m2/\args=decode_args).
{ destruct(QdG2.lreach_seq _ _ _ _ _ _ _ Rest2 Here)as[A|(r&_&A)].
- destruct(YGK _ _ _ _ _ _ A)as(-> & ->);destruct Here as(_& <-);split;reflexivity.
- exfalso;pose proof(QdG2.Yk3A _ _ _ _ _ _ A Here)as Bad;vm_compute in Bad;discriminate Bad. }
destruct X as(-> & ->).
pose proof(YQ _ _ _ _ Alloc Mz)as Mw.
assert(Args:extra.OPT_MMAP(eval m2)decode_args=Some[ValWord ptr;ValWord len;ValWord hp]).
{ assert(A1:FLOOKUP(locals m2)(strlit "leaf")=Some(panSem.RStruct[ValWord present;ValWord ptr;ValWord len])).
{ unfold m2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lf. }
assert(A2:FLOOKUP(locals m2)(strlit "a")=Some(ValWord hp))by(unfold m2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold decode_args,Ylzc;cbn[extra.OPT_MMAP eval];rewrite A1,A2;reflexivity. }
destruct(YpX m2 _ _ _ _ _ _ _ _ _(proj1 Mw)decode_table En Args)as(_& ->).
destruct Ar as(h1&fp&sp&Ap&Oa).
exists h1,fp,sp,ptr,len;split;[exact Ap|split;[exact Oa|split;[|split]]].
- unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len) |+ (strlit "acct_out",ValWord hp))(strlit "p")=Some(ValWord ptr));rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len) |+ (strlit "acct_out",ValWord hp))(strlit "n")=Some(ValWord len));rewrite !FLOOKUP_UPDATE;reflexivity.
- pose proof(proj1 Ap)as H1;change(FLOOKUP(globals w)(strlit "heap_ptr")=Some(ValWord h1))in H1.
rewrite Gw,FLOOKUP_UPDATE in H1;destruct(decide _)in H1;[|contradiction];injection H1 as<-;specialize(Space Lim);lia.
Qed.
End Qdzu.

Module Qdzv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Lia.
Import QG Qaa Qau Qaj Qaf QJ QT QaM Qai Qcn Qde QN QQ Qb5 QeA QjS QvQ Qagv QlU QvD QAk.

Import Qkx QMQ QdGe.

Import QdHW QdIV QdIW.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QL1 Qb5 QT Qcc Qai QJ QeW Qaa QN QG Qlr.
Import words.
Import Q6V QG Qahk QqF QrW Qa9 Qah QQ Qaf QJ QN QT QU Qlr Qanu Qana QuS QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qcc Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbD QU QaY.

Import Qbx QjY Qaz Qdn QiB Qc1 Qb1 Qca QaV QBs Qu0 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 Qb0W QcSi QaA Ql7 Qjg QhF QBA QY Qks QvT Qbh QDQ QaH QQ QaL Qdk Qe3 Qmb Qab Qbn Qjs Qf8 QJ Qac Qag QZT Q7i QcW Qfc Qaa QN Qad Qbp QcL.
Import Base.
Import Qau Q7i QcSq QiW Qjg Qch QBA Qar QjP QY Qks Qan Qbh QDQ QaN QwM Qa8 QSH Qe3 Qmb Qaf Qcd Qfc Qas Qaz Qbi Qae QU QaG Qak QaK QaE Qat Qg7 Qyh QbZ Qbn QaV QZT Qbp QgN Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Import HostMemory.
Import pan_commonProps.
Import Ql7 QhF QpV QcT3 QcW Qbo Qfd QcT0 QcT4 Qck QYW QcT9 QTN QZn QNF Q4x Qdf QbR Qj5 Qkp Qes Qmt QL1 QND Qfe Qlr Qdq Qb0V Qc8 QL2 Qpf QOv QNV Qd7 QbA QOn Qrx Qje.


Import QcZs Qcah Qp7 Qkt Qvd Qr3 QuN QrT Qb9 Qcai Q8v Qee QVY Qsl QfJ Qcj QMh Q5S QcbQ QcbP QcbO QcbF QcbG Qdr Qv3 QpL QcZv QcbT Qq6 QcbS QcbN Qwv QaS QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y QAb QzO QBE QuM Q5x QeG Qq8 QnJ QaA Qb6 Qfn Q8T QbV Qar QdC Qcc Qfy QeW QrB Q2S Qca5 Qrz Qmq Qiv Qlg QdD Qj1 QkC QkK QcJ Qcf Qfc QhQ QbO Qct Q6X Qwy Q2A QsR Qra QbG Qd0 Qov QaI Qia QV6 QcTV QvL QfT Qcba QcbX QcbY QcbZ QdV QlD QmF QdA Qcbc Qcc0 Qm7.

Import QcZI QMf Qcc7 Q6Q Qie Qcc2 QcZO Qaq Qcc8 QccS QccR Qccc Qccl Qcd2 QLx QcZz QrH QrG Qca7 QcL Q84 QmL QlG Qca3 QrU QqX Qjf Qlq QkO Qcd3 Qcaf Qs9 QcM QcYr QYs Qoi QYt QcTT QH7 QT9 Qcd4 Qu6 QCt QcP1 QL6 QwT Qma Qj6 Qji.

Import Ql9.

Import QL9 Qk1 QN6 Quj QwM Qg7 QgH QPK Qt7 QI2 Qbg Q1l Qiu QbNp Qmi QLE Quh Qxm QgN.

Import QQN Q9U QbM0 Q6a QiW QZL QkT QoB.

Import QPD QCB Q7e Q9T Qm5 QaC Qa8 Q45 QdF Qaz Qby Q1R QnT Q98 QzM QAU Qcw QQx Q4y.




Import QXw Qq0 QdW QbDU QbAT QbAQ QjH Qe8 QbAS Qb7 QqR.

Import Qjt Qa2 Q1g QX7 QwJ QlL QcH QdP QV8 Qj3 Q81 QbPu QLR.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QaO QaU QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 Qjy QjU QNg Q6b Qiy QqT.

Import QDx Q2u Q2I QVk.

Import QbT QbDl QUf.


Import QGQ Qrb QwR QwY Qd3 QnO QBk QHS QNm QA5 QtM Qgy QLg.

Import QHT QO6 Q4T Qkn QKL QWo QBR Q9s QCm Qju QUl Qgn QCp QbDc Qjv Qqi Qi8 QEm Q4W QbDd QbDe QbDf QRi QbDg QbDj.

Import Q2p.

Import QbPO Qx9 QH5 QrL QbPd Q7f QbPv.

Import Qxl QvQ Qro QyA QmU Qew Q2z QbPT QbPU QbPV QwL QkA QbPS Qis QjC QjJ QjS QsH QeA Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 QQj Qmp QmD Qxv Qqv QNs QNJ Q89 QoH Qd9 QeC.

Import QoS Qde Qr7 Qep Q3r Qcm QnX Qvf Qwo Qh9 QAC QMS QuA Qy3 Qnc Qqm QJp Qk2 QqA QIT QFQ Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 Qqt QoW.



Import QpO.


Import Qhq.


Import Qpt Qce QCI QjB QbX Qrg Qcx QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB Qc4 QvX Qd1 QeF Qeo Qbq Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm QpC Qgl QhR QwW QBz Qmd QiG Qog QqM Ql5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QbF QnE QbI QCg Qqa QtD QEr QDF QCq QbZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qas Qa5 Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk.

Import QGT QjE Qf5 QBp QoU Qk5 Qbr QkG QEN QbU Qpa QEa Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf Qdg QbB.

Import QFh QdO QqN Qab Qnh Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qta Qwr QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY Q6r Qcy.


Import QaF4 QjD Qor Qda QlN Qbu QVF Qdv Q8r.

Import QeS QnF Qdo QbK.

Import Qgh QlM Qh6 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import QnG Qot QpZ Qo1 QaN QlX QoD Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.

Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 Qi5 Qsa QbQ3 Qsb QbQ4 QiR Qqk QbQ5 QbQ6 QbQ7 QUM Qlx QCZ QE0 QTj QoC Q0m.

Import QKL QagK QaqN Quh QaqP QadP QadO Qa9R.



Import QxW QV9 QVu QIu QGi QBl QpC QPs QI8 Qwf Qxq.

Import QIg QNf Qcv QiY QjX QfM QcT Qk8 QWp QbRD QCt QbRE Qcn QBK QyA Qh9 Qix Qnm QlQ Qdn QbC QaY QaM QDk QEW QaK8 QEX QXJ QfW Quj Qiy Ql9 Qjy Qyn QkN.

Import QX0 Qk4 QQt QFo Qgp.

Import Q1G Qnc.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a QbK QYn QX3.


Import QBu Qwr Qsg QxS QGE Qvf Qfa Qta QBW QBX QFt QGd QjQ Qye QiN Qdh.

Import QGx QIs QzB Qxi QqN QdO.


Import Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH Q2P QJA QKS Q3q QTe Qnu Q4a QaS Qmy QYO Q3T Qyy QZ4 Q4l QYC QLE QTJ QDa QLI Qf0 Q2f.

Import QdH QQC QSo Qmw QUU QU7 QSy QVb QSp QAC QA5 QtM Qi8 Qqi QBk QoN QgA Qqx QAY QuA Q8x.


Import QwT Qma Qj6 Qji QcO Qro QW4 QYE QAf Qh7 Qkn Qqm QKE Qrv Qzj QqV QayX QaMf QTG QWx QTp QakF QRK QOe QwB QQ5 QQF QC0 QDz QSR Q93 QS2 Qkk Qsk Qwk.

Import QWN Qy3 QbDZ QbbO QvS QbNi QbrY Qbfr QbiB QU2 QUD QRh QBM QbrZ QyU QBj Q87 Qbro.

Import Q5o Q6B QEk Qb9z Qb9w QzA QAw Q9f QRG Q2e QPV Qy0 QsJ QiP Q9K Q4n Qy8 QbQf QLD Qbi Qe7 QLn QkP Qi4 Qdg Qt4 Qvr Qc4 QjT QbB Qkt QPH QAu Qru Qjk Qiv QmG QDr QzR Q1K Qxf Qke QqH QXV Q6W Qr2 QwP QwH QMa QWY QCN Qgw Qj8 Qff QtZ QbP Qu5 QVE QwN.
Import Q3H BBCopy.
Import QSW Qyx Qyr QWE QQZ Qqn Qkw.

Import Qpm Qnk QcA QgL Q6P Qsu QpW Qsz QeI Qgr QaI Qmc QkE Qas QWR QgF Qjl Qfb Qid QjA Qb3 Qkb QdX Q1p QGL QIQ QVN QMM Q3y QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR Q8V QVd Qwg QbQJ Qa9e Qbrd Qyg Q2t QA9 Qbre Qd9 QbY Qjv Qwj QF9 QFR.

Import QbO Qbv Qai QbH QmA QYB QgV QjW Qde QNo QgS QY8 Qco Qjw Qgj Qc6 Qdp Qjn QZl Qdb QA4 QvJ QmW QcI Qzo Qaj Qau Q0t Qpx Qi1 Qfc Qvn Qeh Qmb QNE QJ7 QyC QnP Q0e Q5p QdG Qdk Qrq QSU QbQ QPJ QrA QTh QTk QE7 Qf8 QEg Q15 Qfu Qaab Qky QbD Qbl QL8 Qn4 QiB QgB QO8 QZX QtT QBJ Qbo Qo0 QdI Qabv QcN QeT QVW QcC Qqr Qlt QhR QgD Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qcp QhE Qacw QeP Qbj QkB QDO Qd3 QFZ QBF QaK Qpe Q7V QN5 QUw QdT QRn QaG.

Import Qcd5 Qb8W Qcd6 QOt Qb8V QbQI Ql5 Q7R Q6z QHJ Q2g Qan Qbfw Qbrq Qbrf Qbrg Qt7.

Import QpO QJB QcK.

Import Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QbR QfN QbM Qn5 QJN QbQt QOb Qb9q QUL QcZa QcZb QeN Qba Qgn Qd8 QcZZ QcZe Qm0 QvX Qrj Qxx QRa Qpd Qcg QwY QUs QbbN Qbrp Qbrc QcZf Qbft QcQd QbT QbQ8 Q7a Q5J Qb6 QHg Qqp Qb8 QcZ QcZc QcQ3 Qkm Q7b QcQR QcQU Q82 QcQ4 Q3a Qaz Qct Qfv QRv Qkz QaQ Q4A QjD QQO Q8s QZq QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QbAX Q78 Q9e QMu QhT QRb.

Import QbQS QQF QPh.


Import QSR QDz QBj Qd8 Qqg QQ5 QE9 Ql3 QiY QfO Qcq QaS QHY.

Import QkF QcW QdB Qlu Qf4 QjR QeF Qkf Qj7 QkW Qd4 QiV.
Import Qui QpU Que RunInvCont.
Import Qon Qum Qh2 Qtb.




Import QEO QBy QbO QFj Qdx QcG QcY Qcs Qft QHz QDR QG4 QHm Qxz QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 QaM Qva Qbl Qt1 Qdp Qih QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qq2 QfW Qdu QfC QEd QDC QbE QgN QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf QsS QyZ QC3 Qh8 QD4 QEx QGM Qdt Qgw QsK QoV Qpr QkY QbZ Qmp Qd9 QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QvU.
Import QAH QB3 QEC QF4 QGo LowCells QGr QGs QF5 QF8 QiU.
Import QFE QGF QFy Qi1 QAW QG3 Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qb1 Qaz QgZ Qfd Qkd QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR QiM QCr Qwk QCQ Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 Qdb Qfs Qf1 Qa7 QcT QbQ QdS QeK Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qf7 Qgg Qj0 QgK QlK QdE QuS QHG QnS QG9 Qv2 Qh3 QHE QIh QIx QIa QJq QJX QIO QJw QJy QJY QJz QJ9 Qnd QKk QJx QJW QJ3 Qmi QJi QJh QJV QiT Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QdY Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QyX QjW Qw0 QxT QfM Qyu QxD QyY QzN QAr QIm QIt QID QkQ QIv QI4 QJ4 Qi2 QJE QKi Qb7 QgH Qfa Qc5 QcI QlR Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul QKB QJF QIY QH2 QHO QHb QGn QHx Qtw Qow QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ Qjp QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qm9 QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QAK QDp QDD QDE QDL QDc QDd QKF.

Import Qx8 Qxt QwX QuC QFU QKN QKu Qqh Qor QqD QKl QE2 QGc QKc QKU QxC QH4 Qos QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QzP QKR QKX QJH QK7 QEI QLc QKY Qkq Qdj QoT QsT Qm4 QdM Qlw Qej Qec Qqu.

Import QAE QiZ QdI QjV.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD QcA Qc0 ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT.

Import Qde Qcn QrV Qau.



Import Q8g Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QaV QbQl QbQn Q29 QuU Qnm Qab QaJ Qdn QbC Qaj QpG Qqc Qah Qce QkB QQa QyA QaJs QlQ QU Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu Qag QEW QOa QbF.

Import Qpt Qbu QbX Qrg QDk Qkn QSx QCI QadJ QaU Qji QbI Qay Qdh Qac QaD QbL QeZ Qd1 QnV Qjo Qep Qps Qy8 Qb4 Qat QaE QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe QT QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qbi QaP Qak QaG QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS Qbz Qj6 Q0m QcO Qcm QiN QAY QwT Q3k QbKl QjD QRn Q6B Qcd7 Qcd8 Qbn Qh7 QZ QbP Qqi Qjv Qgn Qi8 QbrF Qnp Qga QcZ Qyn QbrG Qqp Qap Qae Qb3 Qqx Qcg QfA Qdg QY QgA Qc4 QaX Qbe QbY QaF QbB Qa4 QaL QJ Qba QbrH Qr9 Q5o QJR Qw1 Q4O QeC QuT QAi Q0n Qai Qer Qew QdK Qaa QN QZr QwO QBQ QjM QG Qil QlU.

Import QrL Qah QbZ Qda Qci QdO Qd9 Qce Qjt QlN QjU QmU QqQ Qiy QoB Qq5 QbI QaU QbT Qns Qdk Qk1 Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qs2 Qua QjM QvK Qu7 QpI Qil Quk Qvh Qvc QtU QvM QvO QvR Qrt QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai Qdg QjL Qn2 Qnp Qga Qhl.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QkR QvY QvZ.
Import Qjk QBQ Q1r.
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
Import Qk0 QkN QmY QuT QvQ QjC Qt4 Qvr Qb5f QAi QPB QeA QjT Qcn QjS QjJ Qyb QwL Qis QwO QjM Qxl Qru Qwo Qnh QuP Qil Q7j QCV Qri Qcdg QQE QCy QNU.



Import QcJU QcJN Qcdq Qcdi QyG.


Import Qjk QJl Q1r QrQ QhA Qw1 Q52 Qcnx Qcny Qcnz Qco0 Qwi Qco1 Qco2 QkR Qcnw Q4O Qco3 QH0 QJt.

Import QcYW QbM Qpu QPH Qfn QaA QeC QfY QiF Qb8 QhB QdC Qh0 QaJ QaX Qbe QoH Qa4 Qcm Qcu Qer Qew QdK QtQ QuG Qov Qjf Qso QqW QuQ Qu8 QkC Qcy QaR Qct QtO Qe4 Qsv Qq6 QrS QrT QfA QcQ1 Q7h Qzg QHC Qs6 Qid QcQt Q5n Qiv QiN Qjv Qdg Qkm QaE QlZ QoN QbP Qba QnY Qat Qc4 QMk QoM QLB QsR Qv0 QdD Q2S Qmq Qra QcVg QV6 Q2A Qp7 Qwy Qd0 Qlg QMf QbG Qd1 QcZF QbY QcVE Qtx QZH QeN Qj6 Qcx Qix QoR Qv8 QlD QrG Qm7 Qia QrH.
Import BBCopy.
Import Qe7 Qr3 Qlq QuV QrB QjL Qga Qhl QbB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm QcO Qkt QkO Qv5 Qv1 Qwa QuI Quv Qur Qut QCM Qant Q49 Q6L Qie Qj1 QkK QcJ QhQ QL2 Q9g Qgx Qcd4.


Import QRr QLh QbXE QcBo Qc2u QbWY Qcd9 QIW QpN Qug Qca QcHC QZQ QpR QqU QWP Qaz QcHF QcHJ QSE Qlr Q9a Q6O Qc2t Q4B QFP QcH7 QlU Qcdr QiK QHa Qzk Qcdv Qcdu QXF Qcf Q9Y Q7z QcC1 QUA.

Import QcoV Qt2 Q5x Qcgg QcpF.

Import Qm8 QT9 QcoG Q53 Q6R QcoH QcoI QcoJ QkG.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QmL QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.

Import Qby Qa1 QaT Qaj Qau QaB.


Import QgB.

Import QcB.

Import QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QVP QVI QZR QMJ Q00 Q0M Qh8 Q1n QVr QeQ Qwt Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qlz QgE Qbt QaO QuB QT Qah QU Qcc Qan QQ Qaf QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QoG Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qol Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcdz Qoi Qq8 QLx QnJ QeG QZE QaL QaF.

Import QtL Qcom Qc5U Qkx QTM QRd QMx QxN Qev QLW Qdw QIb QIM Qpp QM0 Qc1 Qb0 Qrm QmK Qea QTl Qv9 QcoN Qb1L QCA QfP QNh QcoO Q1j QQ3 Qcos Qvs QcpG.

Import QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.


Import QjY QEV Qwt QuB QIM Q2j Qcoq Qeq Qe0 Qfh QcU Qdu QdN Qa9 Qf2 QbH QfC Qa1 QbC Qf1 Qdi QeB Qbx Qa7 Qd2 Qdp Qc6 Qaw Qak Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 Qf9 Qbl QcS Qag Qge QaY Q7I Qgt QeD Qdw Qdq QaYE QPl Qc1 QaYK QaNR QaYb QmK.

Import QaYd Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2b QaZJ Qhc QaXx Qbf Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2V Qc2X Qc2l Qc2r QuX Qc2k QSG.


Import Qfs Qgx Qbk QaT.

Import QlS Qcp QY Qbj QjI QeP Qa5.

Import QbOV Qb1 QcR Qem Qaz Qkp QaO QU QaV Qdb Qay QbV Qaj QRp QS0 QeQ QDi Qjw QVr QbPG QbPH QfQ QfM Qsh Qbv QbX Qbu Qcv Qcs Qqh Qor QqD Qao Qla Qlm Qax Qaa QvE QMm QiO QyH QqZ Qql Qj2 QcT QFN Qam Qcb Ql3 QcY Qey Qgc QdR Qow QcG Qdx QiY Qgi QbOW Qang QsH QvQ Qcq Qft QfO QbN QanZ QanY QUg Qdf QbR Qje QdV Qd7 Qmt Qre Qcr QNB QF7 QmP QJ QaM Qac Qek QaK QQ QG QN QT Qaf Qab Qae Qdv Qby Qd6 QaS Qq4 QkZ QMB Qbb Qbd QbQ QaQ QaI QkI Qg6 Qcu5 Qcu7 QcsF QcGy Q9Y QMY Qc5U Q6O Qcc Qnl Qic Qas Qad QbOX QdGJ QdGM Qc2m Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qc2i Qcos QQ3 Qcor QdD QCA QdGR QdGS Qcty QcuB QcuC QdG4 QdG6 QdG7 QdG8 QdGI.
Import QiK Qcov Qv9 Qcot Qb5 Qev QhV Qco QbO Qaq QZ Qan QdE QcB QlK ProtectedGlobal Q3Q Qjb Qh8.
Import QcoN Qb1L Qc2s Qc2W Qc2f Qa2 QcpG QtL Q1j Qrm QWh QUC QCv Qvs Qkx QuY QTl Qlr QdGN QdG2 QdGT Qav Qcz Qai Qkh Qau QeA QaN QtS QOJ QanM QanX Qeu QanP QanN QanO QanS QjS QanT QanR QuS Qana QaH QdGL QdGP QdGQ QdGU QdGV QdGd QdGO Qah QdHQ QdHA QdHW QdHU QdIS.


Import QdNf QdNg QdLp QsD Qa5j QdDH QaqI QsH Qas QaI QnM Qb8p QlS QaS QIZ Qan1 QaoO QaqC Qg6 QanR Qaku Qao2 QsT Qdz QdIi QdIX QdIW QdoN QdNh QLp QiJ Qfm QeO QeM QeW QCv QtL Qol QhF Qdzs.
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
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW.

Import QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO Qf5 Quq Qb8 QiE QbF QdF QEu QId QD7 QZx Qax Qtr Qmf QAd QPO.
Import byte.
Import QjA QOL QOk Qiz QMb QDo QLy QhT QpP QdP Qbq Qbg QEh QDX QPG QKq QgZ QxE Qca Qa8 Qc8 QdW QzM Qs5 QN8 Qaq Qby QmE QOE QGf QPw QNc QMc QcZ QiU Qgp QoQ QiT Qkg Qxm QxW QQP Qbp QOM QPq QON QQ0 QI0 Qtz QbF QAU QPv QC1 QRz Qni QRA QRB QRw QRC QaW Quf QNa QOo Qbo QRO QRj QxJ QJk Qmi Qa3 Qmp Qao QaK QaG Qqy Qvu QB2.
Import QFa QSm Q2q Qqa Qk4 QO1 Q2R Qs3 QcI MessageFields.
Import Qaw Qa7 QeJ Qa6 QpC Qgl Qa1 QME Qya QQQ QBd QRy QPc QN7 QBY QeE Qke QQG QIG QEF QQA QSh QyR Qu4 Qm5 Qkb QA1 QC7 QbL QTP Qvk QTX QUe QTY QTZ QRW Qog Ql5 QaP QkQ Qup Qjh QtD QqM Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Q37 QbK Qiq QQ4 Qdo QfM QJ8 QQH QaN Qbr QbU QfI Qbu Qgs QaZ QuA Qbz QeY QNd QGw QhL QMT QnE Qux Qhh Qxg QNP QM1 Qka Qbh Qf5 Qrk QPN Qwn QDv QOO QmS Qkl Qbi QiE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QuE QpV Qto Qfb QnZ QjZ QqG QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ Qpu QjT Qzx Qwi Qgd QeI QdF QBH Qv8 QlD QrG QfT Qm7 QrH Qvd Qr3 QuN QrT Qfn QaA Qb8 QhB QdC QoH Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso QqW QuQ Qu8 Qtx Qj1 QkC QkK QhQ QtO Qsv Qq6 QrS QuV QrB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm Qkt Qae Qap QiP QfN Qu6 Qma Qj6 Qji Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj Qtt QU Qbm Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt QrQ Qe4 QtJ QoF QnX.
Import QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA.
Import QvY QvZ Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV QyO QTH QOr QjE Qce QC2 QkE Qb3 QyW QjV QAl Qzq.

Import QHM QD7 Q2k Qtr Qmf Qyd QAd QA3 Qk5 QEw Qax QXZ QNx.
Import Parameters SourceSemantics.
Import QbgK Qfb Qb3 Qan QaJ Qap QSs QFs Qaj QgF Quo QQ QbT Qbm Qab Qai QJ Qag Q9q QS8 QUG Qaa QN Qaq QkE QG Qae Qd0 QuY Qcr2 QAA Q0R Q7Y Qef QA1 Q5v QVg QaR QL3 QgL QGU Q1v QNx QA3 Qyd Qa2 Q4u QdnH QdnF Q62 Qah Qfy QhF Qjg Qcd QRe QcqS QcM.
Import ListNotations.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbSf Qva Qah QjD Qac QQ QY QT QN QaS Qel QaVH QaVG QbSg QDP QEI Qav Qae Qad Quf QHM QyW QnW Qaw QNj Qdp5.

Import QaO4 Qaks Qaku QdNh QdRS Qcz QlK QaWv QaWu QaWt QbSi QbNW QV5 QcD Qag QdnF QdnI QdoL QdoM Qdow Qdp5 Qdzt Qdzu QbSb QcR Q3L QNj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi source_work.
 
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation cacheb:=(Yh guestFn_cache_get_root).
Local Abbreviation rootb:=(Yh guestFn_ws_storage_root_of).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition decode_mark(p:prog 64):=match p with Dec a _ _(Dec b _ _ _)=>bool_decide(a=strlit "it")&&bool_decide(b=strlit "e")&&QdG2.mentions(strlit "memzero")p|_=>false end.
Definition Ylzh:list funname:=Eval vm_compute in Nat.iter 24 more_users[Ylzd].
Definition Ylzi f:=negb(in_list Ylzh f).
Definition Ylzj:list funname:=Eval vm_compute in List.filter Ylzi(List.map fst(functions guestAst)).
Definition three:=List.map strlit["cache_get_root";"ws_storage_root_of";"ws_get_account_optional"].
Example mark_closed:forallb(YaG decode_mark Ylzi)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mark_scopes:decode_mark leaf_body=true/\excludes_site decode_mark(fun f=>in_list three f||Ylzi f)replay=true/\
excludes_site decode_mark(fun f=>in_list[strlit "ws_storage_root_of"]f||Ylzi f)cacheb=true/\
excludes_site decode_mark(fun f=>in_list[strlit "ws_get_account_optional"]f||Ylzi f)rootb=true/\
excludes_site decode_mark(fun f=>in_list[Ylzd]f||Ylzi f)YFr=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example decode_once:forallb(YaG(fun p=>Ypv p leaf_body)(Quf.in_list Ylzj))(functions guestAst)=true/\
forallb(excludes_site(fun p=>Ypv p leaf_body)(Quf.in_list Ylzj))(YOq leaf_body)=true/\forallb(Quf.in_list Ylzj)(ep_callees leaf_body)=true/\Ypv leaf_body leaf_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Itself.
Local Opaque leaf_body functions Ylzj Ypv excludes_site YaG ep_callees YOq.
Lemma Ylzk {F}(y u:state 64 F):code y=Yi ->reached leaf_body y leaf_body u ->u=y.
Proof.
intros C At;destruct decode_once as(O1&O2&O3&O4).
pose proof(Yxe Ylzj leaf_body y leaf_body u O1 O2 O3 C At O4)as X;exact(proj2 X).
Qed.
End Itself.
Theorem decoder_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start leaf_body u ->Y8 u.
Proof.
intros M B U P Site.
refine(YkR decode_mark start u leaf_body 0 _ _ eq_refl eq_refl _ _ _ M B U P(proj1 mark_scopes)Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma one_name x f:in_list[x]f=true ->f=x.
Proof. unfold in_list;cbn[existsb];rewrite Bool.orb_false_r;intro H;symmetry;exact(proj1(bool_decide_spec _)H). Qed.
Lemma table_body {F}(x:state 64 F)f args b ls rt ps b0 r0:code x=Yi ->FLOOKUP Yi f=Some(ps,(b0,r0)) ->QJ.entry_call x f args b ls rt ->b=b0.
Proof. intros C D(vs&_&L&_);rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
 
Lemma Ylzl F:@Y1y F(strlit "htab_has").
Proof.
assert(A0:@read_env F(fun _=>false))by(intros f H;discriminate H).
assert(A1:@Y1y F(strlit "memeq"))by(eapply Ya8j;[vm_compute;reflexivity|exact A0|vm_compute;reflexivity]).
assert(A2:@Y1y F(strlit "htab_find_leaf")).
{ intros vs p ls sh Lk x y r C E.
assert(D:exists ps r0,FLOOKUP Yi(strlit "htab_find_leaf")=Some(ps,(Yh guestFn_htab_find_leaf,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);unfold lookup_code in Lk;rewrite D in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- _ _|discriminate Lk].
pose proof(Qoe.YyK x y r C E)as Q;exact(f_equal Yy Q). }
refine(Ya8j(in_list[strlit "memeq";strlit "htab_find_leaf"])_ _ _ _ _ _ _);[vm_compute;reflexivity| |vm_compute;reflexivity].
intros f H;unfold in_list in H;cbn[existsb]in H;apply Bool.orb_true_iff in H as[H|H];[apply(proj1(bool_decide_spec _))in H;subst f;exact A1|].
rewrite Bool.orb_false_r in H;apply(proj1(bool_decide_spec _))in H;subst f;exact A2.
Qed.
 
Lemma Ylzm:List.forallb(fun k=>keeps_key k past_start replay)Yvl=true/\Ye7 Yd3 YcV6 YcV7 YaV=false.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ylzn {F}p(s u:state 64 F)q:List.forallb(fun k=>keeps_key k past_start p)Yvl=true ->code s=Yi ->reached p s q u ->forall k,List.In k Yvl ->FLOOKUP(globals u)k=FLOOKUP(globals s)k.
Proof. intros Ok C At k I;exact(proj2(Yak k past_start(proj1(List.forallb_forall _ _)pins_closed k I)_ _ _ _ C(proj1(List.forallb_forall _ _)Ok k I)At)). Qed.
Theorem Ylzo input ctxt s0 k(en:S)ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start replay en ->Ya9 start ws ->
Yb4 en Yc8 Yc7 YG/\w2n YG<=w2n ws/\
exists nib,FLOOKUP(globals en)YaH=Some(ValWord nib) /\w2n nib+64<=w2n ws.
Proof.
intros D start Re(Fr&_&_&nib&Nb&Nw).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(Ydtn start en(proj1 M)Re)as(e&site&caller&args&ls&rt&Block&At&Here&Enter&Een).
destruct(Ydtj e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before0&Beacon&_&Prefix0&End0).
pose proof(Yn _ _ _ _ _ _ Block Beacon)as Rb.
assert(L:reached YaV b site caller)by exact(Yac _ _ _ _(ProofBatch0064.QamL.lreach_compose _ _ _ _ _ _(YCp _ _ _ _ _ Prefix0)End0)).
pose proof(YbK _ _ _ _ _ _ _ _ _ L Here Enter)as Ren;rewrite<-Een in Ren.
destruct index_row_after_init_checks as(Closed&Init&_).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init(proj2 Ylzm)Rb)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Ylzn _ _ _ _(proj2 dispatch_pins)(YP _ _(proj1 M)_ _ Visit)(Yn _ _ _ _ _ _ From Ren))as Keys.
pose proof(YjCM start st M Base Visit)as(Ka&Kb&Kr).
split;[split;[rewrite Keys by(right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;left;reflexivity);exact Kb|exact Kr]]|split;[exact Fr|]].
exists nib;split;[rewrite Keys by(right;left;reflexivity);exact(eq_trans(Y20 input ctxt s0 k st D Visit)Nb)|exact Nw].
Qed.
Section Inside.
Variables start en:S.
Variables ws bs nib:word 64.
Variables lo hi:N.
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start 0.
Hypothesis P:YC QG.entry_call start 0.
Hypothesis Re:reached QG.entry_call start replay en.
Hypothesis Forest:YFv en ws bs lo hi.
Hypothesis Low:hi<=w2n ws.
Hypothesis Room:w2n ws<=w2n bs.
Hypothesis Sponge:Yb4 en Yc8 Yc7 YG.
Hypothesis Older:w2n YG<=w2n ws.
Hypothesis Nib:FLOOKUP(globals en)YaH=Some(ValWord nib).
Hypothesis NibLow:w2n nib+64<=w2n ws.
Definition intact(t:S):Prop:=YaJ(w2n bs)(globals t) /\(forall k,List.In k Yvl ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) /\
forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory en a.
Lemma Ylzp(s t:S):Yy t=Yy s ->intact s ->intact t.
Proof.
intros E(A&B&C);pose proof(f_equal fst E:memory t=memory s)as Em;pose proof(f_equal snd E:globals t=globals s)as Eg.
unfold intact;rewrite Em,Eg;auto.
Qed.
Lemma Ylzq(t:S):mapped t ->intact t ->YgHv t lo hi.
Proof.
intros Mt(A&Keys&Keep);pose proof A as(hp&Hp&Grow&Lim).
refine(YgI3 t hp ws nib lo hi Mt Hp Lim _(Forest t A(Keys(strlit "ws")(or_introl eq_refl))Keep)Older _ NibLow).
- destruct Sponge as(Ka&Kb&Kr);split;[rewrite Keys by(right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;left;reflexivity);exact Kb|exact Kr]].
- exact(eq_trans(Keys YaH(or_intror(or_introl eq_refl)))Nib).
Qed.
Lemma Ylzr(e u:S):reached replay en YFr e ->intact e ->reached YFr e leaf_body u ->Yljy u.
Proof.
intros Ae I At;pose proof(Yn _ _ _ _ _ _ Re Ae)as Se;pose proof(path_mapped _ _ _ _ M Se)as Me.
destruct mark_scopes as(Mk&_&_&_&Ok).
destruct(Yop decode_mark(in_list[Ylzd])Ylzi mark_closed YFr e _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
apply one_name in N0;subst f.
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ L))as Mx.
pose proof(table_body x _ _ _ _ _ _ _ _(proj1 Mx)decode_table En)as ->.
pose proof(Ylzk(set_locals ls(dec_clock x))u(proj1 Mx)In)as ->.
refine(Ylzg e e c x args leaf_body ls rt lo hi(w2n bs)Me(Ylzq e Me I)(proj1 I)_ L Here En _);[lia|].
exact(decoder_arenas start _ M Base U P(Yn _ _ _ _ _ _ Se At)).
Qed.
Lemma Ylzs(e u:S):reached replay en rootb e ->intact e ->reached rootb e leaf_body u ->Yljy u.
Proof.
intros Ae I At;pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Re Ae))as Me.
destruct mark_scopes as(Mk&_&_&Ok&_).
destruct(Yop decode_mark(in_list[strlit "ws_get_account_optional"])Ylzi mark_closed rootb e _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
apply one_name in N0;subst f.
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ L))as Mx.
assert(D:exists ps r0,FLOOKUP Yi(strlit "ws_get_account_optional")=Some(ps,(YFr,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);pose proof(table_body x _ _ _ _ _ _ _ _(proj1 Mx)D En)as ->.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Ae(Yac _ _ _ _ L))Here En)as Ao.
assert(X:x=e).
{ assert(Sh:exists ds sh ar tl,rootb=DecCall ds sh(strlit "ws_get_account_optional")ar tl/\QdG2.mentions(strlit "ws_get_account_optional")tl=false)by(do 4 eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct Sh as(ds&sh&ar&tl&Sh&No);rewrite Sh in L.
destruct(YmY _ _ _ _ _ _ _ _ L)as[(_&E)|(b1&l1&r1&v1&z1&_&_&_&Rest)];[exact E|exfalso].
rewrite(QdG2.Yk3A _ _ _ _ _ _ Rest Here)in No;discriminate No. }
subst x;exact(Ylzr _ u Ao(Ylzp e _ eq_refl I)In).
Qed.
Lemma Ylzt(e u:S):reached replay en cacheb e ->intact e ->reached cacheb e leaf_body u ->Yljy u.
Proof.
intros Ae I At;pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Re Ae))as Me.
destruct mark_scopes as(Mk&_&Ok&_&_).
destruct(Yop decode_mark(in_list[strlit "ws_storage_root_of"])Ylzi mark_closed cacheb e _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
apply one_name in N0;subst f.
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ L))as Mx.
assert(D:exists ps r0,FLOOKUP Yi(strlit "ws_storage_root_of")=Some(ps,(rootb,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);pose proof(table_body x _ _ _ _ _ _ _ _(proj1 Mx)D En)as ->.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Ae(Yac _ _ _ _ L))Here En)as Ao.
assert(X:Yy x=Yy e).
{ assert(Sh:exists d1 s1 a1 g d2 s2 a2 tl,cacheb=DecCall d1 s1(strlit "htab_has")a1(Seq g(DecCall d2 s2(strlit "ws_storage_root_of")a2 tl)) /\Ylx(fun _=>false)g=true/\
QdG2.mentions(strlit "ws_storage_root_of")g=false/\QdG2.mentions(strlit "ws_storage_root_of")tl=false)
by(do 8 eexists;split;[reflexivity|vm_compute;repeat split;reflexivity]).
destruct Sh as(d1&s1&a1&g&d2&s2&a2&tl&Sh&Rg&N1&N2);rewrite Sh in L.
destruct(YmY _ _ _ _ _ _ _ _ L)as[(-> &_)|(b1&l1&r1&v1&z&Enter&Run&_&Rest)];[destruct Here as(Bad&_);discriminate Bad|].
assert(Kz:Yy z=Yy e).
{ destruct Enter as(vs&_&Lk&_);rewrite(proj1 Me)in Lk;exact(Ylzl _ vs b1 l1 r1 Lk(set_locals l1(dec_clock e))z _(proj1 Me)Run). }
destruct(QdG2.YKL _ _ _ _ _ _ _ Rest Here N1)as(t&Guard&Rest1).
pose proof(YQ _ _ _ _ Run Me)as Mz.
assert(Kt:Yy t=Yy z).
{ refine(Yf5(fun _=>false)_ g Rg(set_var d1 v1(set_locals(locals e)z))t _(proj1 Mz)Guard);intros f H;discriminate H. }
destruct(YmY _ _ _ _ _ _ _ _ Rest1)as[(_& ->)|(b2&l2&r2&v2&z2&_&_&_&Rest2)];[congruence|exfalso].
rewrite(QdG2.Yk3A _ _ _ _ _ _ Rest2 Here)in N2;discriminate N2. }
exact(Ylzs _ u Ao(Ylzp e _ X I)In).
Qed.
Variable upper:word 64.
Variable floor:N.
Hypothesis Floor:floor<=w2n ws.
Hypothesis Above:w2n bs+80<=w2n upper.
Hypothesis Quiet:Ykoo en upper floor.
Theorem Ylzu(u:S):reached replay en leaf_body u ->Yljy u.
Proof.
intros At;pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct mark_scopes as(Mk&Ok&_).
destruct(Yop decode_mark(in_list three)Ylzi mark_closed replay en _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ L))as Mx.
assert(Out:in_list three f=true ->c<>replay/\c<>YDs).
{ intro T;assert(H1:exists d1 s1 g1 a1 t1,replay=DecCall d1 s1 g1 a1 t1/\in_list three g1=false)by(do 5 eexists;split;[reflexivity|vm_compute;reflexivity]).
assert(H2:exists d1 s1 g1 a1 t1,YDs=DecCall d1 s1 g1 a1 t1/\in_list three g1=false)by(do 5 eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct H1 as(d1&s1&g1&a1&t1&H1&F1),H2 as(d2&s2&g2&a2&t2&H2&F2).
split;intros ->;[rewrite H1 in Here|rewrite H2 in Here];destruct Here as(Bad&_);congruence. }
destruct(Out N0)as(Q1&Q2).
assert(I:intact(set_locals ls(dec_clock x))).
{ destruct(Quiet c x Q1 Q2 L)as((hx&Hx&Gx&Lx) &Keep).
apply(Ylzp x);[reflexivity|].
split;[exists hx;split;[exact Hx|lia]|split].
- exact(Ylzn _ _ _ _(proj1 Ylzm)(proj1 Me)(Yac _ _ _ _ L)).
- intros a A B;apply Keep;lia. }
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here En)as Ae.
assert(Find:forall g d r0 ps,f=g ->FLOOKUP Yi g=Some(ps,(d,r0)) ->b=d)by(intros g d r0 ps ->D;exact(table_body x _ _ _ _ _ _ _ _(proj1 Mx)D En)).
unfold in_list,three in N0;cbn[existsb List.map]in N0.
apply Bool.orb_true_iff in N0 as[N0|N0];[|apply Bool.orb_true_iff in N0 as[N0|N0];[|rewrite Bool.orb_false_r in N0]];apply(proj1(bool_decide_spec _))in N0;symmetry in N0.
- assert(D:exists ps r0,FLOOKUP Yi(strlit "cache_get_root")=Some(ps,(cacheb,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);rewrite(Find _ _ _ _ N0 D)in Ae,In;exact(Ylzt _ u Ae I In).
- assert(D:exists ps r0,FLOOKUP Yi(strlit "ws_storage_root_of")=Some(ps,(rootb,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);rewrite(Find _ _ _ _ N0 D)in Ae,In;exact(Ylzs _ u Ae I In).
- assert(D:exists ps r0,FLOOKUP Yi(strlit "ws_get_account_optional")=Some(ps,(YFr,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);rewrite(Find _ _ _ _ N0 D)in Ae,In;exact(Ylzr _ u Ae I In).
Qed.
End Inside.
 
Theorem Ylzv:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall en u,reached QG.entry_call start replay en ->reached replay en leaf_body u ->Yljy u).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 Ylzb))).
intros input ctxt s0 k(D& (M&Sites&_) &Entry)start en u Re At.
pose proof(Yae _ _ _ D)as Base.
destruct(YgW start M Base(YgY _(proj1 M)Sites))as(U&P).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Alive:1<=clock en).
{ destruct mark_scopes as(Mk&Ok&_).
destruct(Yop decode_mark(in_list three)Ylzi mark_closed replay en _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&_&L&_& (vs&_&_&T) &_).
pose proof(YaE _ _ _ _(Yac _ _ _ _ L));lia. }
destruct(Entry en Re Alive)as(ws&bs&upper&hi0&Placed&Ws&Bs&Works&Hi0&Above&_&Backed&Quiet).
destruct(Ylzo input ctxt s0 k en ws D Re Works)as(Sponge&Older&nib&Nib&NibLow).
destruct Placed as(lo&hi&_&tab&bound&kinds&live&child&_&_&_&Cell&Extent&Fr&Sep&Live&InputEnd).
pose proof(Ycpd en ws bs bound kinds live child lo hi Bs Backed Ws Cell Extent Fr Sep Live InputEnd)as(_&_&Pro&_).
exact(Ylzu start en ws bs nib lo hi M Base U P Re Pro InputEnd ltac:(lia)Sponge Older Nib NibLow upper hi0 Hi0 Above Quiet u At).
Qed.
End Qdzv.

Module Qdzw.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qc2 Qcn Qqs Qqf Qmx Qi6 Qja Qcf QvD QAk QuO Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QH1 QFx QE6 QdLt Q9D QF7 QaE Qat Qag Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I Qch Qao Qbl QcH Qdq Qb0 Qrm Qwt QEV Qou QeD Qax QmP QIM QUV QH8 QRF Qb1 Qar Qez Qbo Qaw Q22 Qc5 QJQ Qdi QbH QmA Qky QYB QgV QjW Qde QNo QgS QdT QY8 Qjw Qgj Qc6 Qdp Qjn QZ QZl Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qol QT QU Qcc Qan Qvb QmK Qre Qai Qc1 Qwh QeW QdS QjY Qad Qay QtY QPo Qlz QaH Qa5 Qaq QaO QZ0 QjN QeJ Qbr QjP QaV Qco Qac QbO Qko Qae Qxr QiK QVs Qwn QBP Qaf QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P QL4 QhV QI5 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B Qd3Q Qcnn QdNI QdNM QdNL QdNQ Qvw Qb8w QoX QCJ QYQ Qas9 QnM QdOG QdOM QdOI QdeB QdeC QdeG Qy4 Qy6.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI QdWP Qgk QsZ QdOJ.

Import QdWz Qdbt QdeH QdeI.
Import words alignment.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb.

Import QaP QTv QZ QX9 QbW Qat QaE Q8K QT QtG.
Import option.
Import Qak QN QT Q4h Qdk QQ Qat QaE QcV QbS Qc2 QbW QaX QmG Qaa QJ Qbr QeX QaB Qc5 Qa7 Qam Qbi Qa5l Qa5m QdMJ QaN QcX QU Qvx Qit Qhm QTv QdY QtG QAQ QdMK QhI QkL QK9 Qpw QmM QxR Qyc QdM5 QwV QtV QxY QZ3 Qrp QsL QeM QeO Qlh QNI Qq1 Qgk Qfp QLC Qc7 QBr QdON QnM QY4 QXP QWD.

Import QyV QsZ QdWy QL7 QJ0 Qdbt QdWz QdOK QdOL QkL QmM QdM5 Qfp Qvx Qae QbJ QXP QWD Qy7 QYl.
Import List.
Import QcV QdeB QdeC QdeJ Qdbz Qdmu Qdmw Qdmx Qdbu QdeH Qdbt QdeM.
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
Import Qab Qbl QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QeD Qax QmP QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 QaB QaV QJQ Qn1 Qc1 Qa7 QaN Qdi Qam QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qd36 Q64 QCW Q0e.
Import finite_map alist.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qlz QaH Qa5 Qaq QaO QZ0 QjN QeJ Qbr QjP QaV Qac Qko Qae Qxr QiK QVs Qwn QBP Qaf QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P Qd3Q QL4 QnM QhV QI5 Qas9 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QOA QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B QdD Qkx Qai Qcf Qco QbO QFx Q9D QdMP QdMS QdMT QdMU.
Import Basic Ast HostMemory.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D QdMV.
Import panSem.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI QdOJ QdOL Qco QbO QdOM Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Import Qac QE6 Qam Qaf QdOP QdOa QXQ QdOO QdOQ QdOR QdOJ QsZ QdMW QdMV QdMT QdMS QdMP QdMU QBx QFx QeO QeM QiJ Qfm QdOb QdWR QdOI QdWz QL7 QMr QJ0 QdXS QdeH Qdbt QdeI QdWS QdeN Qdbu QdeO QdeQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Import QdeR Qdmz QdZW Qdn0 QdnB QdnC Qib.

Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some YlLO else if bool_decide(f=strlit "add_storage_write")then Some add_fee
else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=YlLO) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=13710000000000.
Lemma extra_same:Qdnp.Ylgs=lean_extra. Proof. reflexivity. Qed.
Lemma add_short:match row_quote(Yh guestFn_add_storage_write)with Some n=>n<=?lean_extra*8|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma remove_short:match row_quote(Yh guestFn_remove_storage_write)with Some n=>n<=?lean_extra|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
 
Lemma gap_settled {F} root(start:state 64 F)C1 C2 q n b d:Yb7 C1 root start q n ->floor_ok q=true ->n<=C2*d ->
(forall s t r,reached root start q s ->mapped s ->has_heap s ->evaluate(q,s)=(r,t) ->settles r=true ->room t=room s \/room t+d<=room s) ->
(forall s,reached root start q s ->calm s q b) ->settled root start C1 C2 q b.
Proof.
intros P Fl Le Gap Q s t r k Re M H E S W.
destruct(YhK _ s t r Fl M H E(YZ8 r S))as(Rt&Ht);split;[|exact Ht].
destruct(Gap s t r Re M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X&_);unfold owed in X;rewrite(YZ8 r S)in X.
assert(C2*(room t+d)<=C2*room s)by(apply N.mul_le_mono_l;lia).
rewrite !N.mul_add_distr_r in*;rewrite N.mul_add_distr_l in*;lia.
Qed.
Section Changing.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->Yb7 witness_rate root start p n.
Lemma add_settled b:(forall s,reached root start(Yh guestFn_add_storage_write)s ->YEA(globals s)) ->
(forall s,reached root start(Yh guestFn_add_storage_write)s ->calm s(Yh guestFn_add_storage_write)b) ->
settled root start witness_rate lean_extra(Yh guestFn_add_storage_write)b.
Proof.
intros Al Calm;pose proof add_short as Y;destruct(row_quote _)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
refine(gap_settled root start _ _ _ n b 8(Quote _ n Qq)_ Y _ Calm);[vm_compute;reflexivity|intros s t r Re M H E S;exact(Ylgk s t r M H(Al s Re)E S)].
Qed.
Lemma remove_settled b:(forall s,reached root start(Yh guestFn_remove_storage_write)s ->calm s(Yh guestFn_remove_storage_write)b) ->
settled root start witness_rate lean_extra(Yh guestFn_remove_storage_write)b.
Proof.
intro Calm;pose proof remove_short as Y;destruct(row_quote _)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(YlKu root start _ _ _ n b(Quote _ n Qq)ltac:(vm_compute;reflexivity)Y Calm).
Qed.
End Changing.
Lemma rest_paid {F} root(start:state 64 F):Qld.Yeh witness_rate root start(Qld.Ycq ws_layers) ->
Yb7 witness_rate root start QsZ.YSb Qdnp.rest_fee.
Proof. intro Env;exact(Qld.paid_quote_ok _ _ _ _ _ _ _(YlgW root start)Env Qdnp.rest_checked). Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.


Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi5 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi5 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.

Local Opaque row_quote YlgU Yuj sharp_rows Yg4 paid_quote YaX YwI full_rate Yksf changed squote cquote Yi5.
Theorem system_build_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys Yb3 z ->
settled Yb3 z witness_rate lean_extra Yi5 lean_price).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _ YlSl(YaA _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:YbV QG.entry_call(set_clock k s0)YYL).
{ intros ps p sh E;change(fst YYL)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qoq.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YlKx Yb3 z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi5 _ Q).
- intros p n Qp;exact(YlA _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YlA _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>YlA _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n L Fl Qf=>YlA _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf))as InnerRows.
pose proof(YlA _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YFc)by(left;reflexivity).
rewrite<-extra_same;refine(Qdnp.Ylh4 Yb3 z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YFc)by(right;left;reflexivity).
refine(add_settled Yb3 z Inner _(fun y Ry=>Ylgl y(Entries sys Root z At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YFc)by(right;right;left;reflexivity).
refine(remove_settled Yb3 z Inner _ _);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.

Print lean_price.
End Qdzw.

Module Qdzx.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qc2 Qcn Qqs Qqf Qmx Qi6 Qja Qcf QvD QAk QuO Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QH1 QFx QE6 QdLt Q9D QF7 QaE Qat Qag Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I Qch Qao Qbl QcH Qdq Qb0 Qrm Qwt QEV Qou QeD Qax QmP QIM QUV QH8 QRF Qb1 Qar Qez Qbo Qaw Q22 Qc5 QJQ Qdi QbH QmA Qky QYB QgV QjW Qde QNo QgS QdT QY8 Qjw Qgj Qc6 Qdp Qjn QZ QZl Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qol QT QU Qcc Qan Qvb QmK Qre Qai Qc1 Qwh QeW QdS QjY Qad Qay QtY QPo Qlz QaH Qa5 Qaq QaO QZ0 QjN QeJ Qbr QjP QaV Qco Qac QbO Qko Qae Qxr QiK QVs Qwn QBP Qaf QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P QL4 QhV QI5 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B Qd3Q Qcnn QdNI QdNM QdNL QdNQ Qvw Qb8w QoX QCJ QYQ Qas9 QnM QdOG QdOM QdOI QdeB QdeC QdeG Qy4 Qy6.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI QdWP Qgk QsZ QdOJ.

Import QdWz Qdbt QdeH QdeI.
Import words alignment.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb.

Import QaP QTv QZ QX9 QbW Qat QaE Q8K QT QtG.
Import option.
Import Qak QN QT Q4h Qdk QQ Qat QaE QcV QbS Qc2 QbW QaX QmG Qaa QJ Qbr QeX QaB Qc5 Qa7 Qam Qbi Qa5l Qa5m QdMJ QaN QcX QU Qvx Qit Qhm QTv QdY QtG QAQ QdMK QhI QkL QK9 Qpw QmM QxR Qyc QdM5 QwV QtV QxY QZ3 Qrp QsL QeM QeO Qlh QNI Qq1 Qgk Qfp QLC Qc7 QBr QdON QnM QY4 QXP QWD.

Import QyV QsZ QdWy QL7 QJ0 Qdbt QdWz QdOK QdOL QkL QmM QdM5 Qfp Qvx Qae QbJ QXP QWD Qy7 QYl.
Import List.
Import QcV QdeB QdeC QdeJ Qdbz Qdml Qdmn Qdmo Qdbu QdeH Qdbt QdeM.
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
Import Qab Qbl QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QeD Qax QmP QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 QaB QaV QJQ Qn1 Qc1 Qa7 QaN Qdi Qam QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qd36 Q64 QCW Q0e.
Import finite_map alist.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qlz QaH Qa5 Qaq QaO QZ0 QjN QeJ Qbr QjP QaV Qac Qko Qae Qxr QiK QVs Qwn QBP Qaf QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P Qd3Q QL4 QnM QhV QI5 Qas9 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QOA QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B QdD Qkx Qai Qcf Qco QbO QFx Q9D QdMP QdMS QdMT QdMU.
Import Basic Ast HostMemory.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D QdMV.
Import panSem.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI QdOJ QdOL Qco QbO QdOM Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Import Qac QE6 Qam Qaf QdOP QdOa QXQ QdOO QdOQ QdOR QdOJ QsZ QdMW QdMV QdMT QdMS QdMP QdMU QBx QFx QeO QeM QiJ Qfm QdOb QdWR QdOI QdWz QL7 QMr QJ0 QdXS QdeH Qdbt QdeI QdWS QdeN Qdbu QdeO QdeQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Import QdeR.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some YlLO else if bool_decide(f=strlit "add_storage_write")then Some add_fee
else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=YlLO) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=110000000000000.
Lemma short_changes:forallb(fun p=>match row_quote p with Some n=>n<=?lean_extra|None=>false end)(List.tl YFc)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma changing_settled {F} root(start:state 64 F)q n b:
List.In q YFc ->row_quote q=Some n ->Yb7 witness_rate root start q n ->floor_ok q=true ->
(forall s,reached root start q s ->calm s q b) ->settled root start witness_rate lean_extra q b.
Proof.
intros In Price P Fl Q.
pose proof(proj1(List.forallb_forall _ _)YlSj q In)as Y;cbv beta in Y;rewrite Price in Y;apply N.leb_le in Y.
destruct In as[Eq|Other].
2:{ pose proof(proj1(List.forallb_forall _ _)short_changes q Other)as Z;cbv beta in Z;rewrite Price in Z;apply N.leb_le in Z.
exact(YlKu root start witness_rate lean_extra q n b P Fl Z Q). }
subst q;intros s t r k Re M H E S W.
destruct(YhK _ s t r Fl M H E(YZ8 r S))as(Rt&Ht);split;[|exact Ht].
destruct(YlSp s t r M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X&_);unfold owed in X;rewrite(YZ8 r S)in X.
assert(lean_extra*(room t+32)<=lean_extra*room s)by(apply N.mul_le_mono_l;lia).
assert(YlSi<=lean_extra*32)by(vm_compute;discriminate).
rewrite !N.mul_add_distr_r in*;lia.
Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi5 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi5 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.

Local Opaque Yuj sharp_rows Yg4 paid_quote YaX YwI full_rate Yksf changed squote cquote Yi5.
Theorem system_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys Yb3 z ->
settled Yb3 z witness_rate lean_extra Yi5 lean_price).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _ YlSl(YaA _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:YbV QG.entry_call(set_clock k s0)YYL).
{ intros ps p sh E;change(fst YYL)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qoq.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YlKx Yb3 z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi5 _ Q).
- intros p n Qp;exact(YlA _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YlA _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YFc ->floor_ok q=true ->(forall y,reached Yb3 z q y ->calm y q b) ->settled Yb3 z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)YlSj q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled Yb3 z q n b In Qq(YlA _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YFc)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YFc)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YFc)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.

Print lean_price.
End Qdzx.

Module Qdzy.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qc2 Qcn Qqs Qqf Qmx Qi6 Qja Qcf QvD QAk QuO Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QH1 QFx QE6 QdLt Q9D QF7 QaE Qat Qag Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I Qch Qao Qbl QcH Qdq Qb0 Qrm Qwt QEV Qou QeD Qax QmP QIM QUV QH8 QRF Qb1 Qar Qez Qbo Qaw Q22 Qc5 QJQ Qdi QbH QmA Qky QYB QgV QjW Qde QNo QgS QdT QY8 Qjw Qgj Qc6 Qdp Qjn QZ QZl Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qol QT QU Qcc Qan Qvb QmK Qre Qai Qc1 Qwh QeW QdS QjY Qad Qay QtY QPo Qlz QaH Qa5 Qaq QaO QZ0 QjN QeJ Qbr QjP QaV Qco Qac QbO Qko Qae Qxr QiK QVs Qwn QBP Qaf QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P QL4 QhV QI5 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B Qd3Q Qcnn QdNI QdNM QdNL QdNQ Qvw Qb8w QoX QCJ QYQ Qas9 QnM QdOG QdOM QdOI QdeB QdeC QdeG Qy4 Qy6.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI Qdms Qgk QsZ QdOJ.

Import QdWz Qdbt QdeH QdeI.
Import words alignment.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb.

Import QaP QTv QZ QX9 QbW Qat QaE Q8K QT QtG.
Import option.
Import Qak QN QT Q4h Qdk QQ Qat QaE QcV QbS Qc2 QbW QaX QmG Qaa QJ Qbr QeX QaB Qc5 Qa7 Qam Qbi Qa5l Qa5m QdMJ QaN QcX QU Qvx Qit Qhm QTv QdY QtG QAQ QdMK QhI QkL QK9 Qpw QmM QxR Qyc QdM5 QwV QtV QxY QZ3 Qrp QsL QeM QeO Qlh QNI Qq1 Qgk Qfp QLC Qc7 QBr QdON QnM QY4 QXP QWD.

Import QyV QsZ QdWy QL7 QJ0 Qdbt QdWz QdOK QdOL QkL QmM QdM5 Qfp Qvx Qae QbJ QXP QWD Qy7 QYl.
Import List.
Import QcV QdeB QdeC QdeJ Qdbz Qdmu Qdmw Qdmx Qdbu QdeH Qdbt QdeM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Import QdeO Qdzx Qdmz QdZW Qdn0 QdnB QdnC Qib Qdzw.
Local Opaque row_quote YlgU Yuj sharp_rows Yg4 paid_quote YaX YwI full_rate Yksf changed squote cquote Yi5.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem Ylzw:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yal sys ->reached Yal sys Yb3 z ->
settled Yb3 z witness_rate lean_extra Yi5 lean_price).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _(YlSe Yc3 YfK)(YaA _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:YbV QG.entry_call(set_clock k s0)YYL).
{ intros ps p sh E;change(fst YYL)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qoq.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YlKx Yb3 z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi5 _ Q).
- intros p n Qp;exact(YlA _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YlA _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>YlA _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n L Fl Qf=>YlA _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf))as InnerRows.
pose proof(YlA _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YFc)by(left;reflexivity).
rewrite<-extra_same;refine(Qdnp.Ylh4 Yb3 z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YFc)by(right;left;reflexivity).
refine(add_settled Yb3 z Inner _(fun y Ry=>Ylgl y(Entries sys z Root At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YFc)by(right;right;left;reflexivity).
refine(remove_settled Yb3 z Inner _ _);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
End Qdzy.

Module Qdzz.
Import NArith Lia.
Import QeM QeO Qfm QiJ Qdn4.

Open Scope N_scope.

 
Lemma Ylzx:Qdzw.lean_price<=scan_limit.
Proof. vm_compute;discriminate. Qed.




Theorem Ylzy:Ylgc.
Proof.
refine(YbZ _ _ _(Qdzy.Ylzw Yc3 YfK)).
intros input ctxt s0 k Normal sys z Root At x y r w Rx Mx Hx E Nm W.
destruct(Normal sys z Root At x y r w Rx Mx Hx E Nm W)as[H Hy].
split;[|exact Hy].
eapply N.le_trans;[exact H|apply N.add_le_mono_r;exact Ylzx].
Qed.
End Qdzz.

Module IRPhaseNestLogRushPaid.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qnh QeM QeO Qdzr.

Open Scope N_scope.

Lemma late:QdpB.YlkI.
Proof.
refine(YbZ _ _ _ Qdzv.Ylzv).
intros input ctxt s0 k H _ en u Re At;exact(H en u Re At).
Qed.

Definition Ylzz:N:=164359738649767623334675.
Theorem phase_literal_certificate:
Certificate(YVt baselineSubmission Ylzz) (finite Ylzz).
Proof. exact(lowered_literal_certificate late Qdzz.Ylzy). Qed.
End IRPhaseNestLogRushPaid.
