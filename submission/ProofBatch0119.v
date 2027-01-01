From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0024 ProofBatch0023 ProofBatch0062 ProofBatch0002 ProofBatch0012 ProofBatch0025 ProofBatch0007 ProofBatch0089 ProofBatch0064 ProofBatch0118 ProofBatch0047 ProofBatch0034 ProofBatch0077 ProofBatch0011 ProofBatch0075 ProofBatch0040 ProofBatch0054 ProofBatch0046 ProofBatch0039 ProofBatch0076 ProofBatch0057 ProofBatch0053 ProofBatch0013 ProofBatch0035 ProofBatch0003 ProofBatch0001 ProofBatch0036 ProofBatch0055 ProofBatch0088 ProofBatch0116 ProofBatch0080 ProofBatch0021 ProofBatch0026 ProofBatch0072 ProofBatch0045 ProofBatch0059 ProofBatch0022 ProofBatch0018 ProofBatch0037 ProofBatch0044 ProofBatch0066 ProofBatch0081 ProofBatch0082 ProofBatch0074 ProofBatch0043 ProofBatch0060 ProofBatch0009 ProofBatch0004 ProofBatch0078 ProofBatch0038 ProofBatch0065 ProofBatch0041 ProofBatch0032 ProofBatch0085 ProofBatch0083 ProofBatch0084 ProofBatch0091 ProofBatch0051 ProofBatch0069 ProofBatch0070 ProofBatch0067 ProofBatch0029 ProofBatch0058 ProofBatch0056 ProofBatch0028 ProofBatch0010 ProofBatch0092 ProofBatch0087 ProofBatch0063 ProofBatch0104 ProofBatch0014 ProofBatch0049 ProofBatch0005 ProofBatch0111 ProofBatch0068 ProofBatch0020 ProofBatch0052 ProofBatch0061 ProofBatch0106 ProofBatch0050 ProofBatch0042 ProofBatch0117 ProofBatch0079 ProofBatch0073 ProofBatch0095 ProofBatch0090 ProofBatch0008 ProofBatch0017 ProofBatch0019 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0071 ProofBatch0086 ProofBatch0101 ProofBatch0102 ProofBatch0093 ProofBatch0113 ProofBatch0112 ProofBatch0099 ProofBatch0096 ProofBatch0094 ProofBatch0097 ProofBatch0105 ProofBatch0098 ProofBatch0100.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Stdlib Require List Relations ZArith Ascii Lia.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend Require wordLang.
Module QcHd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QT QU QQ Qac QdI Q44 Qaq QJ QN.
Import QyB Qr8.
Local Opaque evaluate Yi.
Local Example prologue_move_decl:exists amount,FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)], (Yh guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Local Lemma YhpZ {F}(s:state 64 F)msg off value:Ya s(strlit "msg")msg ->eval s(panLang.Load One(increment(strlit "msg")(n2w off)))=Some(ValWord value) ->memaddrs s(msg+n2w off)%w.
Proof.
intros M E;cbn[eval]in E;rewrite(Ybj _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f is_wf_shape]in E.
destruct(classical_dec _);[assumption|discriminate].
Qed.
Theorem Yhpa {F}(p x:state 64 F)q args body ls rt ev msg from dst:mapped p ->reached prologue p q x ->YJ q(strlit "move_ether")args ->FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->memaddrs p(ev+n2w 112)%w ->Yl p ev 112=Word msg ->Yl p msg 16=Word from ->Yl p msg 32=Word dst ->entry_call x(strlit "move_ether")args body ls rt ->body=Yh guestFn_move_ether/\Ya(set_locals ls(dec_clock x))(strlit "sender")from/\ Ya(set_locals ls(dec_clock x))(strlit "recipient")dst.
Proof.
intros M At Here Ev Dom Link Src Dst Enter.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YdbC p x q _ msg(proj1 M)At Here(Y0w _ _ _ Ev Dom Link))as Named.
pose proof(Ydb7 p x q args(proj1 M)At Here)as Eq;subst args.
destruct prologue_move_decl as(amount&Decl).
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w&_&S&_).
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w' &_&T&_).
assert(D:memaddrs p=memaddrs x)by(now rewrite(proj2 M),(proj2 Mx)).
destruct(YXB p x q _ body ls rt ev msg from dst M At Here Ev Dom Link ltac:(rewrite D;exact(YhpZ x msg 16 w Named S))Src ltac:(rewrite D;exact(YhpZ x msg 32 w' Named T))Dst Enter)as(B&_&H).
exact(conj B H).
Qed.
End QcHd.
Module QcHe.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qae Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qai QdZ Qan QaR QhW Qh9 QY QU.
Import panProps.
Import Qb48 Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QbO QGI Qb4Z Qek QxM Qby.
Import panLang.
Import Qf5 Q2H Qb4B Qdx Qb4Y Q7P Q2G Qat Qa9.
Local Opaque evaluate Yi guestAst.
Lemma YXJ {F}(s t:state 64 F)bs tx msg fence first owns h:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s h ->commit_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->storage_before t tx fence/\YSC t tx h.
Proof.
intros R Low Ptr(Storage&bound&Hb&Acct)Dom Byte Ts Keep.
pose proof R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_).
unfold Yn in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
split.
- refine(YFx s t tx fence Storage Dom Ts _);intros;apply Keep;lia.
- exact(Yepz s t bs tx msg fence first owns h R Low ltac:(lia)Acct Dom Byte Keep).
Qed.
Lemma Yhpb {F}(s:state 64 F)tx h top:YSC s tx h ->w2n h<=w2n top ->YSC s tx top.
Proof.
intros(r&Slot&L&Wd&Wide&Live)Le;exists r;split;[exact Slot|split;[exact L|split;[exact Wd|split;[exact Wide|]]]].
exact(Ygu s s h top _ _ _(table_lanes r)_ Live Le Wd eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma YRq {F}(s z:state 64 F)bs tx msg fence first owns h top:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->table_heap_frame s z h top ->commit_rows s tx fence ->commit_rows z tx fence.
Proof.
intros R Protect Frame Q.
destruct(YXJ s z bs tx msg fence first owns h R Protect(table_heap_before _ _ _ _ Frame)Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame) (fun a _ H=>table_older_words _ _ _ _ Frame a H))as(Storage0&Acct).
split;[exact Storage0|exists top;split;[exact(table_heap_after _ _ _ _ Frame)|exact(Yhpb z tx h top Acct(proj1(table_heap_span _ _ _ _ Frame)))] ].
Qed.
Theorem regular_account_read(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YYH body ->Yfm YmL(phrase_tree_check YWC Yepb 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto. }
refine(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before body Checked(fun s=>commit_rows s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(YRq s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R(S&h&Ptr&A).
destruct(Yeq1 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YRg z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YSC z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YRg z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YXJ x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkW x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v Code);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcHe.
Module QcHf.
Import QbO.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QkY QcG QT QG QQ QJ Qac Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import Qai QdZ Qan QY QU.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qek Qby.
Import panLang.
Import Qdx.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcHE Q9K QcHe QPC Q7P QcHF QcHc Q1Z QcHL Q1B QFq QbMu Qdv QaE QN.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Theorem Yhpc input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop) (high:word64->Prop)en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,base b len ->owns b len) ->(forall a,watch a ->exists b len,owns b len/\YD b len a) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycg 20 owns sender ->Ycg 20 owns recipient -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbC en log ->YbW bs tx log bo arr floor -> (forall a,high a ->scratchStart<=w2n a) -> (forall u v value key,reached move en getter u ->wrapper_packet_origin start lower getter u msg packet ->Ya u(strlit "addr")key ->Ycg 20 owns key ->reg u ->evaluate(getter,u)=(Some(panSem.Return value),v) ->lower<=clock v ->forall a,high a ->memory v a=memory u a) ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\(commit_rows t tx fence/\forall a,high a ->memory t a=memory en a) /\forall a,watch a ->memory t a=memory en a.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered Sender Recipient QS QR Away Names Geo High ReadHigh InitialRows Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ym2 en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->YbC u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto).
refine(YhpY en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch(fun s=>commit_rows s tx fence/\forall a,high a ->memory s a=memory en a)lower ret ltac:(intros s z h top _ R Frame Upper(C&W);split;[exact(YRq s z bs tx msg fence first owns h top(proj1 R)Protect Frame C)|intros a A;exact(eq_trans(Upper a(High a A))(W a A))])Me(conj InitialRows(fun _ _=>eq_refl))Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))_ Run Cut).
intros b u v value[->| ->]At Body Time Reg(Rows&Held).
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct(YLI en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value key D U P Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root At)Body Time Room Range Sub Covered Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O(reached_trans _ _ _ _ _ _ Root At)Body Time Room(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&End&W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(ReadHigh u v value key At O Addr Operand Reg Body Time a A)(Held a A)))W)).
- assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct(YId en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand);destruct Geo as(BL&LB&BA&AT&AF);destruct(J _ u At)as(Ju&Cap).
set(keep:=fun a=>watch a \/high a).
assert(Below:w2n tx<=scratchStart).
{ pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&Bt&Tf&Fm&Mf&End&_).
change(w2n h<=scratchStart)in Max;lia. }
destruct(Yfr6 u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns keep key value(path_mapped _ _ _ _ Me At)Addr Operand Sub Room(fun a K=>match K with or_introl A=>or_intror(Covered a A)|or_intror A=>or_introl(High a A)end)ltac:(intros a[W|A];[exact(Away a W)|pose proof(High a A);lia])BL ltac:(lia)ltac:(lia)ltac:(lia)Ju Cap Reg Rows Body)as(Next&End&W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(W a(or_intror A))(Held a A)))(fun a A=>W a(or_introl A)))).
Qed.
End QcHf.
Module QcHg.
Import Base.
Import words.
Import string.
Import Parameters.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QiZ Qhw QT Qav QaW QcT QQ QaH Qf7 Qai Qcc Qab Qaq QJ Qdk Qck QN QG Qmo Qar.
Open Scope N_scope.
Local Abbreviation YfO:= (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue") |_=>false end.
Local Definition startup_call_mark p:=Yb6T(strlit "frame_start")p.
Definition Yhpd(p:prog 64) :=match p with|Seq a(panLang.Return(Const w))=>Yb6T(strlit "frame_start")a&&bool_decide(w=n2w 0) |_=>false end.
Local Definition startup_tail_mark p:=Yb6W p||Yhpd p.
Local Example startup_origins_checked:YBi startup_body_mark Ymx startup_name/\ YBi startup_call_mark startup_tail_mark Ymx/\ excludes_site(Yiw startup_body_mark Ymx)(fun _=>true)QG.entry_call=true/\ excludes_site(Yiw startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\ startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.
Local Example only_startup_call:List.forallb startup_call_mark(Ye1 invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark YfO=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:Yhpd p=true ->p=Qhw.Y0R.
Proof.
unfold Yhpd;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb6X in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.
Local Opaque Yi evaluate.
Theorem Yhpe {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start YfO entry ->exists caller,Yj entry=Yj caller/\ (reached QG.entry_call start Ycj caller \/reached QG.entry_call start Qhw.Y0R caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Ygm _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]); [discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc7 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb6X in Exact.
change(p=start_call)in Exact;subst p.
destruct(Ygm _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb6a in Root;subst parent.
exists s;split;[reflexivity|left].
change(child_run(Seq start_call Yqq)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|right].
unfold Qhw.Y0R in InTail.
inversion InTail;subst;exact Path.
Qed.
Local Example startup_arena_observed:forallb(YaD startup_body_mark Ynx)(functions guestAst)=true/\ forallb(YaD startup_body_mark Ykd)(functions guestAst)=true/\ excludes_site startup_body_mark Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhpf {F}(start entry:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YfO entry ->lower<=clock entry ->YZ entry.
Proof.
intros Map Base Standalone Saved Visit Low.
destruct startup_arena_observed as(A&I&M).
exact(Yld startup_body_mark start entry YfO lower A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)Map Base Standalone Saved startup_body_checked Visit Low).
Qed.
End QcHg.
Module QcHh.
Import Base.
Import list.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qca Qeh QJ QN SiteTracker.
Open Scope N_scope.
Local Definition mentions mark p:=List.existsb mark(Qca.callees p).
Local Opaque Yi.
Local Definition prologue_name:=strlit "frame_prologue".
Local Definition dispatch_name:=strlit "run_precompile".
Local Definition named(k f:funname):=bool_decide(f=k).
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
Import Parameters SourceSemantics.
Import QaNZ QcA Qma Qhw QT Qag Qap QcHg Qbl QeT QaX Qrr QB7 QsH Qaf QgV QJ Qab Qvb QN QG Qak QaA Qpo Qvw QEg.
Open Scope N_scope.
Local Abbreviation child_body:= (Yh guestFn_start_child).
Local Definition child_start_edges:= [declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.
Local Example child_start_route_checked:unique_route child_start_edges Yhpd child_body Qhw.Y0R/\ spine_check child_start_edges Yhpd Y5p child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition Yhpg:=before_mark Y5p YnP.
Local Definition Yhph(f:funname):=bool_decide(f=strlit "state_snapshot").
Local Definition Yhpi:=List.map strlit["cur_cont";"frame_mem_ptr";"scratch_ptr"].
Local Example child_prep_keeps_order_keys:List.forallb(fun k=>List.forallb(entry_ok k Yhph)(functions guestAst) &&keeps_key k Yhph Yhpg)Yhpi=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma Yhpj {F}(en caller:state 64 F):code en=Yi ->YcF4 caller YnP en ->forall key,List.In key Yhpi ->FLOOKUP(globals caller)key=FLOOKUP(globals en)key.
Proof.
intros Code Path key Member.
destruct(YfS _ _ _ _ _ Path)as(finish&Run&Same).
pose proof(proj1(List.forallb_forall _ _)child_prep_keeps_order_keys key Member)as C.
apply andb_true_iff in C as(Table&Kept).
rewrite<-(f_equal snd Same:globals finish=globals caller).
exact(Yao key Yhph Table(Yhpg,en)Code Kept _ _ Run).
Qed.
Local Lemma Yhpk {F}(start caller:state 64 F):code start=Yi ->reached QG.entry_call start Qhw.Y0R caller ->YbqY(globals caller).
Proof.
intros Code At.
destruct child_start_route_checked as(Route&Stops).
destruct(YeX _ _ _ _ _ _ Route Code At)as(en&Origin&Follow).
pose proof(YN _ _ Code _ _ Origin)as Ce.
pose proof(YtS _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(YcF4 caller(Dec(strlit "csnap")One(Const(n2w 0)) (Seq Yf5 YcRi))en)in Path.
pose proof(YOt Y5p YapW caller en(strlit "csnap")One(Const(n2w 0)) (Seq Yf5 YcRi)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(Yb4m Y5p YapW caller _ Yf5 YcRi eq_refl Enter)as(checked&Prefix&Rest).
destruct(Yb4m Y5p YapW caller checked YcRg _ eq_refl Rest)as(guarded&Guard&Tail).
pose proof(YcF6 caller guarded _ Tail)as Before.
destruct(Yb4m Y5p YapW caller guarded YcRh YnP eq_refl Before)as(setup&Open&After).
assert(Cguard:code guarded=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Guard),(evaluate_code_invariant _ _ _ _ Prefix);exact Ce. }
destruct(YbP _ _ guarded setup None Open Logic.I)as(vs&body&ls&rt&value&out&Args&Lookup&Run&_& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cguard Yae7 Lookup)as ->.
pose proof(YbqZ(set_locals ls(dec_clock guarded))out value Cguard Run)as(_&rec&Current&Order).
set(z:=set_locals(locals guarded)out)in*.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cguard).
pose proof(Yhpj z caller Cz After)as K.
exists rec;split.
- rewrite K;[exact Current|left;reflexivity].
- destruct Order as(fp&sp&Fp&Sp&Le).
exists fp,sp;split;[rewrite K;[exact Fp|right;left;reflexivity]|split].
+rewrite K;[exact Sp|right;right;left;reflexivity].
+exact Le.
Qed.
Local Transparent Yi.
End QcHi.
Module QcHj.
Import Q2I Qaq Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBM Qil QjF QG Qaf QJ SiteTracker Qag Qr8 QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import QbBU QB3 QbBj Qafr QfV QoD Qab QaA QaB QkZ Qao Qay QaG Qil QbBk Qav Qqp Qdc Qce QbH Qe3 Qfd QbBl.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yhpl {F}(en t:state 64 F)rv:mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t=memory en \/exists x body ls rt v z,reached emitter en log_site x/\ QJ.entry_call x(strlit "log_append")log_args body ls rt/\ evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory t=memory z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root emitter en)Run)as(vs&b&ls&sh&w&z&last&Args&Look&_&Reader&At&Tail& ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@Yt3 F 2(strlit "u256_is_zero")eq_refl vs b ls sh Look(set_locals ls(dec_clock en))z _(proj1 M)Reader)as Read.
destruct(YNu _ _ _ _ _ Tail)as[Zero|(u&Gate&Rest)].
- left;unfold test in Zero;cbn[Yh guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as<- <- ||discriminate Zero.
exact(f_equal(fun o=>fst o)Read).
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(YfEK _ _ _ tail_checked _ en u last rv Ru Rest)as(x&fin&Rx&Split&Back).
destruct(YaG log_site _ _ _ _ eq_refl Split)as(done_&Call&End);apply Yqg in End;subst fin.
destruct(Yaz YA log_site x)as(cost&Work).
destruct(YCb _ _ _ _ _ Call Work)as(lvs&lb&ll&lr&v&z' &_&A&L&B&_& -> &_).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|exact(f_equal memory Back)]].
Qed.
Import Qae Qad Qcu.
Local Example heap_checks:forallb(YaD YfEO writer_family)(functions guestAst)=true/\ check_marks[]emitter=true/\Yg8 emitter=true/\excludes_site Ynb Yno emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")YnL emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yhpm input ctxt s0 k en t parent cursor hp rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH parent ->YF en parent ->Yn en hp ->w2n hp<=w2n Yy ->Yhy en parent cursor ->scratchStart<=w2n cursor ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Y4o t parent(w2n cursor+1).
Proof.
intros D start M Enter Fr Ev H Hi Fresh Lower Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Yhpl en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- exact(Yf7j en t parent _ Same(YfCX en parent cursor Lower Fresh)).
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(YfEL input ctxt s0 k en x log_site log_args parent cursor D(proj1 M)Enter Fr Fresh Lower At(conj eq_refl eq_refl))as(l&data&Lo&Bounds&End&Field&Data&Count&Cap).
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Yom emitter en(w2n hp)(proj1 Me)NoReset YfEO Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
destruct(YfCZ(set_locals ls(dec_clock x))z parent l data 0 4 h entry v(path_mapped _ _ _ _ Me At)Fr Ptr(proj2 Bound)Field(conj Data(conj Count Cap))ltac:(lia)ltac:(lia)Bounds End Name Log Ex)as(_&Scratch).
apply(Yf7j z t parent _ Same);exact(Yf7i z parent(w2n data) (w2n cursor+1)ltac:(lia)Scratch).
Qed.
End QcHj.
Module QcHk.
Import Qag QcK Qam Qab Qak Qap.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QkY QcG QT QG QQ QJ Qaf Qac Qae Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qai QdZ Qan QaR QY Qaq.
Import panProps.
Import Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QGI Qek Qby.
Import panLang.
Import Qdx.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcHE Q9K QcHF QcHc Q1Z QcHL Q1B QFq QbMu Qdv QaE QZ QN.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbO Q44 Qbk QcHd QcHf QcHe Q7P QbBk Qil QjF QbGD QbGA Qf2 QaV QkS Qap QdI QaH Qaa Qae Qbr QdF QaG QbBM Q9Y Q0S QcHT QcHg QcHi QcS QiK Qrr Qip.
Import Parameters.
Import QbBU QcHj.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Opaque Yi evaluate guestAst.
Local Example emitter_decl:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:YeU(strlit "move_ether")=true/\YeU(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QPu QLj Q3h.
Theorem Yhpn input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) -> (exists dst,Yl s msg 32=Word dst/\Ycg 20 owns dst) ->YF s child ->YH child ->Yl s child 112=Word msg -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbW bs tx log bo arr floor -> (forall en,reached startup s move en ->YbC en log) -> (exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\Yhy s child(rec+n2w 103)%w) ->commit_rows s tx fence ->YOX s bs tx msg fence first ->YfaQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun w=>watch w \/w2n child<=w2n w)s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered(dst&Target&QD)Active Fr Link Away Geo Journal(rec&Cur&Low&Gap&FreshS)RowsStart(from&extra&FromS&FromQuery&GroupS)p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:YF p child)by(change(YF(Yj p)child);now rewrite Frame).
assert(LinkP:Yl p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yl z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycr p child 112 Mp Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p(Seq Ywq Yly)(YFh p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(Y0w p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p Ywq(YFh p msg))by(eapply reached_child;[exact Both|constructor]).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Extra:Y7 p bs tx msg fence first extra)by exact(Ywg s p bs tx msg fence first extra Frame GroupS).
pose proof(YrV p bs tx msg fence first owns extra(proj1 RegP)Extra)as Group.
assert(QF:Ycg 20 wide from).
{ destruct FromQuery as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&Cell);exists b,len;exact(conj(or_intror R)Cell)]. }
assert(From:Yl p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>Yl z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->YeK(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal(@globals _ _)Frame:globals p=globals s).
destruct(Yhpe start s(proj1 M)Root)as(caller&Same&Path).
assert(Ordered:YbqY(globals s)).
{ change(YbqY(globals(Yj s)));rewrite Same;destruct Path as[R|Ch].
- exact(Ydyb start caller(proj1 M)R).
- exact(QcHi.Yhpk start caller(proj1 M)Ch). }
destruct Ordered as(ptr&Name&fp&sp&Fp&Sp&RangeO);rewrite Cur in Name;injection Name as<-.
rewrite Yq in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,YJ site(strlit "move_ether")args ->reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ (forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\forall w,watch w ->memory z w=memory x w).
{ clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(YN _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(Yj p)tx fence);now rewrite Frame).
assert(Dst:Yl p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>Yl z msg 32)Frame)Target)).
destruct(Yhpa p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> &Sender&Recipient).
destruct(YcD x z _ _ _ _ _ r Cx(proj1 transfer_quiet)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o&ls0&rt0&V&E&Ex&Cl&N&Hp&Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof Group as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(Ydb4 p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ refine(YhJ p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp(conj Group(proj2 RegP)) (or_introl(Sub _ _(or_intror(conj eq_refl eq_refl))))Room F _ _);now rewrite G. }
assert(Protect:wide(n2w 88)(w2n bs+80-88))by(left;apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto).
pose proof(YRq p en bs tx msg fence first wide h h Group Protect F Rows)as RowsEn.
assert(Down:forall st:state 64 HostMemory.HostMemory,YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) ->YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ intros st(Gr&Cat);split;[exact(Yen st bs tx msg fence first wide owns(fun b len O=>or_introl O)Gr)|exact Cat]. }
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
enough(B:YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ (commit_rows z tx fence/\forall w,high w ->memory z w=memory en w) /\forall a,watch a ->memory z a=memory en a)by(destruct B as(Rz& (_&Hi) &Wa);exact(conj(Down z Rz)(conj Hi Wa))).
refine(Yhpc input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch high en z value from dst D U P Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root Nested)Room Range(fun b len B=>or_introl(Sub b len B))_ Sender Recipient QF _ Away J Geo ltac:(unfold high;intros;lia)_ RowsEn Full Run Cut).
+intros a W;destruct(Covered a W)as(b&len&R&Fit);exists b,len;exact(conj(or_introl R)Fit).
+destruct QD as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&Cell);exists b,len;exact(conj(or_introl R)Cell)].
+intros u v val key Read Ou Addr Operand Ru Body Time a Later.
exact(YhpB input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp(reached_trans _ _ _ _ _ _ At Read)(Order a Later)ltac:(unfold high in Later;lia)Body Time Room(fun b len B=>or_introl(Sub b len B))Addr Operand Ru). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(Ybz _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(YN _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(YgR x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold YfaH in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;destruct(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)as(Rz&Above&W);split.
+split;[exact Rz|intros w[Old|High];[exact(W w Old)|apply Above;rewrite Yq by(pose proof(w2n_lt child);lia);lia]].
+intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as<-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yq by(pose proof(w2n_lt child);lia);lia).
unfold YF in Ap,A;rewrite Ap in A;injection A as<-.
apply(YfCX z child(rec+n2w 103)%w Low).
apply(YuF p z child(rec+n2w 103)%w Fr).
*change(Yhy(Yj p)child(rec+n2w 103)%w);now rewrite Frame.
*intros w Later;rewrite(Above w Later);exact(f_equal(fun m=>m w)(f_equal fst(Ydb4 p x site args(proj1 Mp)Caller Here))).
- apply bool_decide_spec in Emit;subst f.
destruct(YcD x z _ _ _ _ _ r Cx(proj2 transfer_quiet)Enter Run Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:Yhy p child floorA)by(change(Yhy(Yj p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->YJ q(strlit "emit_transfer_log")actual ->Yhy u child floorA).
{ intros q u actual Path H;apply(YuF p u child floorA Fr Fresh);intros w Later.
refine(YZn input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(YfEN input ctxt s0 k p en z child floorA bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch value D Rp At Ap Fr(AtEmitter site x args Caller Here)Low Re(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))Run)as(Rz&W).
split.
+split;[exact Rz|intros w[Old|High];[exact(W w Old)|]].
exact(YfRy input ctxt s0 k p site x args _ ls rt child floorA w D(proj1 M)Rp Ap Fr Low High AtEmitter Caller Here Enter _ z Run Logic.I).
+intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as<-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yq by(pose proof(w2n_lt child);lia);lia).
unfold YF in Ap,A;rewrite Ap in A;injection A as<-.
destruct(proj1 Re)as(h&os&fs&warm&Ptr&_&Max&_).
refine(Yhpm input ctxt s0 k en z child floorA h value D M(reached_trans _ _ _ _ _ _ Rp At)Fr _ Ptr Max(AtEmitter site x args Caller Here)Low Run).
exact(eq_trans(proj2(Yaf _ _(proj1 Qj9.closed_active_frame)_ _ _ _(proj1 Mp) (proj1 Qj9.prologue_keeps_active)At))Ap).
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
Import alignment.
Import Qbh QaR Qat Qau Qby Qae Qbi QdO Qaa QaJ QbE Qad Qa9 QZ QaD Qdq Qa0 Qbm QaT QaQ.
Open Scope N_scope.
Theorem Yhpo {F}(s t:state 64 F)bs tx msg fence first owns hp top offset:offset<=168 ->offset<>152 ->offset<>160 ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros OffBound NotAA NotAK Tables Region H Stop Al Span G Dom Byte Keep.
destruct Tables as(h&old&fresh&ws0&Ptr&A&Max&Bl&Tr&Fence&Msg&Top&Bs&Ts&Block&Tx&Warm&Gr&ND&Fits).
unfold Yn in Ptr;unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YU b k msg 176 ->YD b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((old++fresh)++ws0) ->forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Avoid).
destruct(YcE s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YU;lia|exact C]]. }
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaU t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaU s msg row item ->YaU t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yl;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:Ydn t top owns((old++fresh)++ws0)).
{ apply(YlZ s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by tauto;assumption.
Qed.
End QcHl.
Module QcHm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QaG Qadk Qam QaO QaK QaQ QaB QJ Qgj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qadm Qae Qac.
Import Qaw5 Qaw7 QpW QH4 Qdg Qadn Qadl ProtectedGlobal QcG Qai QG Qab Qby.
Lemma Yhpp {F}(s t:state 64 F)child msg bank err rv a:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->w2n a<scratchStart ->(a=(msg+n2w 48)%w ->memory s a=Word bank) ->evaluate(Yzq,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Same Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir"))) (Seq(Store(YfP(strlit "ev")200)(Const(n2w 0)))(Seq YdCr(Seq YdCs YdCv))),s)= (Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybr _ _ _ _ First)as(Lu&Gu),(Ybr _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbT _ _ _ _ _ _(Ybj s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&Written&Wu).
destruct(YbT _ _ _ _ _ _(YdQ u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YI _ _ _ _ First M)as Mu;pose proof(YI _ _ _ _ Second Mu)as My.
destruct(YeF7 y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YeF8 z last child err a(YI _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(Ybl7 YdCv last a(proj1(YI _ _ _ _ Halt(YI _ _ _ _ Refill My))) (fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdCv eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy by(apply(heap_away_child child a Fr Low);lia).
destruct(classic(a=(msg+n2w 48)%w))as[->|Diff];[rewrite Written;now rewrite Same|apply Wu;exact Diff].
Qed.
Theorem Yhpq {F}(start h t:state 64 F)lower child msg bank rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->Ya h(strlit "prep_reservoir")bank ->Yl h msg 48=Word bank ->evaluate(Yle,h)=(Some(panSem.Return rv),t) -> (forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\ forall a,w2n a<scratchStart ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run.
split;[exact(proj1(YeFC start h t lower child msg rv Yzh registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run))|].
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdCp h t _ Run)as(err&Err).
destruct(YdCo h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in End.
destruct(YaG journal_call Yzq h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCy h u(proj1 Mh)Snap Call)as(Frame&Names).
pose proof(f_equal(@memory _ _)Frame:memory u=memory h)as Mem.
intros a Low;rewrite<-Mem;apply(Yhpp u t child msg bank err rv a(YI _ _ _ _ Call Mh)Fr).
- change(YF(Yj u)child);now rewrite Frame.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- exact Low.
- intros ->;now rewrite Mem.
- exact Rest.
Qed.
Theorem Yhpr {F}(start h t:state 64 F)lower child msg bank rv bs pl rows n bo arr tx log buf ws dir floor fence first owns packet bytes:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->Ya h(strlit "prep_reservoir")bank ->Yl h msg 48=Word bank ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->owns packet bytes ->w2n msg+176<=w2n packet ->YbK h bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ forall a,w2n a+8<=w2n packet ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run O Room Reg.
destruct(Yhpq start h t lower child msg bank rv M B U P At Time Fr Ev Msg Snap Bank Cell Run)as(Keys&Words).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits _ _ O)as Bound.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Heap:table_heap_frame h t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
split;[apply(YhJ h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M At)Reg O Room Heap);apply Keys;cbn;tauto|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End QcHm.
Module QcHn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QJ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhA QU ProtectedGlobal Qbg.
Import QlD QbX QBI QbB Qc9 Qig QOm QZ QaL Qab QLP Ql4.
Local Example create_arm_exits:never_normal create_arm=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhps {F} raised root(start en t:state 64 F)child msg ret:reached root start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yan en child 112 msg ->Yl en msg 24=Word(n2w 0) ->evaluate(YaN,en)=(YdZ raised ret,t) ->exists s last,reached root start create_arm s/\Ya s(strlit "msg")msg/\ Yj s=Yj en/\Yj t=Yj last/\ evaluate(create_arm,s)=(YdZ raised ret,last).
Proof.
intros At Ev(Dom&Link)Zero Run.
rewrite dispatch_reads_message in At,Run.
destruct(Yd6l raised _ _ _ _ _ _ _ Run)as(v&last&Read&Tail&Exit).
rewrite(Yfl en child 112 msg Ev Dom Link)in Read;injection Read as<-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaS).
assert(R:reached root start YbRk s).
{ eapply reached_child;[exact At|apply dec_run;[exact(Yfl en child 112 msg Ev Dom Link)|reflexivity]]. }
rewrite recipient_prefix in Tail,R.
assert(One:forall w,eval s YOi=Some(ValWord w) ->w=n2w 1).
{ intros w G;change(eval s(Cmp Equal Y3G(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s Y3G)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YKx s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yl en msg 24=Word v)in T;rewrite Zero in T;injection T as<-.
change(Some(ValWord(n2w 1))=Some(ValWord w))in G;now injection G. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s YOi)as[[[w]| |]|]eqn:G;try(destruct raised;discriminate Tail).
specialize(One w eq_refl);subst w.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
exists s,last;split.
- eapply reached_child;[eapply reached_child;[exact R|apply seq_left_run]|].
exact(branch_run YOi create_arm panLang.Skip s(n2w 1)G).
- split;[exact M|split;[reflexivity|split;[subst t;reflexivity|]]].
destruct(evaluate(create_arm,s))as[[res|]z]eqn:E.
+now inversion Tail.
+exact(False_rect _(Ydxn _ create_arm_exits _ _ E)).
Qed.
Import QoG Qbt.
Import extra.
Definition Y4S:=match create_arm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Example read_binding:create_arm=DecCall(strlit "pre")One(strlit "get_pre_state_account")[Yd2p]Y4S.
Proof. reflexivity. Qed.
Local Example pre_lookup:FLOOKUP Yi(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(Yh guestFn_get_pre_state_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque create_arm Y4S Yh.
Theorem Yhpt {F} raised root(start s t:state 64 F)msg key ret:reached root start create_arm s ->code s=Yi ->Ya s(strlit "msg")msg ->Yl s msg 32=Word key ->evaluate(create_arm,s)=(YdZ raised ret,t) ->exists en fin v post last,reached root start(Yh guestFn_get_pre_state_account)en/\ Ya en(strlit "addr")key/\Yj en=Yj s/\ evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) /\ reached root start Y4S post/\Yj post=Yj fin/\ evaluate(Y4S,post)=(YdZ raised ret,last) /\Yj t=Yj last.
Proof.
rewrite read_binding;intros At C M K Run.
destruct(Yd6k raised _ _ _ _ _ _ _ _ _ _ C(Yip(strlit "get_pre_state_account")eq_refl)At Run)as(vs&b&ls&rt&v&fin&last&Args&Lookup&In&Read&Post&Tail&Exit).
rewrite C in Lookup;destruct(Yed _ _ _ _ _ _ _ _ pre_lookup Lookup)as(w& -> &Addr& ->).
change(match eval s Yd2p with Some a=>Some[a]|None=>None end=Some[ValWord w])in Args.
destruct(eval s Yd2p)as[a|]eqn:E;[injection Args as ->|discriminate].
destruct(YKx s _ 32 w E)as(m&L&Cell).
unfold Ya in M,L;rewrite M in L;injection L as<-;rewrite K in Cell;injection Cell as<-.
do 5 eexists;split;[exact In|split;[exact Addr|split;[reflexivity|split;[exact Read|split;[exact Post|split;[reflexivity|split;[exact Tail|exact Exit]]]]]]].
Qed.
End QcHn.
Module QcHo.
Import QZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qap Qad Qby Qae QJ QQ QN QT QHK Qw3.
Import QbRY Qaj Qbf Qac Qbo ProtectedGlobal Qij Qa4 QcK.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import QU Qdx.
Import extra.
Local Opaque evaluate Yi.
Import QcHn Ql4 QoG QbRb.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->(forall a,Yg7E child a ->memory y a=memory x a) ->P x ->P y.
Let live(x:state 64 F):=P x/\YF x child.
Definition Yhpu:=match Y4S with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Local Example emptiness_binding:Y4S=DecCall(strlit "e")One(strlit "acct_is_empty")[Var Local(strlit "pre")]Yhpu.
Proof. reflexivity. Qed.
Local Example fee_tail_checked:Yfm(arithmetic_read_only(arithmetic_reader 5))YqE Yhpu=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhpv raised(s t:state 64 F)ret:mapped s ->live s ->evaluate(Y4S,s)=(YdZ raised ret,t) ->P t.
Proof.
rewrite emptiness_binding;intros M(Ps&Ev)E.
destruct(Yd6k raised _ _ _ _ _ _ _ _ _ _(proj1 M) (Yip(strlit "acct_is_empty")eq_refl) (reached_root _ _)E)as(vs&b&ls&rt&v&fin&last&Args&Lookup&In&Read&Post&Tail&Exit).
rewrite(proj1 M)in Lookup.
pose proof(Yb3 5(strlit "acct_is_empty")eq_refl _ _ _ _ Lookup(set_locals ls(dec_clock s))_ _(proj1 M)Read)as Same.
destruct(evaluate_invariants _ _ _ _ Read)as(D&_&Bt&_).
assert(Flow:YaX(YdZ raised ret))by(destruct raised;[reflexivity|exact I]).
lazymatch type of Tail with evaluate(_,?post)=_=>set(u:=post)in*end.
assert(U:mapped u)by exact(YI _ _ _ _ Read M).
assert(L:live u).
{ split;[apply(Move s u M Same D Bt Ps)|unfold YF;rewrite(f_equal snd Same:globals u=globals s);exact Ev]. }
destruct(Yg7F P child Fr Move Heap Transfer _ fee_tail_checked u _ last U L Tail Flow)as(Pl&_).
assert(Ml:mapped last)by exact(YI _ _ _ _ Tail U).
apply(Move last t Ml);[exact(f_equal(@Yx F)Exit)|exact(f_equal(@memaddrs 64 F)Exit)|exact(f_equal(@be 64 F)Exit)|exact Pl].
Qed.
Import QaL Qab Qig QZ.
Local Example pre_read_active:call_global_check(strlit "ev")(enabled(YHB(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhpw raised(s t:state 64 F)msg key ret:mapped s ->YF s child ->Yan s child 112 msg ->Yl s msg 24=Word(n2w 0) ->Yl s msg 32=Word key ->evaluate(YaN,s)=(YdZ raised ret,t) ->P s -> (forall en fin v,reached YaN s(Yh guestFn_get_pre_state_account)en ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
assert(Frame:forall u v:state 64 F,mapped u ->Yj v=Yj u ->P u ->P v).
{ intros u v Mu E;exact(Move u v Mu(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)). }
destruct(Yhps raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yl arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yl x msg 32)Fa)Key)).
destruct(Yhpt raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YI _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YI _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbU _ _(@Yoh F _)_ pre_read_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Yhpv raised post last ret Mp(conj Ppost Active)Tail)).
Qed.
End Caught.
End QcHo.
Module QcHp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG QbRb QcHB QbRY QZ QcH8 QcG QkS Qai QzZ QQ QG Qae QJ Qaj Qab Qac QY QaU QcK Qby QT QN Qap Qad.
Open Scope N_scope.
Import QaU QzZ Q9K QkY QcG QT QG QQ QJ Qac Qae Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qai QdZ Qan QY Qad.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qek Qby.
Import panLang.
Import Qdx Qaj QaL.
Import Q9K.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import QcHR QcS Qaa QcHF QcHo QaL Ql4 QyW Qdg QcHe Q7P QbO QiK Qil QbRb Qkj Qa7.
Local Opaque evaluate Yi guestAst Yh.
Theorem Yhpx input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key raised fr te cursor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower Ya4 en msg packet ->reached QG.entry_call start Ya4 en ->evaluate(Ya4,en)=(YdZ raised val,mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->YH fr ->scratchStart<=w2n cursor<w2n fr ->Yhy en fr cursor ->YeK(w2n cursor)(globals en) ->YF en fr ->Yan en fr 112 msg ->Yl en msg 8=Word te ->Yl en te 152=Word(n2w 0) ->Yl en msg 24=Word(n2w 0) ->Yl en msg 32=Word key ->Ycg 20 owns key ->reg en ->commit_rows en tx fence ->reg mid/\(forall a,watch a ->memory mid a=memory en a) /\Yl mid fr 112=Word msg/\commit_rows mid tx fence/\Yhy mid fr cursor/\forall a,YeuJ fr a ->memory mid a=memory en a.
Proof.
intros D start reg U Pa Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Record Span Logs Order Ev Link Env NoAuth Zero Key Query Init Rows.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(Sub _ _(or_intror(conj eq_refl eq_refl)))as Owned.
set(high:=fun a:word 64=>a=(fr+n2w 112)%w \/(w2n cursor<w2n a/\YdyS fr a) \/YeuJ fr a).
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_&Top&_);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
assert(HighRange:forall a,high a ->w2n cursor<=w2n a).
{ intros a[->|[[A _]|(i&In& ->)]];[rewrite Yq by lia;lia|lia|].
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia);rewrite Yq by lia;lia. }
assert(Apart:forall a,high a ->Yg7E fr a).
{ intros a[->|[[_ Loc]|(j&J& ->)]];[exact(Y1L fr Record)| |].
2:{ intros i I E;destruct J as[<-|[<-|[<-|[]]]],I as[<-|[<-|[<-|[<-|[]]]]];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
intros i I E;subst a;destruct Loc as[L|E].
- destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in L by lia;lia.
- apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia. }
set(P:=fun s=>reg s/\(forall a,watch a ->memory s a=memory en a) /\(forall a,high a ->memory s a=memory en a) /\commit_rows s tx fence).
assert(Before:forall a,watch a ->w2n a+8<=w2n packet)by(exact(fun a W=>proj2(Range a W))).
assert(Same:forall s t,Yj t=Yj s ->P s ->P t).
{ intros s t E(R&W&L&Rows0);split;[exact(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(L a A))|change(commit_rows(Yj t)tx fence);now rewrite E]]. }
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->(forall a,Yg7E fr a ->memory t a=memory s a) ->P s ->P t).
{ intros s t h Ms Fr A I Cell(R&W&L&Rows0);split;[exact(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
split;[|split;[intros a Ha;exact(eq_trans(Cell a(Apart a Ha))(L a Ha))|]].
2:{ refine(YRq s t bs tx msg fence first owns h h(proj1 R)_ Fr Rows0).
apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto. }
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet(w2n stop-w2n packet)Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|intros a _;now rewrite Mem|exact Ps]. }
destruct(YSN raised en mid fr msg te val(proj1 M)Ev(proj1 Link)(proj2 Link)Env NoAuth Run)as(site&last&v&To&Frame&Body&Exit).
pose proof(path_mapped _ _ _ _ M To)as Ms;pose proof(YI _ _ _ _ Body Ms)as Ml.
enough(Pmid:P mid).
{ destruct Pmid as(R&W&H&C);split;[exact R|split;[exact W|split;[|split;[exact C|split]]]].
- exact(eq_trans(H _(or_introl eq_refl))(proj2 Link)).
- apply(YdyT en mid fr cursor Record Logs);intros a A Loc;exact(H a(or_intror(or_introl(conj A Loc)))).
- intros a A;exact(H a(or_intror(or_intror A))). }
apply(Same last mid Exit).
refine(Yhpw P fr Record Move Heap Transfer raised site last msg key v Ms(eq_trans(f_equal(fun z=>FLOOKUP(globals z)(strlit "ev"))Frame)Ev)_(eq_trans(f_equal(fun z=>Yl z msg 24)Frame)Zero)(eq_trans(f_equal(fun z=>Yl z msg 32)Frame)Key)Body(Same en site Frame(conj Init(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)Rows))))_).
- destruct Link as(Dom&L);split;[rewrite(proj2 Ms);now rewrite<-(proj2 M)|exact(eq_trans(f_equal(fun z=>Yl z fr 112)Frame)L)].
- intros x fin v0 Earlier Addr Read(Rx&W&Cellx&RowsX).
pose proof(reached_trans _ _ _ _ _ _ To Earlier)as Nested.
assert(O:wrapper_packet_origin start lower pre_getter x msg packet).
{ destruct Origin as(o&ls&ret&V&E&Ex&C&N&Hp&Earlier0);exists o,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(YaP _ _ _ _ Nested)as T;rewrite Run,Read in T;cbn[snd]in T.
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0 key D U Pa Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root Nested)Read ltac:(lia)Room Range Sub Covered Addr Query)as Updates.
destruct(regular_account_read pre_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0(or_intror(or_intror eq_refl))ProofBatch0118.QcHF.pre_getter_checked D U Pa Nib Sponge Bl O(reached_trans _ _ _ _ _ _ Root Nested)Read ltac:(lia)Room Before Sub(ex_intro _ key(conj Addr Query))Updates Rx RowsX)as(RowsF&Rf&Keep).
split;[exact Rf|split;[exact(fun a A=>eq_trans(Keep a A)(W a A))|split;[|exact RowsF]]].
intros a A;transitivity(memory x a);[|exact(Cellx a A)].
pose proof(HighRange a A)as High.
exact(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en x fin v0 key a(w2n cursor)D U Pa Nib Sponge Bl Arr Floor O Root Nested Order High ltac:(lia)Read ltac:(lia)Room Sub Addr Query Rx).
Qed.
End QcHp.
Module QcHq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ Qaf QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QgE QbX Qda QaM.
Import SourceSemantics Parameters.
Import Qgk QOd QfF Qil Qap QbP QG QQ Qac Qah QbW Qaa QBz.
Import extra.
Theorem Yhpy input ctxt s0 k after child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaA after ->opened_child_layout after child ->FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->Yhy after child(rec+n2w 103)%w.
Proof.
intros D start At(Record&Active&other&Current&Gap)Cur.
rewrite Cur in Current;injection Current as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YkM _ _ _ _ _(proj2(proj2 preparation_origins)) (proj1 M)At eq_refl)as(x&Open&Call).
pose proof(YN _ _(proj1 M)_ _ Open)as Cx.
change(child_run root_open x YQY after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Ybqp L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>set(entry:=en)in*;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs&Args&Lookup&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Ybqp Lookup)as ->.
assert(Visit:reached QG.entry_call start Yf3 entry)by(eapply reached_child;[exact Open|unfold root_open;eapply bound_run;exact Enter]).
destruct(Ye8 input ctxt s0 k _ _ entry(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Parent).
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cont.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite Cx,Ybqp in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(YfI msg(eq_sym Shape))as[m ->].
assert(Kind:Ya entry(strlit "kind")(n2w 0))by(reflexivity).
assert(Msg:Ya entry(strlit "msg")m)by(reflexivity).
destruct(YcOC entry _ parent(n2w 0)m _(path_mapped _ _ _ _ M Visit)Parent Cont Kind Msg Body)as(c&r&Ret&Ac&Cr&Bound&Cells&Fresh&Order).
cbn[set_var set_locals globals]in Active,Cur;rewrite Active in Ac;injection Ac as<-;rewrite Cur in Cr;injection Cr as<-.
apply YdyQ;[exact Fresh|].
intros l data H B;pose proof(Order l data H B);rewrite Yq by(pose proof(w2n_lt child);lia);lia.
Qed.
End QcHq.
Module QcHr.
Import Qay Qao Qb6g QcHQ QcHU Qa2 Qgn QbDG Qw2 QcHV Qkj QaEz QcS Qdv QaE Qjx QbGD QcHk QcHm.
Import QaU Qaw Qij ProtectedGlobal Qa4.
Import QU2 QxH Qch.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QY QQ QfF Qez Qgk QaH QkY QaD Qb3 Qas Qae QZ Qac Qaa Qby QfA Qai QbL Qah QT QN QU QaT Qat Qm6 QcG.
Open Scope N_scope.
Import panLang.
Import QbKo QQt QcHC QkM QaM QcZ Qd7 QaG Qmv Qek QcK Qau Qdg QH4 QcHp QdZ Qan Qas Qbr.
Local Opaque evaluate Yi guestAst.
Import Q7P QcHe QbO QcHq QiK Qil QNY QboR QSx Qes Q2I QbBU Qb6c.
Section Child.
Context {F:Type}(entry start:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhpz:=forall s ls rt fr mid,caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->reached creation_body entry YfG s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycq,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->reg call ->(forall a,watch a ->memory call a=memory entry a) ->forall after last hp,table_heap_frame call after hp hp ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord fr)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")fr ->Ya after(strlit "msg")msg ->opened_child_layout after fr ->Ynz after fr ->Yl after fr 112=panSem.Word msg ->YdH after fr msg ->reg after ->commit_rows after tx fence ->Yl after msg 24=Word(n2w 0) ->(exists key,Yl after msg 32=Word key/\Ycg 20 owns key) ->(forall a,watch a ->memory after a=memory entry a) -> (forall p u r z,Y8s after p u fr r ->reached YaA after p u ->evaluate(p,u)=(r,z) ->lower<=clock z ->p<>Ya4 ->Yl u msg 104=Word(n2w 0) ->p=driver ->~YB2 u ->~YCI u ->Yf7k u fr ->Yl u fr 16=Word(n2w 0) ->Yny owns u ->YhpV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch u lower).
End Child.
Import QcHN QcHZ.
Theorem Yhq0 input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->(forall a,watch a ->exists b len,owns b len/\YD b len a) ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall a,watch a ->w2n pl<=w2n a) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->watch(msg+n2w 24)%w ->watch(msg+n2w 32)%w ->Yl entry msg 24=Word(n2w 0) -> (exists key,Yl entry msg 32=Word key/\Ycg 20 owns key) ->watch(msg+n2w 16)%w ->(exists sender,Yl entry msg 16=Word sender/\Ycg 20 owns sender) ->watch(msg+n2w 48)%w ->Yho1 entry msg fence ->(forall a,YT5 msg fence a ->watch a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbW bs tx log bo arr floor ->YbC entry log -> (forall s,caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->commit_rows s tx fence) ->Yhov entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->Yhpz entry start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->Yhob entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof.
intros D start U P Origin Root Owned Room Span Before Cover Digit Nib Sponge Bl Arr Floor Low Includes W24 W32 Zero(key&K&Query)W16(sender&SCell&SQ)W48 Env0 WatchEnv Away Geo Journal Rows Replay Sites s ls rt fr mid Path At Enter call Name Ev Time R Cells.
pose proof(Ybz creation_body entry YfG s _ _ Ycq ls rt At ltac:(split;reflexivity)Enter)as Inside.
assert(OriginCall:wrapper_packet_origin start lower Ycq call msg packet).
{ destruct Origin as(site&ls0&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls0,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inside))))))). }
set(wide:=Yai owns packet stop).
assert(Down:forall b len,wide b len ->owns b len)by(intros b len[B|[-> ->]];assumption).
assert(Lift:forall x:state 64 HostMemory.HostMemory,YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) <->YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros x;split;intros(G&Cat);split;try exact Cat.
- exact(Yen x bs tx msg fence first owns wide Down G).
- exact(Yen x bs tx msg fence first wide owns(fun b len O=>or_introl O)G). }
assert(Below:forall h,Yn call h ->forall a,watch a ->w2n a+8<=w2n h).
{ intros h H a W;pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;pose proof(Fits _ _ Owned);pose proof(Before a W);lia. }
enough(Broad:YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\forall a,watch a ->memory mid a=memory call a)by(exact(conj(proj2(Lift mid)(proj1 Broad))(proj2 Broad))).
refine(Yfnm input ctxt s0 k lower bo arr pl rows n bs ws D U P call mid fr msg tx log buf dir floor fence first packet stop owns watch OriginCall(reached_trans _ _ _ _ _ _ Root Inside)Ev Time Name Room Span Below(proj1(Lift call)R)_).
intros after last h OpenPath Frame Names Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle _ _ Init.
assert(Wa:forall a,watch a ->memory after a=memory entry a).
{ intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Cells a A)|exact(Below h(table_heap_before _ _ _ _ Frame)a A)]. }
assert(AtCall:commit_rows call tx fence).
{ change(commit_rows s tx fence);apply(Rows s Path).
pose proof(evaluate_clock _ _ _ _ Ev);change(clock mid<=clock s-1)in H;lia. }
assert(AfterRows:commit_rows after tx fence).
{ refine(YRq call after bs tx msg fence first owns h h(proj1 R)_ Frame AtCall).
apply Includes;left;left;left;unfold YbE;right;right;right;right;right;auto. }
pose proof(Sites s ls rt fr mid Path At Enter Name Ev Time R Cells after last h Frame Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle(proj2(Lift after)Init)AfterRows ltac:(unfold Yl;rewrite(Wa _ W24);exact Zero)ltac:(exists key;split;[unfold Yl;rewrite(Wa _ W32);exact K|exact Query])Wa)as Writers.
pose proof Cur as(rootRec&RootCur&RootLow&_).
pose proof Layout as(RootRecord&_&sameRec&RootKey&RootGap).
rewrite RootCur in RootKey;injection RootKey as<-.
set(cursor:=(rootRec+n2w 103)%w).
assert(Address:w2n cursor=w2n rootRec+103)by(unfold cursor;rewrite Yq by(pose proof(w2n_lt fr);lia);reflexivity).
set(Seed:=fun st:state 64 HostMemory.HostMemory=>commit_rows st tx fence/\FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rootRec) /\Yhy st fr cursor/\Yhs st fr/\Yl st fr 16=Word(n2w 0)).
assert(InitialStack:Yhs after fr/\Yl after fr 16=Word(n2w 0)).
{ destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ydfi input ctxt s0 k lower after D U1 P1(reached_trans _ _ _ _ _ _ Ra(YrU after))ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(other&rec0&_&_&_&Named0&_&_&Stack0).
unfold YF in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as<-;split;[exact Stack0|].
exact(YhpE input ctxt s0 k after fr D(reached_trans _ _ _ _ _ _ Ra(YrU after)) (proj1(proj2 Layout))). }
assert(InitialSeed:Seed after)by(exact(conj AfterRows(conj RootCur(conj(Yhpy input ctxt s0 k after fr rootRec D Ra Layout RootCur)InitialStack)))).
refine(Yfnu True Seed input ctxt s0 k lower bo arr pl rows n bs ws D U P after last fr msg tx log buf dir floor fence first packet stop owns watch Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle Room Span Init InitialSeed _ _ _ _ _ _ _).
- intros x y E Rx;change(Seed(Yj y));now rewrite E.
- intros x y hp Reg Frame0(Gl&Cells0) (Qx&NameX&LogsX&StackX&HeightX);split.
+refine(YRq x y bs tx msg fence first owns hp hp(proj1(proj2(Lift x)Reg))_ Frame0 Qx).
apply Includes;left;left;left;unfold YbE;right;right;right;right;right;auto.
+split;[now rewrite Gl|split;[|split;[exact(YfA3 x y fr rootRec RootRecord RootGap StackX Gl(Cells0 rootRec NameX))|]]].
2:{ rewrite<-HeightX;apply(Cells0 rootRec NameX).
pose proof(proj2(YeuK fr rootRec _ RootRecord RootGap(ex_intro _ 16(conj(or_intror(or_introl eq_refl))eq_refl))))as Above.
intro Same;rewrite Same,Yq in Above by(pose proof(w2n_lt fr);lia);lia. }
apply(YuF x y fr cursor RootRecord LogsX).
intros a Later;apply(Cells0 rootRec NameX);intro Equal;subst a;rewrite Yq in Later by(pose proof(w2n_lt fr);lia);lia.
- intros st(_&_&_&S)_;exact S.
- intros st ptr(_&NamedRec&Fresh&_)_ H;rewrite NamedRec in H;injection H as<-.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(YfCX st fr cursor ltac:(lia)Fresh).
- intros a A;destruct(Cover a A)as(b&len&O&Fit);exists b,len;exact(conj(or_introl O)Fit).
- intros p u r z Kind To Ex Tmath AtWords StartLink StartRows Placed G.
destruct(classic(p=Ya4))as[->|Remaining].
+destruct(Yhny entry after msg fence(proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(_&_&Env&Empty).
destruct Kind as[(_&Eq&raised&v& ->)|([Bad|(Bad&_)] &_)];try discriminate Bad.
pose proof(f_equal fst Eq:memory u=memory after)as Mem;pose proof(f_equal snd Eq:globals u=globals after)as Gl.
assert(Ru:reached QG.entry_call start Ya4 u)by(exact(reached_trans _ _ _ _ _ _ Ra To)).
assert(Ou:wrapper_packet_origin start lower Ya4 u msg packet).
{ destruct Oa as(site&ls0&ret0&V&E&Ex0&C&N&Hp&Earlier);exists site,ls0,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)Ru)as Mu.
destruct Layout as(Record&Active&rec&NameRec&GapRec).
destruct(YHk start u(evaluate_decls_functions _ guestAst s0 D)Ru)as(_&current&NameCur&fp&sp&Fp&Sp&Bound).
rewrite Gl,NameRec in NameCur;injection NameCur as<-.
rewrite RootCur in NameRec;injection NameRec as<-.
destruct(StartRows(or_introl eq_refl))as(RowsU&NameU&FreshU&StackU&HeightU).
assert(NameZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rootRec)).
{ rewrite(YbU _ _(@Yoh _ _)_(proj2 depth_frame_keys)u z _(proj1 Mu)Ex);exact NameU. }
assert(Order:YeK(w2n cursor)(globals u))by(exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]).
enough(B:YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory z a=memory u a) /\Yl z fr 112=Word msg/\commit_rows z tx fence/\Yhy z fr cursor/\forall a,YeuJ fr a ->memory z a=memory u a).
{ destruct B as(Rz&W&L&Qz&LogsZ&Fields).
pose proof(YfA4 u z fr raised v(proj1 Mu)StackU Ex Fields)as StackZ.
refine(conj(conj(proj1(Lift z)Rz)W)(conj(fun _ _=>L)(conj(fun _=>conj Qz(conj NameZ(conj LogsZ(conj StackZ(eq_trans(Fields _(ex_intro _ 16(conj(or_intror(or_introl eq_refl))eq_refl)))HeightU)))))_)));intros _ Bad;discriminate Bad. }
refine(Yhpx input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u z v key raised fr fence cursor D U P Nib Sponge Bl Arr Floor Ou Ru Ex Tmath Room(fun a W=>conj(Low a W)(Before a W))Includes Cover Record ltac:(lia)FreshU Order _ _ _ _ _ _ Query(proj2(Lift u)G)RowsU).
*unfold YF;now rewrite Gl.
*split;[exact(Ycr u fr 112 Mu Record ltac:(lia)eq_refl)|unfold Yl in*;now rewrite Mem].
*unfold Yl in*;now rewrite Mem.
*unfold Yl in*;now rewrite Mem.
*unfold Yl;rewrite Mem,(Wa _ W24);exact Zero.
*unfold Yl;rewrite Mem,(Wa _ W32);exact K.
+assert(Code:Yl u msg 104=Word(n2w 0)).
{ unfold Yl;pose proof(WatchEnv _(or_intror(or_intror eq_refl)))as Seen.
rewrite(AtWords _ Seen),(Wa _ Seen);exact(proj2 Env0). }
pose proof(Writers p u r z Kind To Ex Tmath Remaining Code)as SitesAt.
destruct(bool_decide(p=driver))eqn:IsDriver.
*apply bool_decide_spec in IsDriver;subst p.
destruct Kind as[(Wrong&_)|(_&v& ->)];[contradiction|].
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start) (reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Restore:YhpL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch driver u lower).
{ intros q args x body ls0 rt0 out fin Hit.
exact(Yhow entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)Root)Includes Room Cover Replay q args x body ls0 rt0 out fin(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Hit)))). }
destruct(Placed I eq_refl)as(StackHead&LogsHead&Height&ActiveHead&HeadLink).
assert(TargetOwned:Yny owns u).
{ intros ev0 A;unfold YF in A,ActiveHead;rewrite ActiveHead in A;injection A as<-.
exists msg,key;split;[|split;[exact HeadLink|split;[|exact Query]]].
- pose proof(proj1(proj2(Lift u)G))as(hp0&os&fs&warm&Ptr0&Al0&Max0&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
destruct(Bounds _ _ Owned)as(_&_&Top);change(w2n hp0<=scratchStart)in Max0;lia.
- unfold Yl;rewrite(AtWords _ W32),(Wa _ W32);exact K. }
assert(Effect:YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\forall a,watch a ->memory z a=memory u a).
{ destruct(classic(YB2 u))as[Stopped|ActiveRoot].
- exact(Yew4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch u z v Mu Owned Room Stopped Ex(proj2(Lift u)G)).
- destruct(classic(YCI u))as[Matched|Different].
+destruct(Yaz YA driver u)as(cost&Work).
exact(proj2(Yhp3 u z v cost bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch Mu Matched Owned Room Before Ex Work(proj2(Lift u)G))).
+exact(YhpW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch start u z v lower(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start) (reached_trans _ _ _ _ _ _ Ra To)Mu Owned Room Before Ex Tmath(fun en fin rv=>YfK8 input ctxt s0 k en fin pl rv D Digit) (Includes _ _(or_introl(Ylb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)))Bl Floor Arr Low(fun en fin val target ev0 rec0 origin Hit=>YhpD input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch YaA after D U P Nib Sponge Bl Arr Floor Oa Ra Room(fun x X=>conj(Low x X)(Before x X))Includes Cover en fin val target ev0 rec0 origin(reached_trans _ _ _ _ _ _ To Hit))TargetOwned ltac:(intros ev0 A;unfold YF in A,ActiveHead;rewrite ActiveHead in A;injection A as<-;unfold Ybw;rewrite Height;reflexivity)StackHead Restore(SitesAt eq_refl ActiveRoot Different LogsHead Height TargetOwned) (proj2(Lift u)G)). }
destruct Effect as(Gr&W).
split;[exact(conj(proj1(Lift z)Gr)W)|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ SiteEq;discriminate SiteEq]]].
*destruct Kind as[(Wrong&_)|([Wrong|(-> &NQ&Active&Fr&Empty&rec&Cur0&Low0&Gap)] &v& ->)].
-- contradiction.
-- subst p;rewrite(proj2(bool_decide_spec _)eq_refl)in IsDriver;discriminate.
-- pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start) (reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Ou:wrapper_packet_origin start lower(Yh guestFn_frame_start)u msg packet).
{ destruct Oa as(site&ls0&rt0&V&E&Ex0&C&N&Hp&Earlier);exists site,ls0,rt0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
assert(J:forall x,reached(Yh guestFn_frame_start)u(Yh guestFn_move_ether)x ->YbC x log).
{ intros x Visit;refine(Yl8 creation_body entry _ x log(proj1(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)Root))ltac:(split;reflexivity)_ Journal).
exact(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Visit))). }
assert(Target:Yl u msg 32=Word key)by(unfold Yl;rewrite(AtWords _ W32),(Wa _ W32);exact K).
assert(SenderU:QPu.YOX u bs tx msg fence first).
{ exists sender,owns;split;[unfold Yl;rewrite(AtWords _ W16),(Wa _ W16);exact SCell|exact(conj SQ(proj1(proj2(Lift u)G)))]. }
destruct(StartRows(or_intror eq_refl))as(ReadyU&CurU&LogsU&_).
assert(StartLogs:exists ptr,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w/\w2n ptr+104<=w2n fr/\Yhy u fr(ptr+n2w 103)%w).
{ exists rootRec;split;[exact CurU|split;[change(scratchStart<=w2n cursor);lia|exact(conj RootGap LogsU)]]. }
pose proof(Yhpn input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u fr D U P Nib Sponge Bl Arr Floor Ou(reached_trans _ _ _ _ _ _ Ra To)Room(fun a W=>conj(Low a W)(Before a W))Includes Cover(ex_intro _ key(conj Target Query))Active Fr(StartLink I eq_refl)Away Geo J StartLogs ReadyU SenderU)as Actions.
set(seen:=fun a=>watch a \/YfaN fr a).
assert(ActionsFields:YfaQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen u lower).
{ intros en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx)as((Rt&Keep) &Logs).
split;[|exact Logs];split;[exact Rt|intros a[Aw|Field];apply Keep;[exact(or_introl Aw)|right;exact(proj2(YfaO fr rec a Fr Gap Field))]]. }
assert(SeedStart:Y4o u fr(w2n rec+104)).
{ rewrite Cur0 in CurU;injection CurU as Erec;subst rec.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(YfCX u fr cursor ltac:(lia)LogsU). }
destruct(YfaR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen True u z fr rec v lower Mu Owned Room ltac:(intros a[Old|Field];[exact(or_introl(Before a Old))|exact(or_intror Field)])Active Fr Empty Cur0 Low0 Gap(or_intror(conj(or_introl(WatchEnv _(or_intror(or_intror eq_refl))))(conj Code(conj(StartLink I eq_refl)ActionsFields))))Ex Tmath(proj2(Lift u)G) (fun _=>SeedStart))as(Gr&W&Vec).
split;[exact(conj(proj1(Lift z)Gr)(fun a A=>W a(or_introl A)))|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ _;split;[intros a Field;exact(W a(or_intror Field))|intros ptr Found;rewrite Cur0 in Found;injection Found as<-;exact(Vec I)]]]].
- intros depth finish v handler done Dp E Rv Reach Same L Snap(bank&Bank&SavedCell)Kept Ex G.
assert(Md:mapped depth)by(exact(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)(reached_trans _ _ _ _ _ _ Ra Dp))).
destruct(Yhny entry after msg fence(proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(MsgCap&_&Env&Empty).
pose proof(f_equal fst E:memory depth=memory after)as Mem.
pose proof(f_equal snd E:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Fields:Yer fr)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth fr _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(Match:YCo handler).
{ apply Snap;rewrite<-Gl;refine(Yd8I depth finish fr msg fence _ Md _ Rec Fields _ MsgCap _ _ Rv _); [rewrite Gl;exact(proj1(proj2 Layout))|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|reflexivity]. }
assert(Active:YF handler fr).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Rv),Gl.
exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite L).
pose proof(proj2(Lift handler)G)as LocalReg.
assert(Cell:Yl handler msg 48=Word bank).
{ unfold Yl in*;rewrite(Kept _ W48);exact SavedCell. }
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Yhpr start handler done lower fr msg bank(ValWord fr)bs pl rows n bo arr tx log buf ws dir floor fence first owns packet(w2n stop-w2n packet) (conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)) (Yaa _ _ _ D)U1 P1(reached_trans _ _ _ _ _ _ Ra Reach)ltac:(pose proof(YaP _ _ _ _ Reach)as Tdone;rewrite Run,Ex in Tdone;cbn[snd]in Tdone;pose proof(evaluate_clock _ _ _ _ Ex);lia)Rec Active Hmsg Match Bank Cell Ex Owned Room LocalReg)as(Final&Words).
split;[exact(proj1(Lift done)Final)|intros a W;exact(Words a(Before a W))].
Qed.
End QcHr.
Module QcHs.
Import Base.
Import words.
Import panSem.
Import QZ Qek QaR.
Import QPu Q9Y QkM.
Lemma Yhq1 {F}(s:state 64 F)bs tx msg fence first(owns extra:word 64->N->Prop)key:let current:=fun b len=>owns b len \/extra b len in Y7 s bs tx msg fence first current ->Ycg 20 current key ->YOX s bs tx msg fence first ->exists(both:word 64->N->Prop)sender,let wide:=fun b len=>owns b len \/both b len in Y7 s bs tx msg fence first wide/\Ycg 20 wide key/\ Yl s msg 16=Word sender/\Ycg 20 wide sender.
Proof.
intros current Tables(Fit&Cover) (sender&region&Cell& (SFit&SCover) &SGroup).
exists(fun b len=>extra b len \/region b len),sender;cbv zeta.
split.
- refine(Yen s bs tx msg fence first _ _ _(YrV s bs tx msg fence first current region Tables SGroup)).
unfold current;tauto.
- split;[split;[exact Fit|]|split;[exact Cell|split;[exact SFit|]]].
+intros a W;destruct(Cover a W)as(b&len&R&C);exists b,len;unfold current in R;tauto.
+intros a W;destruct(SCover a W)as(b&len&R&C);exists b,len;tauto.
Qed.
End QcHs.
Module QDM.
Import QTx Qgn QU2 QaR Qek QcHF QcHN QcHH Qab Qdv QPC QaE QcHB QcHE QcHA QcHO Q7P Qb4Y QbRY Qaj.
Import panLang.
Import QcHP QcHr QQp Qaa QZ.
Import string.
Import mlstring.
Import QU QcHD.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcHC QaU QzZ QbP Qaw Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qau Qas QaD Qb3.
Open Scope N_scope.
Section Updates.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs ws:word 64).
Definition Yhq2 msg tx log buf dir floor fence first base(watch:word 64->Prop):=forall en mid val packet stop,let child:=Yh guestFn_process_create_message in let owns:=Yai base packet stop in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->(forall a,watch a ->w2n a+8<=w2n packet) ->Ya en(strlit "msg")msg ->Yl en msg 24=Word(n2w 0) ->Yho1 en msg fence ->Yho8 en bs tx msg fence first owns ->registered en ->forall key(extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in Yl en msg 32=Word key ->Y7 en bs tx msg fence first protected ->Ycg 20 protected key ->let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in Yhox en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen(Yhpz en start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen).
End Updates.
Import SourceSemantics.
Import Qb4A Qb49 Qai QdZ Qan QaR QhW Qh9 QY QU.
Import panProps.
Import QGI Qb48 Qah QkM QPu QVe QcHs.
Definition YEr {F}(s:state 64 F)bs tx log msg fence first owns:=Yho8 s bs tx msg fence first owns/\YbC s log/\Yho1 s msg fence/\Yl s msg 24=Word(n2w 0) /\Yy2 s msg/\YOX s bs tx msg fence first.
Lemma Yhq3 {F}(s t:state 64 F)bs tx log msg fence first owns:Yj t=Yj s ->YEr s bs tx log msg fence first owns ->YEr t bs tx log msg fence first owns.
Proof.
intros E(Rows&J&Env&Z&Loc&Sender);split;[exact(Yho9 s t bs tx msg fence first owns E Rows)|].
split;[change(YbC(Yj t)log);now rewrite E|].
split;[apply(Yho2 s t msg fence Env);intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|].
split;[unfold Yl in*;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|split;[|exact(Yhnx s t bs tx msg fence first E Sender)]].
apply(YKr s t msg);[unfold Yl;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|exact Loc].
Qed.
Import QKM Qaz.
Theorem Yhq4 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) -> (forall a,watch a ->exists b len,base b len/\YD b len a) ->YbW bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->w2n(YE bs)+52<=w2n arr+128 -> (forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->Yhq2 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YeqX start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch(fun en packet stop=>Y45 en bs tx msg fence first(Yai base packet stop) /\YwZ en tx fence/\YbC en log/\Yho1 en msg fence/\Yl en msg 24=Word(n2w 0) /\Yy2 en msg/\YOX en bs tx msg fence first) (fun st packet stop=>YEr st bs tx log msg fence first(Yai base packet stop)).
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid child val packet stop owns registered[[-> ((KeyRegion&Target) &InitialStorage&InitialNames&Env&Zero&Loc&SenderSeed)]|(-> &Named&Seed&Names&Env&Zero&Loc&SenderSeed)]Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct KeyRegion as(key&previous&Addr&Gr0&Q0).
destruct(Yhq1 en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)as(extra&sender&Gr&Operand&SenderCell&SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yho0 en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:YwZ mid tx fence/\YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _(ex_intro _ key(conj Addr Operand))_(conj Gr(proj2 Init))InitialStorage).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
split.
{ apply(Yepx en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen(path_mapped _ _ _ _ M Root)).
- intros b len[B|B];left;[left;now apply Included|now right].
- intros a[W|Fields].
+destruct(Covered a W)as(b&len&R&C);exists b,len;split;[left;now left|exact C].
+exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold YD;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Broad as(AfterStorage& (Final&Cat) &Keep);split.
{ intros _;split.
2:{ split;[|split;[apply(Yho2 en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold Yl;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(YKr en mid msg(Keep _(or_intror(or_introl eq_refl)))Loc)|];exists sender,wide;split;[unfold Yl;rewrite(Keep _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(Yeqa(Yh guestFn_account_deployable)en mid _ log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold Yl;rewrite(Keep _(or_intror(or_introl eq_refl)));exact(Target key Addr). }
split;[split;[|exact Cat]|intros a W;exact(Keep a(or_introl W))].
exact(Yen mid bs tx msg fence first wide owns(fun b len R=>or_introl R)Final).
- destruct(proj2 Seed)as(target&previous&TargetCell&Gr0&Q0).
destruct(Yhq1 en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)as(YM8&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
set(protected:=fun b len=>owns b len \/YM8 b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init target YM8 TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yho0 en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a[W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&H&BoArr&ArrTx&_);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YD b len a).
{ intros a[A|Fields].
- destruct(Covered a A)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YD;lia]. }
assert(BroadKey:Yho3 en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yen en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
split;[intro Wrong;discriminate Wrong|].
enough(Broad:YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) /\forall a,seen a ->memory mid a=memory en a).
{ destruct Broad as((Gr&Cat) &W);split;[split;[|exact Cat]|intros a K;exact(W a(or_introl K))].
exact(Yen mid bs tx msg fence first protected owns(fun b len O=>or_introl O)Gr). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Nonce:YhoY en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(Yl8(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YRg u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(Yfr7 u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Path))(Arg key Key)Query _ Room _ AwaySeen Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root Path)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yl en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->YhoW t bs tx msg fence first protected/\reg t/\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(Yhp2 en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold&NamedKey&KeptKey&Rt&Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b&len&O&C);exact(Keep b len a O C)]. }
assert(Hashed:Yhok en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhoz en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen(path_mapped _ _ _ _ M Root)_ Names Bounds Room BeforeSeen _ AwaySeen _(fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V)KeyEnd _(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))_).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(Yhoi input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root Visit)Ev Cut Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _ Arg Query R).
+destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))).
+intros b len B;apply Cover,Protect;exact B.
+intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a[W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&_&_&TxEnd&_);lia].
- destruct Published as((Opened&Replay) &Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(Yhq0 input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect(or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl))Zero(ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))Env(fun a W=>or_intror(or_intror(or_intror(or_introl W))))AwaySeen Bounds Names(fun s Path Cut=>Yhp0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen s(fun st=>commit_rows st tx fence) (path_mapped _ _ _ _ M Root)Named(proj1(proj1 Seed))Path Cut(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen ltac:(intros x y E Q;change(commit_rows(Yj y)tx fence);now rewrite E)ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K&Ry&_);exact(conj K Ry))Nonce(conj TargetTables(proj2 Init)))Replay Opened). }
assert(Calls:Yhof en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhol en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start M(Yaa _ _ _ D)Root _(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)_ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
refine(Yhog en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen mid val(path_mapped _ _ _ _ M Root)Run Time(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen _ _ Named(proj1(proj1 Seed))Mark(Yhp1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)Nonce)Calls(conj TargetTables(proj2 Init))).
+exact(QbP.Ye8 input ctxt s0 k QG.entry_call _ en _ D Root(or_introl eq_refl)).
+intros s t fr Visit Exec;pose proof(YaP _ _ _ _ Visit)as T;change(clock(snd(evaluate(Yh guestFn_process_create_message,en)))<=clock(snd(evaluate(QaH.Ycq,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(QzZ.YcTM start s t _ fr lower M(Qaw.Yaa _ _ _ D)_ _(or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Visit)Exec ltac:(lia)).
*intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia)Arena).
*intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia)S A).
Qed.
End QDM.
Module QcHt.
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
Import QN QT QU QQ QaQ QiF Qef Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qnj Qai QG Qha QgV Qaem Qow.
Import alignment.
Import Qa5 QhI QaM Qdx Qeq QdD Qha QbB Qak QgG QgI Qel QdR Qa7 QPN QgV QaX QbN QD0.
Example settled_output_route:unique_route[binding_tail](Yaeu "used_before_refund")YcT Yee.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhq5 {F}(start s:state 64 F)lower bo:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yee s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->exists out,Ya s(strlit "out")out/\w2n bo+88<=w2n out/\w2n out+96<=dimword 64/\YkB(YlB(w2n out+96))s.
Proof.
intros M B Prior Saved Site Time Name.
destruct(YeX _ _ _ _ _ _ settled_output_route(proj1 M)Site)as(c&At&q&u& [= <-] &Edge&_& <-).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ymq _ _ _ _ _ _ _ _ c u settled_output_route C Edge)as(pc&ls&rt&val&z&Entry&Returned& ->).
pose proof Entry as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybk,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock c))in*.
assert(W:reached QG.entry_call start Ybk en)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]).
destruct(YzA en z val C Returned)as(out& -> &Heap&Room).
destruct(YdKG start en z lower out M B Prior Saved W Time Returned)as(b&Hb&Gap&Fit).
change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo))in Name;rewrite Name in Hb;injection Hb as<-.
pose proof(YbjF _ _ _ Returned)as Earlier.
destruct(YdIz start en(lower+1)M B Prior Saved W ltac:(change(lower<=clock z)in Time;lia))as(b&h&_&Hp&_&Top).
rewrite Heap in Hp;injection Hp as<-.
exists out;split;[apply YaS|split;[exact Gap|split;[exact Fit|exact(YbjH en z out C Heap Top Returned)]]].
Qed.
End QcHt.
Module QcHu.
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
Import QN QT QQ QaQ Qaa QiF Qef Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qnj Qha QgV Qaem Qow.
Import alignment.
Import Qav QhI QaM Qdx Qac Qkx Qeq QdD Qha QYA QVH Qbd QaW Qbs QbC QbN QUl.
Theorem Yhq6 {F}(s u:state 64 F) (out:word 64):mapped s ->YkB(YlB(w2n out+96))s ->reached Yb9 s YdK4 u ->exists dst,eval u(YdK3(strlit "stable_lp"))=Some(ValWord dst) /\w2n out+96<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed&Root&Bad&Shapes&Ex).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p&x&Read&Seen&Path).
pose proof(Yc7 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YdTl _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:YdTl p=YdTm)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(YdTn _ Eq)as(rest& -> &Off).
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(q&y&E&Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x YdK1=Some ?val|- _=>destruct(YdK2 s x out _ val M Floor Seen V)as(data& -> &Older&Hi)end.
destruct(Ya3 _ _ _ _ Next)as[(E0&_)|(q&z&E0&R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(YaR _ _ Ex YdTk(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YN _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(YdTk,_)=(None,?z) |- _=>destruct(Yc5 _ _ _ _ Zero)as(v& [= <-] & ->)end.
destruct(Ya3 _ _ _ _ R0)as[(E1&_)|(q&w&E1&R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached YdK7 ?st _ _=>assert(Init:YdK8 st data)end.
{ exists 0;split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with YdK8 ?st _=>destruct(YdKD st _ data _(path_mapped _ _ _ _ M Seen)Init R1)as(i&D&I&Fit)end.
exists(data+n2w(i*8))%w;split;[exact(YdK9 u _ data i D I)|rewrite Yq by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _=>pose proof(YaR _ _ Ex tail st YdK4 u ltac:(eapply YfE;[|exact E1];exact(YN _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
End QcHu.
Module QcHv.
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
Import QN QT QU QQ QaQ Qaa QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QdC Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM QbK Qdx Qaq Qac Qkx QzK QdC Qeq QdD Qha Qaen Qak QgI Qa7 QPN QE8 QcHu QVH QUB Qb2V.
Lemma Yhq7 {F}(s:state 64 F) (out:word 64)frame p args: (forall a,cells frame a ->w2n a+8<=w2n out) ->mapped s ->YkB(YlB(w2n out+96))s ->YJ p(strlit "lst_new")args ->YcR Yb9 s(fun st=>holds frame(memory st))p(strlit "lst_new")args.
Proof.
intros Low M Floor Here.
intros u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(Re:reached Yb9 s(Yh guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(Yqf _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Re eq_refl)as(hp&Heap&Old&Limit).
apply(holds_local frame(memory en)(memory v));[|exact Live].
intros a Owned;exact(YdJn en v hp r a(path_mapped _ _ _ _ M Re)Heap Limit ltac:(pose proof(Low a Owned);lia)E).
Qed.
Theorem Yhq8 {F}(s:state 64 F) (out:word 64)frame:mapped s ->YkB(YlB(w2n out+96))s -> (forall a,cells frame a ->w2n a+8<=w2n out) ->YdKH s frame -> (forall p,List.In p(invariant_sites YNn Yb9) ->YdJi p=true ->YdKF p=false ->Yez Yb9 s(fun st=>holds frame(memory st))p) /\ (forall p f args,List.In p(invariant_sites YNn Yb9) ->YdJj f=true ->YJ p f args ->YcR Yb9 s(fun st=>holds frame(memory st))p f args).
Proof.
intros M Floor Older(Writes&Calls);split.
- intros p In Store Counter;destruct(classical_dec(p=YdJq))as[->|Other].
+intros u r v At Live Run Flow;destruct(YdJx s u out M Floor At)as(hp&Ptr&Bound&Cap).
apply(holds_local frame(memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
refine(proj2(proj2(YekB u v _ _ _ a r(path_mapped _ _ _ _ M At) (Ybj _ _ _(n2w 8)Ptr)_ Run))).
rewrite Yq by(change(w2n hp<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia);lia.
+destruct(classical_dec(p=YdK4))as[->|NotCopy];[|exact(Writes p In Store Other NotCopy Counter)].
intros u r v At Live Run Flow;destruct(Yhq6 s u out M Floor At)as(dst&Addr&Bound).
apply(holds_local frame(memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
exact(proj2(proj2(YekB u v _ _ dst a r(path_mapped _ _ _ _ M At)Addr ltac:(lia)Run))).
- intros p f args In Writer Here;destruct(classical_dec(f=strlit "lst_new"))as[->|Other];[exact(Yhq7 s out frame p args Older M Floor Here)|exact(Calls p f args In Writer Other Here)].
Qed.
End QcHv.
Module Q2d.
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
Import QN QT QU QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV QZ Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qha QbX Qagm QEY QWA Qam QZ Qdd.
Local Opaque Ybc.
Lemma Yhq9 {F} high(s:state 64 F)j dst:Ya s(strlit "index")(n2w j) ->eval s(YTl high)=Some(ValWord dst) ->exists bo arr,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yl s bo 32=panSem.Word arr/\ dst=(arr+n2w(16*j+(if high then 8 else 0)))%w.
Proof.
intros Id V;destruct high;cbn[YTl List.app eval extra.OPT_MMAP]in V;rewrite Id in V;destruct(eval s(Ybc(strlit "bo")32))as[[[a]|xs|nm xs]|]eqn:A;try discriminate V.
all:destruct(YavC _ _ _ A)as(bo&Bo&Cell);exists bo,a;split;[exact Bo|split;[exact Cell|]].
- change(Some(ValWord(a+((n2w j*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord dst))in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w in V;injection V as<-;replace(16*j)with(j*16)by lia;reflexivity.
- change(Some(ValWord(a+((n2w j*n2w 16)+n2w 0))%w)=Some(ValWord dst))in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w in V;injection V as<-;replace(16*j+0)with(j*16)by lia;reflexivity.
Qed.
End Q2d.
Module QcHw.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import Qdc QbB QgG Qa5 QiZ.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qag Qkx.
Local Opaque guestAst Yi Ybk Yee.
Example receipt_keeps_block_name:keeps_key(strlit "bo")Yoq Yb9=true.
Proof. vm_compute;reflexivity. Qed.
End QcHw.
Module QcHx.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QaW.
Import words.
Import Qdc QbB QaW QgG Qa5 QiZ QU.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QZ Qag Q2d QVc QEY Qkx.
Local Opaque guestAst Yi Ybk Yee.
Import QcHw QZu QEM QBN QgG Qaa.
Local Opaque guestAst Yi Ybk Yee.
  Example field_store_sites:Ye1 YdVR Yb9= [panLang.Store(YTl false)(YZd false);panLang.Store(YTl true)(YZd true);panLang.Store(YTl false)(YZd false);panLang.Store(YTl true)(YZd true)].
Proof. vm_compute;reflexivity. Qed.
Lemma YhqA {F}(s w:state 64 F)a e:code s=Yi ->reached Yb9 s(panLang.Store a e)w ->YdVR(panLang.Store a e)=true ->exists high,a=YTl high/\e=YZd high.
Proof.
intros C At Mark;pose proof(Yc7 YdVR Yb9 s w _ C At Mark)as I.
rewrite field_store_sites in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as<- <-; [exists false|exists true|exists false|exists true];auto.
Qed.
  Lemma YhqB {F}(caller:state 64 F)(bo arr out:word 64)(j n:N):code caller=Yi ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->Ya caller(strlit "index")(n2w j) ->j<n ->w2n bo+88<=w2n arr ->w2n arr+16*n+16<=w2n out ->YdVj caller bo arr.
Proof.
intros C Bo Id Count Above Room a e w dst At Mark Fw D.
destruct(YhqA caller w a e C At Mark)as(high& -> & ->).
assert(Iw:Ya w(strlit "index")(n2w j))by(unfold Ya;rewrite(Yeht high caller w C At);exact Id).
destruct(Yhq9 high w j dst Iw D)as(b&p&B&Cell& ->).
rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ C receipt_keeps_block_name At)),Bo in B.
injection B as<-;unfold Yl in Cell;unfold field_word in Fw;rewrite Fw in Cell;injection Cell as<-.
intro E;apply(f_equal w2n)in E;pose proof(w2n_lt out)as Top.
destruct high;rewrite !Yq in E by lia;lia.
Qed.
  End QcHx.
Module QcHy.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM QbK Qdx Qkx Qha QgI Qa7 QPN QE8 QVH QUB QUl QYA QEY QVc QTU Qagm.
Definition YhqC {F}(s:state 64 F)frame:=forall high u dst,reached Yb9 s(Store(YTl high)(YZd high))u ->eval u(YTl high)=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Theorem YhqD {F}(s:state 64 F)frame:code s=Yi ->YhqC s frame ->YdU9 s frame ->forall p,List.In p(invariant_sites YNn Yb9) ->YdJi p=true ->p<>YdJq ->p<>YdK4 ->YdKF p=false ->Yez Yb9 s(fun st=>holds frame(memory st))p.
Proof.
intros C Fields Slots p In Store Length Element Counter.
assert(L:YdJr p=false)by(destruct(YdJr p)eqn:Test;[apply YdK0 in Test;contradiction|reflexivity]).
assert(El:YdTj p=false).
{ destruct(YdTj p)eqn:Test;[|reflexivity].
assert(J:List.In p(filter YdTj(invariant_sites YNn Yb9)))by(apply filter_In;auto).
rewrite(proj2 remaining_stores_checked)in J;destruct J as[<-|[]];contradiction. }
assert(J:List.In p(filter YdTw(invariant_sites YNn Yb9))).
{ apply filter_In;split;[exact In|unfold YdTw;now rewrite Store,Counter,L,El]. }
rewrite(proj1 remaining_stores_checked)in J;apply in_map_iff in J as([a e] & <- &Member).
intros u r v At Live Run Flow;cbn[fst snd]in*.
apply(holds_local frame(memory u)(memory v));[|exact Live];intros addr Own.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u a)as[[[dst]| |]|]eqn:A;try solve[injection Run as _<-;reflexivity].
destruct(eval u e)as[value|]eqn:V;[|injection Run as _<-;reflexivity].
destruct(YdTx s u a e value C At Member V)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)));injection Run as _<-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|Ne];[|reflexivity].
assert(Ne:addr<>dst).
{ destruct Member as[H|[H|[H|[H|[]]]]];injection H as<- <-.
- exact(Fields false _ _ At A addr Own).
- exact(Fields true _ _ At A addr Own).
- exact(YdUD false s u frame dst C Slots At A addr Own).
- exact(YdUD true s u frame dst C Slots At A addr Own). }
congruence.
Qed.
End QcHy.
Module QcHz.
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
Import QN QT QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qaq Qkx Qak Qac QPN Qbe Qaf.
Import Qdc QdD ProtectedGlobal Qeq.
Import QGc QXz Qan QaQ Qagm Qah8 QbK Qdx QE8 QgI.
  Import QBN Qah9 QcHy QTU.
Lemma YhqE {F}(s:state 64 F) (out:word 64)frame p args:mapped s ->YkB(YlB(w2n out+96))s ->YdUb s out ->YdVm frame(w2n YG)(w2n out) ->YJ p(strlit "encode_receipt")args ->YcR Yb9 s(fun st=>holds frame(memory st))p(strlit "encode_receipt")args.
Proof.
intros M Floor Sponge Window Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached Yb9 s(Yh guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct(YdVe s out M Floor _ Re)as(hp&H&Low&Hi).
pose proof(YdVd s M _ Re(proj2 Sponge))as Actual.
apply(holds_local frame(memory(set_locals ls(dec_clock u))));[|exact Live].
intros a Owned;destruct(Window a Owned)as(Bottom&Top).
exact(YdVK _ v hp _ _ _ rv(path_mapped _ _ _ _ M Re)H Hi Actual E a Bottom ltac:(lia)).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(YdVW u args ls rt err v Cu Enter E).
Qed.
Theorem YhqF {F}(s:state 64 F) (out:word 64)frame:mapped s ->YkB(YlB(w2n out+96))s ->YdUb s out ->YdVm frame(w2n YG)(w2n out) ->YhqC s frame ->YdU9 s frame -> (forall p f args,List.In p(invariant_sites YNn Yb9) ->(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YJ p f args ->YcR Yb9 s(fun st=>holds frame(memory st))p f args) ->YdKH s frame.
Proof.
intros M Floor Sponge Window Fields Slots Mutators;split;[exact(YhqD s frame(proj1 M)Fields Slots)|].
intros p f args In Writer Other Here;unfold YdJj,receipt_writers in Writer.
apply existsb_exists in Writer as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In k[strlit "create_ether";strlit "lst_new";strlit "encode_receipt";strlit "lst_push";strlit "clear_account_preserving_balance"])in K.
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Mutators _ _ _ In(or_introl eq_refl)Here).
- contradiction.
- exact(YhqE s out frame p args M Floor Sponge Window Here).
- exact(YdUC s frame p args(proj1 M)Slots In Here).
- exact(Mutators _ _ _ In(or_intror eq_refl)Here).
Qed.
End QcHz.
Module QcI0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaQ QJ Qkx QE8 QbK Qaq Qab QcHy.
Open Scope N_scope.
Local Opaque evaluate.
Definition YhqG {F}(s:state 64 F)frame:=YhqC s frame/\ forall p f args,List.In p(invariant_sites YNn Yb9) -> (f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YJ p f args ->YcR Yb9 s(fun st=>holds frame(memory st))p f args.
End QcI0.
Module QIB.
Import QaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qae Qab QT Qad.
Open Scope N_scope.
Import Qcb.
Import Qh5.
Import Qa9 Qat QaT Q3p.
Import QCB Qgw ProtectedGlobal.
Local Abbreviation body:=(Yh guestFn_lst_push).
Definition YhqH {F}(s:state 64 F)(hp:word 64)bs pl rows n bo arr cell(read:word 64->Prop):Prop:= (forall a,read a ->w2n a+8<=w2n hp) /\ read(bo+n2w 64)%w/\ forall(t:state 64 F)top,Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbR t bo arr pl rows n bs cell.
Definition YhqI {F}(s:state 64 F)l bs pl rows n bo arr cells:=exists hp data count cap,Yn s hp/\w2n hp<=w2n Yy/\16*cap<dimword 64/\count<=cap/\ YeR s l data count cap/\forall c,cells c ->exists read,YhqH s hp bs pl rows n bo arr c read/\ (forall off,List.In off[0;8;16] ->~read(l+n2w off)%w) /\ (count<cap ->~read(data+n2w count*n2w 8)%w).
End QIB.
Module Q3j.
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
Import Qe0 QJ SiteTracker QG QQ QN QT Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QZ QbY Qdc QgI QaM Qab QY6.
Import QTU QvO.
Import QTw QaL QcO QaC Quu QaZ QbC QRB QNW.
Import QIB Qcb Q1R ProtectedGlobal Qa4 QaO QaQ.
Example raw_row_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 5)Yxs)Yha=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhqJ {F}(s t:state 64 F)hp top bs pl rows n bo arr cell read:YhqH s hp bs pl rows n bo arr cell read ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YhqH t top bs pl rows n bo arr cell read.
Proof.
intros(Below&Count&Frame)Grow D B W K;split;[intros a R;specialize(Below a R);lia|split;[exact Count|]].
intros u stop H Range Du Bu Wu Ku;apply(Frame u stop H ltac:(lia)(eq_trans Du D)(eq_trans Bu B)).
- intros a R;exact(eq_trans(Wu a R)(W a R)).
- intros k In;exact(eq_trans(Ku k In)(K k In)).
Qed.
Definition YhqK {F}(s:state 64 F)bo arr pl rows n bs cell l(read:footprint):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yan s bo 40 l/\ read(bo+n2w 40)%w/\YEh s l read/\ exists hp,Yn s hp/\YhqH s hp bs pl rows n bo arr cell read.
Lemma YhqL {F}(s t:state 64 F)bo l read hp:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 40 l ->YEh s l read ->Yn s hp ->evaluate(Yxs,s)=(None,t) ->exists top,Yn t top/\w2n hp<=w2n top.
Proof.
intros M Bo(Dom&Ptr) (old&data&count&cap&H&Words&Pos&Size&Head& (End&Limit) &_)Hp Run.
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y37 false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHU _ _ _ _ _ _ _ Run)]]. }
destruct(Ya5 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YdUA false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YOd s _ _ _(YdQ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybc(strlit "bo")(YUs false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call;destruct Words as(Base&Len&K).
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(Ye9I(YN1 s l)z l hp count cap 8 rv M Hp Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Call)as(Frontier&Gain).
destruct(Yc5 _ _ _ _ Step)as(value&_& ->).
set(stop:=if count<?cap then hp else Yac hp(n2w(8*cap*2)))in*.
exists stop;split;[unfold Yn;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop));rewrite(proj2(Ybr _ _ _ _ Store));exact Frontier|lia].
Qed.
Theorem YhqM {F}(s t:state 64 F)bo arr pl rows n bs cell l read:mapped s ->YhqK s bo arr pl rows n bs cell l read ->evaluate(Yxs,s)=(None,t) ->YhqK t bo arr pl rows n bs cell l read.
Proof.
intros M(Bo&Slot&R&Live&hp&H&Reads)Run.
destruct(YhqL s t bo l read hp M Bo Slot Live H Run)as(top&T&Grow).
destruct(YfDv s t bo l read M Bo Slot Live Run)as(New&Keep).
assert(Keys:forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof raw_row_catalog_globals as All;rewrite forallb_forall in All.
exact(YbU k _(YbM k 5)Yxs(All k In)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[rewrite Keys by(unfold Yha;cbn;tauto);exact Bo|split].
- destruct Slot as(Dom&V);split;[now rewrite D|unfold Yl;rewrite Keep by exact R;exact V].
- split;[exact R|split;[exact New|exists top;split;[exact T|exact(YhqJ s t hp top bs pl rows n bo arr cell read Reads Grow D B Keep Keys)]]].
Qed.
End Q3j.
Module QE9.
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
Import Qe0 QJ SiteTracker QQ QN QT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ QbY Qdc QaS QgI QaM Qab QY6.
Import QaL QBk QaZ QRB QNW.
Import Q1R ProtectedGlobal QaQ.
Import Q3j Q25 Q3x.
Definition YhqN {F}(s:state 64 F)bo arr pl rows n bs c raw stable read:=YhqK s bo arr pl rows n bs c raw read/\Yan s bo 72 stable/\ YEh s raw(YfDx bo stable) /\YEh s stable read.
Lemma YhqO {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:mapped s ->YhqN s bo arr pl rows n bs c raw stable read ->evaluate(Yxs,s)=(None,t) ->YhqN t bo arr pl rows n bs c raw stable read.
Proof.
intros M(Raw&Slot&Peer&Stable)Run.
pose proof(YhqM s t bo arr pl rows n bs c raw read M Raw Run)as New.
destruct Raw as(Bo&RawSlot&_&Vec&hp&H&_).
destruct(YhqL s t bo raw read hp M Bo RawSlot Vec H Run)as(top&Top&Grow).
destruct(YfDv s t bo raw _ M Bo RawSlot Peer Run)as(Next&Keep).
assert(Credit:YaJ(w2n hp)(globals t)).
{ destruct Next as(last&data&count&cap&L&_&_&_&_& (_&Limit) &_).
unfold Yn in L,Top;rewrite Top in L;injection L as<-;exists top;auto. }
split;[exact New|split;[split|split]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- unfold Yl;rewrite Keep by(right;left;reflexivity);exact(proj2 Slot).
- exact Next.
- apply(YfE0 s t stable read hp Stable H Credit).
intros off In;apply Keep;right;right;exists off;auto.
Qed.
Theorem YhqP {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:mapped s ->YhqN s bo arr pl rows n bs c raw stable read ->evaluate(Yuf,s)=(None,t) ->YhqN t bo arr pl rows n bs c raw stable read.
Proof.
intros M Live Run.
set(I:=fun u:state 64 F=>mapped u/\YhqN u bo arr pl rows n bs c raw stable read).
enough(Final:I t)by exact(proj2 Final).
refine(Ybnu I _ Yxs eq_refl _ _ s t(conj M Live)Run).
- intros u Inv;exact Inv.
- intros u z(Mu&Pair)E;exact(conj(YI _ _ _ _ E Mu)(YhqO u z _ _ _ _ _ _ _ _ _ _ Mu Pair E)).
Qed.
End QE9.
Module Q0N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG QtR QAV QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QxA Qh5.
Import extra.
Import QE8 Qagm.
Import Qb2N QXz.
Import Q2F Qkx Qdx.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Import Q0Y Qagm Qb2O QTU Qb2P Qb2Q QCB.
Import Qdx.
Definition YhqQ stable tail:=DecCall(YKE stable)One(strlit "lst_push")(Y37 stable)(Seq(YdU2 stable)tail).
Definition YhqR stable:=match filter YdU8(invariant_sites YNn(Yein stable))with|[DecCall _ _ _ _(Seq _ q)]=>q|_=>Skip end.
Definition YhqS:=List.firstn 2 Q0Y.residual_stores.
End Q0N.
Module QcI1.
Import QIB Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QQ QdK QbY Qp1 QlG QtR QAV QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QxA Qh5.
Import extra.
Import QQ Qaq QG Qagm.
Import Qb2N QXz QcB Qan.
Import Q2e Q2F Qkx QbK Qdx.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Import Q0Y Qagm Q2e Qb2O QTU Qb2P Qb2Q Qam QCB Q0N QvP Q5s QQ Qdx QbK.
Section Walk.
Context {F:Type}(stable:bool)(caller x:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation root:=(Yein stable).
Local Abbreviation inv:=(YlW bo arr pl rows n bs cells).
Hypothesis Mc:mapped caller.
Hypothesis Cells:exists c,cells c.
Hypothesis Piece:if stable then reached Yb9 caller stable_push x else x=caller.
Hypothesis Pl:w2n YG<=w2n pl.
Hypothesis Order:w2n pl+64<=w2n bo.
Hypothesis Scratch:Yb5 x YcZ YcY YG.
Hypothesis Fields:forall q,List.In q YhqS ->Yez root x inv q.
Hypothesis Accounts:forall p f args, (f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YJ p f args ->forall s pc ls rt rv z,reached root x p s ->inv s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->inv z.
Hypothesis Geo:forall s l,reached root x(YhqQ stable(YhqR stable))s ->inv s ->eval s(Ybc(strlit "bo")(YUs stable))=Some(ValWord l) ->YhqI s l bs pl rows n bo arr cells.
End Walk.
End QcI1.
Module QcI2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG QtR QAV QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QxA Qh5.
Import extra.
Import Qb2N QXz QvP Q2F QET Q0Y Qb2O QcI1 Q0N Qb2Q QcGm Qagm.
Section Settlement.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(first:state 64 F).
Local Abbreviation inv:=(YlW bo arr pl rows n bs cells).
End Settlement.
End QcI2.
Module QYx.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbN Qav QN QT QWx Qbs.
Local Opaque evaluate Yi guestAst.
Section Enclosing.
Variables owner mark:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint enclosing_on_spine(p:prog 64):option(prog 64):=if owner p then Some p else if mark p then None else match p with|Dec _ _ _ b=>enclosing_on_spine b|Seq a b=>if excludes_site mark allowed a then enclosing_on_spine b else None|DecCall _ _ f _ b=>if allowed f then enclosing_on_spine b else None|_=>None end.
Hypothesis closed:forallb(YaD mark allowed)(functions guestAst)=true.
Theorem Y7v {F} p outer:enclosing_on_spine p=Some outer ->forall(s u:state 64 F)q,code s=Yi ->reached p s q u ->mark q=true ->exists v,caller_path owner outer v p s/\reached outer v q u.
Proof.
revert outer;induction p;intros outer Check st last goal Code Path Hit;cbn[enclosing_on_spine]in Check;destruct(owner _)eqn:Own in Check;try solve[injection Check as<-;exists st;split;[now apply at_mark|exact Path]];destruct(mark _)eqn:Miss in Check;try discriminate Check;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(body&t&Edge&Within)];try solve[rewrite Miss in Hit;discriminate];pose proof(YfE _ _ _ _ Code Edge)as Ct.
- inversion Edge;subst;destruct(IHp outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_dec;[exact Own|eassumption|reflexivity|exact Before]|exact Inside].
- destruct(excludes_site mark allowed p1)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+pose proof(YaR mark allowed closed _ _ _ _ Ct Safe Within);congruence.
+destruct(IHp2 outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply Yxi;[exact Own|eassumption|exact Before]|exact Inside].
- destruct(allowed _)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allowed closed _ _ _ _ _ _ Code E Safe)as Bad end.
pose proof(YaR mark allowed closed _ _ _ _ Ct Bad Within);congruence.
+destruct(IHp outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_bind;[exact Own|eassumption|eassumption|reflexivity|reflexivity|exact Before]|exact Inside].
Qed.
End Enclosing.
End QYx.
Module Q3D.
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
Import Qe0 QJ SiteTracker QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbs QbY Qdc QgI QaM Qab QY6.
Import QUl.
Import QRB Qd0 Qav QbN Q2f Q3j QaQ.
Local Lemma at_raw_binding {F}(s u:state 64 F)q:code s=Yi ->reached Yxs s q u ->YTj q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya3 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site YTj outside_transaction child=true).
{ pose proof(YaR _ _(proj1 raw_push_closed)child v q u(YfE _ _ _ _ C E)Off Next);congruence. }
unfold Yxs in E;inversion E;subst;[eapply YeI;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem YhqT {F}(s u:state 64 F)q bo arr pl rows n bs c l read:mapped s ->YhqK s bo arr pl rows n bs c l read ->reached Yuf s q u ->YTj q=true ->YhqK u bo arr pl rows n bs c l read.
Proof.
intros M Live At Mark;remember(clock s)as fuel;revert s M Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Live At ->.
destruct(Ya3 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold Yuf in E;inversion E;subst.
- rewrite(at_raw_binding(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+match goal with Run:evaluate(Yxs,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;exact(IH(clock z)ltac:(lia)z(YI _ _ _ _ Run M) (YhqM(dec_clock s)z bo arr pl rows n bs c l read M Live Run)Next eq_refl)end.
+exfalso;match goal with H:evaluate(Yxs,_)=(Some panSem.Continue,_) |- _=>exact(YfU Yxs eq_refl _ _ _ H)end.
Qed.
Local Opaque YfE1.
End Q3D.
Module QPZ.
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
Import Qe0 QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbY Qdc QgI QaM Qab QY6.
Import QUl.
Import Q2f QaQ Q0Y QYx.
Definition Yuy(p:prog 64):=match p with Seq(While _ row)_=>YTj row|_=>false end.
Definition YhqU:=enclosing_on_spine Yuy YTj outside_transaction(Yein false).
Definition YhqV:=match YhqU with Some(Seq _ tail)=>tail|_=>Skip end.
End QPZ.
Module Q2s.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QN QT QWx.
Local Opaque evaluate Yi guestAst.
Section Replace.
Variable mark:prog 64->bool.
Variable replacement:prog 64.
Definition YhqW(build:prog 64->prog 64)(rest:option(prog 64)):=match rest with Some q=>if mark(build q)then None else Some(build q)|None=>None end.
Fixpoint replace_spine(p:prog 64):option(prog 64):=if mark p then Some replacement else match p with|Dec k sh e b=>YhqW(Dec k sh e)(replace_spine b) |Seq a b=>YhqW(Seq a)(replace_spine b) |DecCall k sh f args b=>YhqW(DecCall k sh f args)(replace_spine b) |_=>None end.
Theorem YhqX {F} target(u s:state 64 F)p:caller_path mark target u p s ->mark replacement=true ->forall new,replace_spine p=Some new ->caller_path mark replacement u new s.
Proof.
intros Path Hit;induction Path;intros new Check;cbn[replace_spine]in Check;try rewrite H in Check.
- destruct target;cbn[replace_spine]in Check;rewrite H in Check;injection Check as<-;apply at_mark;exact Hit.
- destruct(replace_spine b)as[next|]eqn:R;cbn[YhqW]in Check;[|discriminate Check].
destruct(mark(Dec k sh e next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_dec;[exact Off|eassumption|assumption|apply IHPath;reflexivity].
- destruct(replace_spine b)as[next|]eqn:R;cbn[YhqW]in Check;[|discriminate Check].
destruct(mark(Seq a next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply Yxi;[exact Off|eassumption|apply IHPath;reflexivity].
- destruct(replace_spine q)as[next|]eqn:R;cbn[YhqW]in Check;[|discriminate Check].
destruct(mark(DecCall k sh f args next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_bind;[exact Off|eassumption|eassumption|assumption|assumption|apply IHPath;reflexivity].
Qed.
End Replace.
End Q2s.
Module Q0z.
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
Import Qe0 QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbs QbY Qdc QgI QaM Qab QY6.
Import QTU QUl.
Import QRB Qav QbN Q2f QaQ Q0N Q0Y QYx.
Import QPZ Q0x Q2s Q2e Qkx Qbl ProtectedGlobal Qa4 Qcb.
Definition YhqY:=enclosing_on_spine Yuy Yr2 outside_transaction Yb9.
Definition YCv:=match YhqY with Some(Seq _ tail)=>tail|_=>Skip end.
Example stable_loop_routes:YhqY=Some(Seq Yuf YCv) /\ replace_spine Yuy(Seq Yuf YhqV)Yb9=Some(Yein false) /\ enclosing_on_spine Yr2 Yr2 outside_transaction YCv=Some stable_push/\ replace_spine Yr2 stable_site YCv=Some YfE1/\ excludes_site Yr2 outside_transaction Yuf=true/\ excludes_site Yr2 outside_transaction(Seq(YdU2 true)(YhqR true))=true/\ stable_push=YhqQ true(YhqR true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example stable_copy_keys:forallb(fun k=>globals_check k(preserves_key k 5)(before_mark Yr2 YCv))Yha=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhqZ {F}(s t:state 64 F)q:code s=Yi ->reached stable_push s q t ->Yr2 q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya3 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
destruct stable_loop_routes as(_&_&_&_&_&Safe&Shape).
exfalso;enough(Off:excludes_site Yr2 outside_transaction child=true).
{ pose proof(YaR _ _(proj1 ProofBatch0082.Q0x.exclude_stable_push)child v q t(YfE _ _ _ _ C E)Off Next);congruence. }
rewrite Shape in E;unfold YhqQ in E;inversion E;subst; [eapply YeI;[exact(proj1 ProofBatch0082.Q0x.exclude_stable_push)|exact C|eassumption|reflexivity]|exact Safe].
Qed.
End Q0z.
Module QcI3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG QtR QAV QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QxA Qh5.
Import extra.
Import Qb2N QXz QvP Q2F QET Q0Y Qb2O QcI1 Q0N Qb2Q QcGm Qagm Q0x QcI2 QaM.
Section Sites.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).
End Sites.
End QcI3.
Module QcI4.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI QbY Qb8 Q8s Q5j QdK Qd5 Qab Qck.
Definition Yzl {F}(sys:state 64 F):=forall target,Ya sys(strlit "target")target ->forall launch,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycj launch ->memory launch target=memory sys target ->YUm launch target.
Definition Yhqa {F}(start sys:state 64 F):=forall b first target,reached QG.entry_call start YaM b ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)first ->Yj first=Yj b ->Y09 Yk2 b Yof first sys ->Ya sys(strlit "target")target ->memory sys target=memory first target.
Theorem Yhqb input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->Yhqa start sys ->Yzl sys.
Proof.
intros D start Sys U P T Prior target Name launch R E.
destruct(YU1 input ctxt s0 k sys lower target D Sys Name T U P)as(b&B&From&Miss).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycu9 Yk2 Yof b sys(path_mapped _ _ _ _ M B)From)as(first&First&Frame&Cases).
apply(Miss Ycj launch(reached_trans _ _ _ _ _ _ Sys R));rewrite E.
destruct Cases as[<-|Later];[|rewrite(Prior b first target B First Frame Later Name)].
all:exact(f_equal(fun st:state 64 _=>memory st target)Frame).
Qed.
End QcI4.
Module QcI5.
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
Import QN QT QaQ QaK QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qha Qam QgI Qdh Qa7.
Lemma Yhqc {F}(s t:state 64 F)bo off n name r:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off<dimword 64 ->n<dimword 64 ->off<>n ->evaluate(accumulate n name,s)=(r,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros Bo Fit Bound Apart W;unfold accumulate in W.
set(e:=Op asm.Add[Ybc(strlit "bo")n;Var Local name]:exp 64)in*.
pose proof(YdQ s(strlit "bo")bo n Bo)as A.
destruct(eval s e)as[v|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _<-;reflexivity. }
destruct(Yyk s _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _<-;reflexivity].
- destruct(YbT _ _ _ _ _ _ A V W)as(_&_&Keep);apply Keep.
intro Eq;apply Apart;exact(proj1(YdI bo off n Fit Bound)Eq).
Qed.
End QcI5.
Module QcI6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG Qcb QtR QAV Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab Qh5 Qas QaM QET QvP Qlf Qb3r QcGn QaQ.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(YlW bo arr pl rows n bs cells s/\Yql s bs bo arr).
End Pointer.
End QcI6.
Module Q3E.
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
Import Qe0 QJ SiteTracker QQ QN QT Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QZ Qaa QbY Qac Qdc QgI QaM Qab QY6.
Import QTU Qgw QUl QvO.
Import QcO QaZ QRB Qav Q2f QNW QaQ QYx QkC.
Import QPZ Q0x Q2s QE9 Q2e Qkx ProtectedGlobal Qa4 QbB Qcb.
Import Q0z QQK.
Lemma Yhqd {F}(s u:state 64 F)bo arr pl rows n bs c raw stable read ptr:mapped s ->YhqN s bo arr pl rows n bs c raw stable read ->caller_path Yr2 stable_push u YCv s ->eval u(Ybc(strlit "bo")(YUs true))=Some(ValWord ptr) ->YEh u ptr read.
Proof.
intros M((Bo&_&_&_&hp&H&Foot) &Slot&Peer&Stable)Path Operand.
destruct stable_loop_routes as(_&_&_&Replace&_).
pose proof(YhqX Yr2 stable_site _ _ _ _ Path eq_refl _ Replace)as Full.
pose proof(cut_path_reaches _ _ _ _ _ Full)as At.
pose proof Stable as(old&data&count&cap&Ho&Words&Pos&Size&Head& (End&Limit) &Sep).
unfold Yn in Ho;rewrite H in Ho;injection Ho as<-.
destruct(YfEE s u stable_site hp M H Limit At eq_refl)as(Credit&Keep).
assert(Keys:forall k,List.In k Yha ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In;pose proof stable_copy_keys as K;rewrite forallb_forall in K.
exact(YbDU k _(YbM k 5)_ _ _ _ _ Path(proj1 M)(K k In)). }
assert(D:memaddrs u=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ M At));exact(eq_sym(proj2 M))).
destruct Credit as(top&T&Gain&TopLimit).
pose proof Peer as(h&pdata&pn&pc&Hpeer&_&_&_&_&_&Psep).
unfold Yn in Hpeer;rewrite H in Hpeer;injection Hpeer as<-.
assert(CU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Keys by(unfold Yha;cbn;tauto);exact Bo).
assert(SU:Yl u bo 72=Word stable).
{ unfold Yl;rewrite Keep by(apply(proj1(Psep _(or_intror(or_introl eq_refl)))));exact(proj2 Slot). }
pose proof(YOd u _ _ _(YdQ u _ _ _ CU)ltac:(rewrite D;exact(proj1 Slot))SU)as E.
change(eval u(Ybc(strlit "bo")(YUs true))=Some(ValWord stable))in E;rewrite E in Operand;injection Operand as<-.
exists top,data,count,cap;split;[exact T|split].
- destruct Words as(W&X&Y);unfold YeR,Yl;split;[|split];rewrite Keep;try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros x R;destruct(Sep x R)as(Old&Hdr&Buf);split;[exact(N.le_trans _ _ _ Old Gain)|exact(conj Hdr Buf)].
Qed.
Lemma Yhqe {F}(s:state 64 F)l P:mapped s ->YEh s l P ->YcNj s l P.
Proof.
intros M(hp&data&n&cap&Heap&Words&Pos&Size&Header& (End&Limit) &Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
apply(YdUk s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Example raw_loop_receipt_path:enclosing_on_spine Yuy YTj outside_transaction Yb9=Some(Seq Yuf YCv) /\ excludes_site YTj outside_transaction YCv=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q3E.
Module QcI7.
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
Import Qe0 QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbY Qdc QgI QaM Qab QY6.
Import QaQ.
Import Q0x ProtectedGlobal.
Import Qagm QXz.
Section Receipt.
Context {F:Type}(s:state 64 F)(bo arr pl rows n bs c out:word 64).
Local Abbreviation word:=(bo+n2w 24)%w.
Local Abbreviation frame:=(Yjx word(memory s word)).
End Receipt.
End QcI7.
Module QcI8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG Qcb QtR QAV Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab Qh5 Qas QaM QET QvP Qlf Qb3r QcGn QaQ QcI6 QcI7.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(YlW bo arr pl rows n bs cells s/\Yql s bs bo arr).
End Pointer.
End QcI8.
Module QcI9.
Import Base.
Import words.
Import panLang.
Import panSem.
Import QcI7 QcI3 QaM QaQ.
Open Scope N_scope.
Section SharedLoop.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).
End SharedLoop.
End QcI9.
Module QRK.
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
Import QkY QaD Qdw QvB Qt5 QbB QdR QgG Qu4 Qr5 QaW Qbd QG QJ QQ Qaw Qah Qai QU Qab QZ Qh5 Qas Qa5 Qev QN QT Qaf QhN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yhqf {F}(site:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:=Ya site(strlit "m")msg/\Yl site msg 24=Word ptr/\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\ FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)Ybm=Some(ValWord buf) /\ w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ YaV site bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\len=Yds bo arr)) /\ YgU site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Theorem Yhqg input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val msg ptr tx log buf dir floor fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcT site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybk ls One ->let s:=set_locals ls(dec_clock site)in evaluate(Ybk,s)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YlW bo arr pl rows n bs(fun c=>c=ws)site ->Yhqf site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->Yeno bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Run Cut Inv(Named&Target&Low&Journal&Buffer&Top&Floor&Tables&Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Here:reached QG.entry_call start Ybk s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed&Root&Bad&Only&_).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Root Bad Here)as(q&out&Mark&Out&Path).
pose proof(Yc7 _ _ _ _ _(proj1 M)Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp&old&fresh&warm&Hp&_&_&_&_&_&MsgEnd&FirstEnd&Bs&_).
destruct(Yo3 input ctxt s0 k out _ s D Out Path)as(owner&Owner&Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as<-.
pose proof(YwG input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_&_&Ix&hp0&d&parts&records&zones&keybuf&fl&_&_&_&_&_&KeyEnd&_).
destruct Ix as(hi&journal&kb&items&row&_&_&Buf0&Align&Order&_).
change(FLOOKUP(globals site)Ybm=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as<-.
destruct(YbjE start s lower M(Yaa _ _ _ D)U P Here ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(h&fp&sp&A&O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:Ya s(strlit "msg")msg).
{ destruct Enter as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as<-.
rewrite(YN _ _(proj1 M)_ _ At)in Look.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybk,One)))by(vm_compute;reflexivity).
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
*exact(YCs site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence)eq_refl Cat).
Qed.
End QRK.
Module QTN.
Import Qby QvP.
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
Import QkY Qdw Qt5 Qr5 QJ Qab Qh5 Qas QN QT QhN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcGn.
Import Qat Qau.
Lemma Yhqh {F}(s:state 64 F)bs tx msg fence first regular lo base arr:w2n lo<=w2n base ->w2n base<=w2n arr ->YaV s bs tx msg fence first(YOr regular lo arr) ->YaV s bs tx msg fence first(YOr regular base arr).
Proof.
intros Low Hi(hp&old&fresh&warm&Ptr&A&Cap&Bs&Tx&Fence&Msg&End&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact A|split;[exact Cap|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact End|]]]]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|split;[exact W|split;[|split;[exact ND|]]]]]]].
- split;[|exact(proj2 Group)];intros item I;destruct(proj1 Group item I)as(R&Apart);split;[exact R|].
intros b len d size[Reg|(-> & ->)]Seg;[exact(Apart b len d size(or_introl Reg)Seg)|].
pose proof(Apart lo(Yds lo arr)d size(or_intror(conj eq_refl eq_refl))Seg).
unfold YU,Yds in*;lia.
- intros b len[Reg|(-> & ->)];[exact(Bounds b len(or_introl Reg))|].
pose proof(Bounds lo(Yds lo arr)(or_intror(conj eq_refl eq_refl))).
unfold Yds in*;lia.
Qed.
Definition Yhqi {F}(s:state 64 F)(a:word 64):=exists env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) /\a=(env+n2w 32)%w.
Import Qmv QAi QRa QTV.
End QTN.
Module QcIA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qat Qaz Qas Qab QU QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QkC Q9I Q9J QET Qh5 QqO Q2a Q65 Q8p QcGP QcGO QoN Qlf Qc4 QQG QbY Q9O QXD QgG Qag QeA Qa6 QjP QcGB QbL QcGQ.
Import words.
Import QoN Qb6k QqB Qnx QY Qai Qak QbY Qh5 Qlf QjP Qc4 QaX QvP QaI Qavb Qe2 Qat QaT Qaz QU Qab QN QT QJ Qaf QQ QG Qae Qavn QaQ QLG Qa9 Qas.
Import panSem.
Import Qat Qae Qa9 QhA QQ QaT Qah Qai.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Import Parameters.
Import Qa6 Qak QQ QY QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG Qaw QU Qak QhI Qan QaI Qag QbY Qab QfS Qat Qaz.
Import alignment.
Import QK0 QcGR QT6 QcGx Qb6k Qlf QqB Q8p.
Import extra.
Import Qb39 Qb3J SiteTracker QbX.
Import Qb3K Qb3L Qb3O QgG QcFO Q9O QXD Qag QeA Qa6 QcFG QbXw Qr5 QU Qaw Qah QaI QbY Qab Qh5 QaM Qe2 Qas QG QN QT QJ Qaf QQ QY Qae.
Import QET Qak Qnx Qc4 Qai QcGR QbL QcGy QcGi QcFa QcFZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation price:= (YfK "price").
  Theorem Yhqj input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->Ya en(strlit "tx")decoded ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path price Ygv p(Ydv false)m ->lower<=clock p ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->YkX en bs bo ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr ->exists key ts log buf dir floor,let regions:=Yn0(fun b len=>YhmT bs pl rows n bo arr ts log buf decoded b len \/YewN bs bo b len)key in Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n ts/\ YcQ bs pl rows n bo arr ts log buf regions p/\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor/\ FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\ query_owned(Yn0(Yqs bs pl rows n bo arr ts log buf)key)key/\ YcQ bs pl rows n bo arr ts log buf(Yn0(Yqs bs pl rows n bo arr ts log buf)key)p/\ Yn en ts/\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\ exists storage,w2n ts+72<=w2n storage/\YiH ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr EnvRows KeyLo KeyBo BoArr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycd _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhnU _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YewM start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)as(_&Inv&Word&Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YV6 start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yae en(Ydv false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yeiz start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old&Gap).
destruct(Y3l start en m false lower bo arr pl rows n bs ws M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof(YhmN start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc&key&Head&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&Words&La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia) (La _(Yhnh m bs pl rows n bo arr ts log buf _(YhmQ m bs pl rows n bo arr ts log buf _(YhmS m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_&_&_&_&_&_&_&Span&_);lia) (Gap ts log buf G)) (Yhni start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)EnvRows ltac:(lia)BoArr ts log buf G)KeyLo KeyBo))Ca)as(Fit&Q&L&C&RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct(Yhls start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(obj&recip&Dlo& (Obj&_) &_).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as<-.
destruct(Ys3 start en m lower M B Site U P Te Fresh)as(top&Htop&Tsm&_&_&_&FreshWords).
pose proof G as(h&_&_&H&_&_&_&Th&_&Gt&_);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah&_&_&Ha&_&_&_&AF&_).
unfold Yn in Heap,Ha;rewrite Heap in Ha;injection Ha as<-.
destruct Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")Yoq Yae=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code(eq_refl:keeps_key(strlit "journal")YdE Yae=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QcIA.
Module QcIB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QoN QcGw QcGz QT6 QqO QVw QcGR QcGB Qb6k Qc4 QcF4 QJ QG QN QT QbL QQ QY Qah Qaw QKG QS2 QaM QkC QgG Qaz Qio Qau Qr5 Qad Qae Qnx Qak Qai Qan QbY QcGv QaI QQG Qbd Qb9 QaW QcFV Qat.
Import List.
Import words alignment.
Import lemmas.
Import QdO Qan Qah Qaw QVw.
Import QS2 QaM ProtectedGlobal QFu.
Import QkC QET QqO QcGP QQG QgG QcGB QbL QoN Qb6k Qnx QY Qai Qak QbY Qh5 Qc4 QaX QvP QaI Qavb Qat QaT Qaz Qab QN QT QJ QQ QG Qae Qau Qavn QaQ Qa9 Qad Qas.
Import panSem.
Import Qat Qae Qa9 Qau QhA QQ QaT Qah Qad Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import Qbd Qak QQ QY QaW QaX QG Qae Qad.
Import SourceSemantics.
Import Qah QaT QG Qaw QaW Qbd Qak QhI Qan QaI QbY Qb9 Qab QfS Qat Qaz Qau Qad.
Import alignment.
Import QcGR QT6 Qb6k.
Import extra.
Import SiteTracker QbX Qb9.
Import QKG QgG Qbd QaW QcF4 QS2 Qr5 Qaw Qah QaI QbY Qad Qab Qh5 QaM Qas QG QN QT QJ QQ QY Qae.
Import QET Qak Qnx Qc4 Qai QcGR QbL QSy QcGi QcIA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example price_before_environment:first_before(YfK "price")Yfk(Ydv false)=Some Ygv.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yhqk input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall x z r,reached QG.entry_call start Yae x ->evaluate(Yae,x)=(Some(panSem.Return r),z) ->lower+1<=clock z ->guard x ->guard z) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->YkX en bs bo ->YkX e bs bo/\Yhkh e bs arr/\ exists be he,let a:=(be+n2w 32)%w in memory e a=memory en a/\ w2n YG<=w2n a/\w2n a+8<=w2n he/\Yn e he/\w2n he<=w2n Yy/\ forall q t,reached Yae en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yhnl t bs bo.
Proof.
intros D start guard U P Init Prior Input At Fresh Path Time Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycd _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhnU _ _ Fresh);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhls start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Prior en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YxQ(YfK "price")Yfk _ _ _ _ _ Path price_before_environment)as(p&Head&Tail).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhqj input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Init Prior Input At Named Fresh Head ltac:(lia)Mf Seed Low Sponge ltac:(lia)ltac:(lia)Rows ltac:(lia)ltac:(lia)Arr)as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(ToM:reached Yae en(Ydv false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Head))as ToP.
pose proof(reached_trans _ _ _ _ _ _ ToP(cut_path_reaches _ _ _ _ _ Tail))as ToE.
pose proof(reached_trans _ _ _ _ _ _ At ToP)as Rp.
destruct ProofBatch0117.QcF4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc7 YiI _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yhnf input ctxt s0 k lower en D U P At Te)as(be&actual&ben&Word0&BenLo&BenHi&BeEnd&Loc).
set(a:=(be+n2w 32)%w)in*.
destruct(Loc _ _ ToP)as(BeP&Bo0&Lbs&Lsk&Lj).
rewrite BoP in Bo0;injection Bo0 as<-.
pose proof(proj1 L)as(h&old&fresh&Ptr&Align&Cap&BsTop&TxTop&BsName&TsName&_).
destruct(Yo3 input ctxt s0 k out Ygv p D Ro Site)as(owner&Owner&Sk).
rewrite BsName in Owner;injection Owner as<-.
pose proof(Lbs bs BsName)as BsA;pose proof(Lsk _ Sk)as KeyA;pose proof(Lj _ J)as LogA.
set(reg:=Yn0(fun b len=>YhmT bs pl rows n bo arr ts log buf decoded b len \/YewN bs bo b len)key).
assert(High:forall b len,reg b len ->w2n bs<=w2n b).
{ intros b len[[[[[_ H]|[->_]]|[->_]]|[->_]]|[->_]];lia. }
assert(Own:w2n bs<=w2n(YE bs) ->reg(YE bs)64).
{ intro H;left;left;left;left;split;[apply Qio.active_key_region|exact H]. }
destruct(Yhnj input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage reg D U P Ro Site Tail ltac:(lia)BoP J Sponge ltac:(lia)Arr ltac:(lia)Fl ltac:(lia)Low Size Fit Sender High Own Q L Qs Ls C Above Empty)as(Le&Frame).
assert(Covers:reg(YE bs)(w2n bo-w2n(YE bs)))by(left;right;split;reflexivity).
assert(Inside:YD(YE bs)(w2n bo-w2n(YE bs))a)by(unfold YD;lia).
pose proof(Frame _ _ a Covers Inside ltac:(lia) (or_intror LogA)ltac:(lia))as Ke.
assert(BeforeOutput:w2n a<w2n bo+88)by lia.
pose proof(PriceWords a ltac:(lia) (or_introl BeforeOutput)ltac:(lia))as Kp.
pose proof(proj1 Le)as(he&_&_&He&_&HeCap&_&TsEnd&_).
split.
- intros h0 xs Bind Ready r In b0 len c size Owned Seg.
exact(Yhnk e bs pl rows n bo arr ts log buf reg Le h0 xs Bind Ready r In b0 len c size(or_introl(or_intror Owned))Seg).
- split.
{ refine(Yhki e bs pl rows n bo arr ts log buf reg Le Covers _ ltac:(lia)Arr).
left;left;right;split;reflexivity. }
exists be,he;fold a.
repeat first[split;[assumption|]|split;[lia|]|split;[exact(eq_trans Ke Kp)|]].
intros q t R;destruct(Loc q t R)as(X&Y&_&_&Journal).
split;[exact X|split;[exact Y|]];intros env Name;rewrite X in Name;injection Name as<-.
exact(conj BeEnd(conj KeyA Journal)).
Qed.
End QcIB.
Module QcIC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qd5 Qb8 Qa5 QaiF QQ Qah QJ QN QT Qac QU Qaw Qai Qan Qab QaM.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import QnE QbY QaX QG QQ QN QT QJ QaI Qai Qac Qa5.
Import alignment.
Import Qd5 QTd.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QaA Qak QQ Qdi QgW QaX QG Qa5.
Import SourceSemantics.
Import Qah QaT QG Qaw QU Qan Qac Qak QaX Qb8.
Import words alignment.
Import QdO Qan QaT Qat QaQ.
Import ProtectedGlobal QFu.
Import QkC.
Import SiteTracker QbX.
Import Qr5 QvP Qb8 Qmv Qb3r QcGn Qdc QnE QPM QaP QaX QWA QG QJ QN QT QU QQ Qac Qaw Qah Qai QaI QbY Qcb Qab Qh5 Qas QET Qa5 QaM Qak.
Import QnE QLe QSB Qd5 QUX.
Open Scope N_scope.
  Theorem Yhql input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcT sc ->lower<=clock sc ->exists b sys bo arr pl rows n bs cell,reached QG.entry_call start YaM b/\lower<=clock b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys/\lower<=clock sys/\ globals sys=globals b/\memory sys=memory b/\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yh8Z start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YJp start en M Ren)as(init&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(Yas _ _ _ _ ToEn)as Ti.
destruct(Yhnt input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia)ltac:(lia))as(b&bret&h&hret&Rb&_&Beacon&_&_&Ch&Hist&Ci&_).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S&A).
pose proof Beacon as Run;rewrite A in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid0&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yh guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as Eq;subst pc.
assert(Rsys:reached YaM b(Yh guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached YaM b YjF b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(Yas _ _ _ _ Rsys)as Tsb.
destruct(Yhnq input ctxt s0 k b _ lower D Rb Rsys ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&cell&Ws&Pl&Sp&Lo&Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End QcIC.
Module Q2h.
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
Import QaB Q9n QgG Qag Qbw Qaw QH7 QGz QbXo Qan Qah QaI Qa6 QaE QbYJ QQ Qac Qai QJ Qqw QY QG Qbz Qae Qak QN QnE QIu QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yhqm {F}(start:state 64 F)lower:=forall b initial be,reached QG.entry_call start YlK b ->reached QG.entry_call start(Seq Yeb Yfs)initial ->lower<=clock initial ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w.
Theorem Yhqn input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae en ->lower<=clock en ->exists be bo key,(Yewl start lower ->Yhqm start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YG<=w2n key/\w2n key+27<=w2n bo/\ w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yae en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\ (forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\ (forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\ (forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct(YJp start en M En)as(initial&head&ordinal&ls&rv&last&Init&ToEn&_).
pose proof(Yas _ _ _ _ ToEn)as Te.
destruct(YgPZ input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdD _ _ _ _ _ Route)as ToInit;pose proof(Yas _ _ _ _ ToInit)as Ti.
destruct(YYp start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tb.
destruct(YYO input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&Digit&Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
assert(KeepAt:forall key allowed q t,forallb(Qag.entry_ok key allowed)(functions guestAst)=true ->keeps_key key allowed YpB=true ->reached YlK b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yaf _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached YlK b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yaf _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Yoq YlK=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached YlK b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Yoq YlK=true)R));exact BoB. }
assert(ToEnF:reached YlK b Yae en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).
destruct(YgOP input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)as(st&raw&env&hdr&_&_&_&_&EnvName&RawKey&Floor&KeyEnd&cap&Top&Limit&_).
rewrite Be in EnvName;injection EnvName as<-. unfold Yn in Hp;rewrite Hp in Top;injection Top as<-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret KW.
destruct(Yewo input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier&Init2&_&_&Words).
assert(earlier=initial)by(exact(Yewa start earlier initial M Init2 Init));subst earlier.
  assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w)by exact(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _))).
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }
now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_&_&_&Skey&Jr&Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")YdE YpB=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key YdE YpB=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")YdE YpB=true)R)in N;exact(Jr log N).
Qed.
Theorem Yhqo input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yewl start lower ->Yhqm start lower ->reached QG.entry_call start Yae en ->lower<=clock en ->exists be bo key,memory en(be+n2w 32)%w=Word key/\w2n YG<=w2n key/\w2n key+27<=w2n bo/\ w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yae en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\ (forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\ (forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\ (forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n(be+n2w 32)%w).
Proof.
intros D start U P Ret KW At Cut.
destruct(Yhqn input ctxt s0 k lower en D U P At Cut)as(be&bo&key&W&H).
exists be,bo,key;exact(conj(W Ret KW)H).
Qed.
End Q2h.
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
Import Qaw QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qdx QaI.
Import Qng SiteTracker QbF QY Qx4.
Import Qwz QVF QQi QiB Qak QT Qap Qai Qna QJ Qab QN QG Qil QiK QQ Qah QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qan Qah QQ QbF Qai QJ QY QN QG Qaz Qak Qap QjF QcK Qc7.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7 Qaw.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qdx QG QJ QN QT QY QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF.
Import QT QN QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad QY.
Import Qak Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG Qaw QaP Qah Qkz Qa3 QeG QaI QAa Q4J Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QN QJ Qaw Qah QY Qab QHK QyN Qai.
Import Q8y FrameIterationWork QeG Qgp QaH Qap.
Import Relations.
Import Qbp Qai QaI Qa3 FrameIterationWork QeG Qa2 QY QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QN QQ QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ.
Import Qai QT QN QQ Qap Qa2 Qpy Qa7 Qak QY Qah QG QJ Qae.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import Qbp.
Import finite_map alist.
Import QN QT QJ QPP QG QQh Qow Quj QbX Qap Qak QCu QQ Qcs QtL Qkz QVW QF7.
Import QY Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF Qak.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import QY QaI Qlc QiZ Qad QN QQ QT QJ.
Import alist.
Import panProps.
Import QgM Qwt.
Import QCF Quj QAR Qa3 QCl QCy QDk.
Import QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj Qum QbM.
Import Qee QR7.
Import QV0 Qgp Qbu QBh.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qdx QpI QSu QyS Qb5y Q9X Q9y Qb5z Qb60 QDq.
Import Qcs Qjc QcG Q2V QcK Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad QY.
Import Qak.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qan Qah QaI Qef Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qaw QLq QMj Qc4 QfS Qas Qaz QLA Qc7 QFD QdO QEC QHD Qkt QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe Qv2 QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qan Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qai QY Qbp Qow QaX QaI QgV QIY.
Import Q4G.
Import QAw.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaH QG Qah QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qak Qcs Qa2 Qkz Qbu Qaw QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe Qap Qa7 QN QT QnC QQ Qab Q4b QP5.
Import SourceAllocation.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import Qvj Qbp QbF.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA QbX Qbe Qhl.
Import Qas.
Import Qc7 Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QY QaX Qae Qad Qah QaT QG Qaw Qak QhI Qan QaI QbY Qab Qaz Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import Qc7 Qkt QBM.
Import Qaz QO5.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qai Qha QgV Qkb QiP QaT.
Import QG QaM Qab QbF.
Import QaH QaI Qae Qan Qak Qdc Qlc QV0 Qby Qad Qmv Qe0 Ql5 QY Qqb.
Import QBh.
Import Qaw Qah QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN.
Import Q1E.
Import QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qarr Qee Qe0 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import QiF.
Import QYL.
Import Qadc QwK Qgp QbCT.
Import QbDO Qfp Qkh Qbu.
Import Qil QiK Qar5.
Import QjF QBh Qj5.
Import QhI QfS Qkt.
Import Qpy QMs.
Import QR6 Qvj.
Import QgV QiZ.
Import QAR QaCv Qg2.
Import Qaci QKr.
Import ReachReturning Q1c.
Import QK4.
Import QgI QAw.
Import ReachKey.
Import Qlc QEr QaMx.
Import QAJ.
Import QbSU QCO.
Import QbSV Qbp QaP.
Import QbCQ QbCP Qcs.
Import QbCW QbCd.
Import BBCall QbCS.
Import QbY.
Import QbM.
Import Qt5.
Import QiP.
Import Qhl.
Import QO5 Qow QOD Qha Qef Qkb.
Import FrameIterationWork.
Import QUk QgM.
Import Qr7 QeG Qww Qa3.
Import Qq9 QBM.
Import Qc4.
Import QKL QNI.
Import QiB Qb1H QcD7.
Import Qad7.
Import QaN5 Q0u QzZ.
Import QAi QQt QRa Qaw QcG QbKo QkY Qgk Qby QaH QfF Qah Qai QbL Qc7 Qaz QS7 QZJ.
Import Qdx QcK.
Import QaT.
Import QyN QbF.
Import QaX Qa2 Qa7 QJZ.
Import QhA ProtectedGlobal.
Import QbX QHK QbLt.
Import QpI SiteTracker.
Import Qbe Qas QVk Q8O Qjy Qwr Qap QkC QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qdc QaI QaM Qnx Qak Qh5 Qmv.
Import QdO Qat Qa9 Qae QJ Qad QY Qab QQ QG QN QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qaz Qas QfS QiN QlO.
Import Q0l.
Import QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qbe Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf.
Import QaT.
Import QVk QyN QnC Qb1Z Qaw Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QN QT QJ QY Qad SiteTracker Qak Qae.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qf9 Qdc QG Qan Qah Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O.
Import QVk QyN Qaw Qaz Qdc Qas.
Import QsI Qe0 SiteTracker.
Import QpI Q0l QaT Qat Qa9 Qmv Qb1Z QaM Qf0 QaMx QQ Qdx QkY Qah QZJ Qab Qb12 Qak Qc7 QhA QJ QaQ QN QT.
Import ProtectedGlobal.
Import Qap QaI QG Qlc QcK QY Qad Qae.
Import HostMemory.
Import QbDC Qa3 QgI Qf0 Qr7.
Import Qe0.
Import Qjy.
Import Ql5 Qqb.
Import QkY QVk Qmv Qap.
Import QdO QaT Qat Qaz Qas Qab Qa9 Qr5 Qb3D.
Import Qbe.
Import ProtectedGlobal.
Import Q8O.
Import SiteTracker QyN.
Import Qlc QiZ Qgk.
Import Qdx QaCs QiB QbX Qdc QaH QaI QT Qan QhI QaM Qc7 QaMx Qaw Qah QaQ QQ QZJ Qai QarB QgV QJ QY QN Qae QG Qak Qad.
Import Qap Q9K Qas QaT.
Import QhA.
Import Qc7 Qdx Qab QQ QG Qby Qae QcG QN QT ProtectedGlobal QcK.
Import Qad QtK QEr QEM QJ QY Qak Qjy Qmv.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QbIs Qak.
Import QhA Q8O QcDi QyN.
Import SiteTracker.
Import ProtectedGlobal.
Import Qr7 Qbe QaQ Qat Qa9 Qmv QG QT QN QJ QY QQ Qap Qby Qab Qad Qae.
Import Parameters.
Import QgV QcG QJs Qby Qas QcDi QQ QT QN QJ QG QY Qab QaM QaX Qqb Qr7 Qae.
Import QiN QbX.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qjy Qak QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QbX QEr.
Import Q8O QyN Qan QG Qaw QeQ QiZ Qai Qdc QT QaM QQ Qab QJ QY Qae Qak Qad QN Qby.
Import FunctionalExtensionality PropExtensionality.
Import QkY QzZ QfF QaH Qap Qgk Qbe QVk.
Import QcG.
Import Qby.
Import QdO QaT Qat Qaz Qc7 QaQ.
Import ProtectedGlobal QFu.
Import QkC QqO.
Import SiteTracker QbX.
Import QS2 Qb34 QcFS QvP.
Import QcFW.
Import Qr5 Qaw Qab.
Import QSD Qas Qan Qae Qah QKG Qmv Qb3d Qad Qh5 QT QN QJ QbY QQ Qai Qdc QY QG QPM QaP QaI QaX QWA QET Qnx Qc4 QaM Qak.
Import QPM QaP QvP Qh5 QcGX Qs9 Qmv QcGP.
Import Qb3d QcGk QcGm QcGl.
Import QcFW QcGj QcGi.
Import QTd QaX QSB.
Import Qb2Q QaT Qab Qby QaQ QRa QAi QS7 QcI2 QkY QTV Qb3r QcGn Q4J Qawh QcGe QoN QcGh QGz QT6 QqO QbYF QcGB Qc4 QJ QG QN QT QbL QQ QY Qah Qaw QKG QS2 QaM QkC Qaz Qr5 Q4f Qv2 Qad Qae Qnx Qak Qai Qan QbY QbYE QcGv QaI QQG QbYK Qat.
Import List.
Import QoN Qh5 Qc4 QvP Qavb Qas Qab Qavn Qc7 Qkt QaQ Qa9 QhA QaT Qat Qaz QT6 Qnx QS2 QkC QaM QaX QN QT QWx QbYF Q4f QKG QbYE QQG QiZ Qad QcGe QcGX QSD Qmv Qawh Qs9 QcGj QcGh QcGi.
Import Qaw QGz Qan Qah QaI QQ Qai QJ QY QG Qae Qak QbY QcIB Q2h.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque guestAst Yi.
  Theorem Yhqp input ctxt s0 k first en m e u lower bs pl rows n bo arr ws array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yewl start(lower+1) ->Yhqm start(lower+1) -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall x z r,reached QG.entry_call start Yae x ->evaluate(Yae,x)=(Some(panSem.Return r),z) ->lower+1<=clock z ->guard x ->guard z) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->caller_path YFu YoR u YeH e ->lower<=clock u ->Yn u array ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->YkX en bs bo ->YhnR u array.
Proof.
intros D start guard U P Ret KW Init Prior Input At Fresh Path Au Time Hp Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(ToM:reached Yae en(Ydv false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as ToE.
pose proof(reached_trans _ _ _ _ _ _ ToE(cut_path_reaches _ _ _ _ _ Au))as ToU.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Au))as Tu.
destruct(Yhqk input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Init Prior Input At Fresh Path ltac:(lia)Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows)as(_&_&be&he&Ke&_&Before&He&HeCap&Loc).
destruct(Ycd _ _ _ U P)as(Up&Spair).
destruct(Yhqo input ctxt s0 k(lower+1)en D Up Spair Ret KW At ltac:(pose proof(YhnU _ _ Fresh);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia))as(env&output0&ben&Word0&BenLo&BenHi&_&Names).
destruct(Names _ _ ToU)as(En&Out&_);destruct(Loc _ _ ToU)as(En0&Out0&_).
rewrite En0 in En;injection En as<-;rewrite Out0 in Out;injection Out as<-.
set(a:=(be+n2w 32)%w)in*.
pose proof(YgPT start e u a he M(reached_trans _ _ _ _ _ _ At ToE)Au He Before HeCap)as Ku.
destruct(YdJ9 _ _ start u lower address_allocation_after_record M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ At ToU)Time)as(output&top&BoU&Htop&_&Limit).
destruct(Loc _ _ ToU)as(BeU&Output&_);rewrite Output in BoU;injection BoU as<-.
unfold Yn in Hp;rewrite Hp in Htop;injection Htop as<-.
exists be,ben;split;[exact BeU|split;[change(memory u a=Word ben);rewrite Ku,Ke;exact Word0|split;[exact BenLo|lia]]].
Qed.
Theorem Yhqq input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in let inv:=YlW bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yewl start(lower+1) ->Yhqm start(lower+1) -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 -> (forall pre,reached QG.entry_call start Yae pre ->lower+1<=clock pre ->inv pre ->YkX pre bs bo) ->forall pre mid e a mv,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YW4 e.
Proof.
intros D start guard inv U P RetAt KW Init Body Input Mf Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr Code EnvRows pre mid e a mv At Ipre Fresh Path TimeE Msg MsgMid TimeA Ha Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tf.
destruct(YhnW input ctxt s0 k first pre mid e lower bs pl rows n bo arr ws D U P Init Body Input At Fresh Path TimeE Mf Seed Low Sponge BsBo BoArr Code)as(Gap&RowsE&Kept&RecipientSeed&tx&ts&Name&Ne&H&Ts&Keep&Keys&Band).
split;[|exact RecipientSeed].
assert(Mid:reached QG.entry_call start(Ydv false)mid)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(EnvRows pre At ltac:(pose proof(YhnU _ _ Fresh);lia)Ipre)as GapPre.
refine(YhnT input ctxt s0 k pre e a lower tx ts mv D U P Input At ltac:(lia)Name H(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path))Ne Keys Band Keep Msg TimeA Ha Limit _).
intros u array Ou Hp.
destruct(YxQ _ _ _ _ _ _ _ Msg(proj1 lr_checks))as(other&Early&Tail).
pose proof(Y2P _ _ other u _ _ Early Ou)as ->.
exact(Yhqp input ctxt s0 k first pre mid e u lower bs pl rows n bo arr ws array D U P RetAt KW Init Body Input At Fresh Path Ou ltac:(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia)Hp Mf Seed Low Sponge Bs88 BeforeKey KeyBound BoArr GapPre).
Qed.
End QcID.
Module QcIE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QlN QT Qaa QaoX QZm Qc2 Qgo QQ Qai Qc4 QJ Qbh QN QG QaT Qei QjP Qae Qa0 Qfu Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Yhqr {F}(start s t:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) -> (forall bs h,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yn s h ->sourceBase<=w2n bs/\w2n bs+80<=w2n h/\YcB s bs) ->Yav t.
Proof.
intros M B At U P Time Run Prior bs tx BG TG.
destruct(Ys3 start s t lower M B At U P Time Run)as(base&H&Ts&G&Dom&Byte&Mem).
rewrite TG in Ts;injection Ts as<-;rewrite G in BG.
destruct(Prior bs tx BG H)as(Low&Above&h&r&Hr& (D&Cell) &R&W).
unfold Yn in Hr;rewrite H in Hr;injection Hr as<-.
destruct(YPJ start s t M B At Run)as(owner&stop&_&Floor&Tx&Ptr&A&Cap&Rows).
rewrite TG in Tx;injection Tx as<-.
destruct(YeWg start s t M B At Run)as(owner&Tx&Fl).
rewrite TG in Tx;injection Tx as<-.
split;[exact Fl|split].
- intros spec I.
destruct(YdtF t tx(Yac tx(n2w 72))stop stop tx_rows spec ltac:(lia) (N.le_refl _) (tx_row_compatible _ I)I Rows)as(q&Sq&Tq&_).
exists stop,q;exact(conj Ptr(conj(proj2 Sq)Tq)).
- exists stop,r;split;[exact Ptr|split;[split;[now rewrite Dom|]|split;[|exact W]]].
+unfold sourceBase in Low;unfold Yl in*;rewrite Mem;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
+apply(YrR t tx stop r ltac:(lia));apply(Yfc s t tx r R Dom Byte).
intros b len x Seg[L End];pose proof(proj1 R)as(Base&Width&Str&Contents).
destruct(YcE s tx _ _ _ _ Contents Base Str b len Seg)as(Lb&_&Roof).
apply Mem;lia.
Qed.
End QcIE.
Module QcIF.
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
Import Qcx QUt Qas QkC QZ Qcb QKG QqO Qan QcIE QaI Qgo QaM QQ Qai Qnx Qc4 QJ QXX QN QG Qae Qak Qh5 Qcp.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import alignment.
Definition Y9o(start pre m e first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws(cells:word 64->Prop):Prop:=reached QG.entry_call start Yae pre/\ evaluate(Qc4.fresh_tx_call,pre)=(None,m) /\ caller_path Yfk YeH e(Ydv false)m/\lower<=clock e/\ mapped first/\YbR first bo arr pl rows n bs ws/\Yeit start first bs pl rows n bo arr/\ YoE start first bo arr/\w2n YG<=w2n pl/\ (exists c,cells c) /\(forall c,cells c ->w2n c+8<=w2n bs) /\ YlW bo arr pl rows n bs cells pre/\ Yl m bo 24=Yl first bo 24/\ (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
Theorem Yhqs start pre m e first lower bs pl rows n bo arr ws cells:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y9o start pre m e first lower bs pl rows n bo arr ws cells ->YcB pre bs ->Yav m.
Proof.
intros M B U P(At&Fresh&Path&Time&_&_&_&_&Sponge& (c&C) &_& (_&Cats) &_)Link.
assert(Fsite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Cut:lower<=clock pre)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
apply(Yhqr start pre m lower M B Fsite U P Cut Fresh).
intros block h Bg H.
destruct(Cats c C)as((Bg0&_&Pl&_) &_& (hp&log&buf&items&r&Ptr&_&_&_&_&_&_&_&_&Bounds&_) &_).
rewrite Bg0 in Bg;injection Bg as<-.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as(_&_&End).
split;[lia|exact(conj End Link)].
Qed.
End QcIF.
Module QIr.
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
Import Qawh QWQ QZ QU QKG Qmv QaM Qnx Qdw Qa5 QaR QN QS2 QlS QcFW.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import alignment.
Local Example sender_after_environment:spine_slot YmK(strlit "sender")YeH=true/\ spine_slot Yol(strlit "sender")YkG=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yhqt {F}(m e site:state 64 F):caller_path Yfk YeH e(Ydv false)m ->caller_path Yol YcT site(Ydv false)m ->FLOOKUP(locals site)(strlit "sender")=FLOOKUP(locals e)(strlit "sender").
Proof.
intros ToE Path.
destruct(YxQ YmK Yol _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(YxQ Yfk YmK _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e0&Env&Tail).
pose proof(Y2P _ _ _ _ _ _ Env ToE)as ->.
exact(eq_trans(Yzk _ _ _ _ _ _ After(proj2 sender_after_environment)) (Yzk _ _ _ _ _ _ Tail(proj1 sender_after_environment))).
Qed.
Definition Y4r {F}(site:state 64 F):=exists bs tx msg fence first key,FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\ Ya site(strlit "m")msg/\Ya site(strlit "sender")key/\ Yl site msg 16=Word key/\YgS site bs tx msg fence first key.
Lemma Yhqu {F}(site:state 64 F)bs tx msg fence first key owns:YaV site bs tx msg fence first owns ->owns key 24 ->aligned 3 key ->Ya site(strlit "m")msg ->Ya site(strlit "sender")key ->Yl site msg 16=Word key ->Y4r site.
Proof.
intros Tables Region Align M Name Cell.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
exists bs,tx,msg,fence,first,key.
refine(conj B(conj T(conj M(conj Name(conj Cell(conj Align _)))))).
exists owns;exact(conj(Yzj site bs tx msg fence first owns Tables)Region).
Qed.
End QIr.
Module QcIG.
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
Import Qyp Qb8 QkC QWQ QcFT QZ QU Qb2n Qcb QqB Qaw QKG QqO Qmv Qan Qaa Qah QaI Qyo QaM QQ QcFa QcFs QSD Qlf QET QcFv Qai Qnx Qaf Qc4 QJ QXX Qa5 QY QN Qb3P Qb3E QG Qae Qak Qh5 QcFt Qg7 Qb3d QcFY QcFW QcFV QIT QcFU Qad.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import alignment.
Import Qcp QcIF.
Definition Yhqv {F}(sc:state 64 F):Prop:=forall msg key,Ya sc(strlit "m")msg ->Yl sc msg 16=Word key ->aligned 3 key.
Import QIr.
Definition Yhqw(start site:state 64 HostMemory.HostMemory)lower:=Yhqv site/\ exists e,reached QG.entry_call start YeH e/\ reached YeH e YcT site/\lower<=clock e/\ (Yav e ->Yav site) /\ Y4r site/\ exists pre m first bs pl rows n bo arr ws cells,Y9o start pre m e first lower bs pl rows n bo arr ws cells.
Theorem Yhqx input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=YlW bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) -> (forall pre mid e a mv,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YW4 e) ->forall pre m site,reached QG.entry_call start Yae pre ->inv pre ->Yl pre bo 24=Yl first bo 24/\Yql pre bs bo arr ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Yol YcT site(Ydv false)m ->lower<=clock site ->inv m ->YeYl bo arr pl rows n bs cells m -> (forall msg,Ya site(strlit "m")msg ->YbO site msg 152/\YbO site msg 160) /\ inv site/\ ((forall e,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->Yql e bs bo arr) ->Yql site bs bo arr) /\exists e,caller_path Yfk YeH e(Ydv false)m/\ lower<=clock e/\Yemt e site/\Yl site bo 24=Yl e bo 24/\ (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\ (forall prop,YvE e bs prop ->YvE site bs prop) /\ (forall protected,88<=w2n protected ->w2n protected<=w2n arr -> (Yhkk e bs pl rows n bo arr protected/\YW4 e/\Yg44 e bs) ->Yhkm e lower ->forall c,cells c ->Yhqw start site lower).
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YxD input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Ymg input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(Ydv false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yeiz start pre m lower bs pl rows n bo arr c M(Yaa _ _ _ D)U P ltac:(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yq;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yn e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->caller_path YmK YkG a YeH e ->Yn a mv -> (forall h,Yn e h ->w2n h<=w2n mv) ->reached YkG a YRs u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,Yeki u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(YhlL input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(YemE start e a u bs pl rows n bo arr tx log buf key mv _ M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(Yelz u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbO site msg 152/\YbO site msg 160) /\inv site/\((forall e,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->Yql e bs bo arr) ->Yql site bs bo arr) /\ exists e,caller_path Yfk YeH e(Ydv false)m/\lower<=clock e/\ inv e/\Yemt e site/\Yems e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&ToE&TimeE&Ie&Data&AtMessage&Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_&_&PlEnd&_) &_);lia|].
intros h H;pose proof(proj2 Ie c C)as(_&_& (eh&log&buf&items&r&He&_&_&_&BL&BH&_) &_).
unfold Yn in H,He;rewrite H in He;injection He as<-.
pose proof(proj1 Ie)as(h0&kb&bs0&tab0&_&_&_&Bound&_);lia.
- assert(Older:forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as<-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(Yhkg e site bs pl rows n bo arr c prop(proj2 Ie c C)_ Data Older R0).
pose proof Catalog as((_&_&EndPl&_) &_);lia. }
intros protected LoProtected HiProtected(GapE&RecipientSeed&InBlock)Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(tx&log&buf&dir&floor&key&storage&J&B&_&BufLo&EndB&Floor&_&SenderQuery&StorageLo&L&Scan&Empty&SenderE&_).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached Yae pre YcT site)by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(YN _ _(proj1 M)_ _ At)as PreCode.
pose proof Data as((fence&h&Fence&Limit) &_);pose proof(proj1 L)as Group.
assert(SB:w2n YG<=w2n bs)by(pose proof Catalog as((_&_&PlEnd&_) &_);lia).
destruct(AtMessage fence Fence RecipientSeed)as(msg&YhlN&Named&WarmTables&Value&Origin).
pose proof Data as(_&_&Dom&Byte&Globals).
destruct(Yhkq e site bs pl rows n bo arr tx log buf msg fence YhlN _ key L Fence SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In Yha];tauto)ltac:(apply Globals;left;reflexivity)ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)WarmTables Origin)as(SenderCell&Query&Owned).
destruct(YhlL input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(out&p&q&tx0&log0&buf0&dir0&floor0&key0&_&_&_&Tail&Align&_&Sq&_).
assert(Se:Ya e(strlit "sender")key0)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
assert(Aligned:aligned 3 key).
{ unfold Ya in SenderE,Se;rewrite SenderE in Se;now injection Se as<-. }
assert(Reserve:Y4r site).
{ refine(Yhqu site bs tx msg fence YhlN key _ Owned _ Aligned Named _ SenderCell).
- right;right;auto.
- unfold Ya;rewrite(Yhqt m e site ToE Path);exact SenderE. }
split;[|exists e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact TimeE|]]]].
2:{ split.
2:{ split;[exact Reserve|];exists pre,m,first,bs,pl,rows,n,bo,arr,ws,cells.
exact(conj At(conj Fresh(conj ToE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed(conj Sponge(conj Cells(conj Low(conj Initial(conj Ptr Gap))))))))))))). }
apply(Yemv e site bs pl rows n bo arr tx log _ Group Data).
intros hh x H LowX;apply(Older hh x H);lia. }
intros m0 k0 Nm Cell.
unfold Ya in Nm,Named.
rewrite Named in Nm;injection Nm as<-.
rewrite SenderCell in Cell;now injection Cell as<-. }
assert(InvE:forall e,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhlK input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbO site msg 152/\YbO site msg 160) /\inv site/\ ((forall e,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->Yql e bs bo arr) ->Yql site bs bo arr) /\ exists e,caller_path Yfk YeH e(Ydv false)m/\ lower<=clock e/\ Yemt e site/\Yems e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yaa _ _ _ D)U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhkf e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(Yemr start e a sn s1 mv tab M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End QcIG.
Module QcIH.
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
Import Qb8 QbY QkC QU Qcb Qaw QKG QqO Qmv Qan QcH2 QcIG Qah QaI QUX QQG QcGt QaM QQ QcFa QoN Qai Qnx Qc4 QJ QXX Qa5 QN QG Qaz Qae Qak Qh5 Qb3d QcFW QcFV QIT Qad.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem Yhqy input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=YlW bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->YgP first bo arr pl rows n bs ws u ->YgP first bo arr pl rows n bs ws v) -> (forall pre mid e a mv,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YW4 e) -> (forall pre mid e,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->Yhkk e bs pl rows n bo arr bo/\YW4 e/\Yg44 e bs/\Yhkm e lower) ->forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc ->Yhqw start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yh8Z start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(YewM start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YV6 start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia) (ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(Yhqx input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)as(Lk&_&_&e&PathE&TimeE&_&_&_&_&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl).
Qed.
Theorem Yhqz input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=YlW bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->YgP first bo arr pl rows n bs ws u ->YgP first bo arr pl rows n bs ws v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter/\iteration_descriptor_ceiling iter) -> (forall pre mid e a mv,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YW4 e) ->forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc ->Yhqw start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(Yhqy input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(Yhnp input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QcIH.
Module QcII.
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
Import QN QT QJ QQ QG Qac QY QnE Qqw QbY QaX QaM QeT Qdb.
Import alignment.
Import SourceSemantics.
Import Qvy QkP Qd5 Qb8 Qtp QoN Qlf QqB Qh5 QJH QjP QAV Qcb Qb1L QbYH QaI Qai Qab QY Qaf.
Import SourceSemantics Parameters.
Import QoN QqB Qcb Qat QJ Qaf QQ Qac QY Qai QbY Qh5 Qd5 Qb8 Qlf QN QT Qvy Qqw Qtp QJH QjP QAV QeT QaX QkP QvP QG QaI Qab QaM.
Import Parameters SourceSemantics.
Import Qvy QbYH QeT QnE Qqw QbY QaX QaI Qdb QiF Qef Qnj Qaem Qow QhI Qdx Qha QbX Qagm QT QN QJ Qaf QiB QG QY QQ Qbe QaQ Qai QgV QaM Qac QaMx.
Import ProtectedGlobal Qdc.
Import words alignment.
Import QT QN QJ QG QiB QY QQ QaQ Qdc QhI QaM Qdx Qac Qbe Qaf.
Import alist.
Import option.
Import QT QaQ QQ Qac QJ Qab QN QY Qdc QbYH QT6 QbYJ Qd5 QdK Qe8 QTd Qaf Qdb QSB.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
  Lemma Yhr0 {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop): (forall a b,Yj b=Yj a ->P a ->P b) -> (forall a u v,Yhnr a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->caller_path Yk8 target fin p s ->history_tail_check p=true ->code s=Yi ->reached root start p s ->clock fin<=clock s/\(P s ->P fin).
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
+eapply Same;[exact(YCM(fun x:state 64 F=>x)no_reads ltac:(intros f Bad;discriminate Bad)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.
  Theorem Yhr1 input ctxt s0 k b(first initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let J:=fun s=>YgP first bo arr pl rows n bs ws s/\YkX s bs bo/\memory s x=memory first x in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->88<=w2n bo ->w2n bs<=w2n bo ->w2n x+8<=w2n bo ->w2n bs+72<=w2n x ->reached QG.entry_call start YaM b ->Yj first=Yj b ->J first -> (forall bret,evaluate(YjF,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) -> (forall h hret,reached YlK b Yja h ->evaluate(Ygk,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->reached QG.entry_call start(Seq Yeb Yfs)initial ->lower<=clock initial ->J initial.
Proof.
intros D start J M B U P Low Before XBo XBs R Fm Initial BeaconJ HistJ Site Time.
assert(Same:forall u v,Yj v=Yj u ->J u ->J v).
{ intros u v E(G&Gap&W);split;[exact(YewL first bo arr pl rows n bs ws u v E G)|split].
- change(YkX(Yj v)bs bo);rewrite E;exact Gap.
- change(memory(Yj v)x=memory first x);rewrite E;exact W. }
destruct(YLH start initial M Site)as(b0&At&Path).
assert(E0:b0=b)by(exact(YeT start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(YtS _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path Yk8(Seq Yeb Yfs)initial(Seq YjF Yof)b)in Way.
destruct(YvU Yk8 _ initial b YjF Yof eq_refl Way)as(bret&Beacon&NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration Yk8 _ initial bret(strlit "lasth")One Ycu7(Seq YCB Yja)eq_refl NextB)as(val&Arg&Valid&More).
destruct(YvU Yk8 _ initial _ YCB Yja eq_refl More)as(h&Hash&History).
change(caller_path Yk8(Seq Yeb Yfs)initial(Seq Ygk Yhd)h)in History.
destruct(YvU Yk8 _ initial h Ygk Yhd eq_refl History)as(hret&Run&Tail).
assert(Rb:reached YlK b Yof bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached YlK b Yja h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached YlK b Yhd hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:Yj h=Yj(set_var(strlit "lasth")val bret)).
{ exact(YCM(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(Same first b(eq_sym Fm)Initial)as Jb.
pose proof(BeaconJ bret Beacon ltac:(lia)Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh Run ltac:(lia)Jh)as Jhret.
refine(proj2(Yhr0 _ b initial _ _ _ J Same _ Tail history_tail_checked(YN _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(YewV p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as((Mu& [Out Cat] &Word&Rows) &Gap&W).
destruct(Ys3 start u v lower M B Visit U P ltac:(lia)Run1)as(hf&H&_&_&Dom&Byte&Older).
destruct(Yej1 u v bs pl rows n bo arr ws hf(Cat ws eq_refl)H Dom Byte Older Rows)as(Eq&Next).
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0&key&owner&tab&_&_&_&_& (N&_) &_);exact N. }
split;[split;[exact(YI _ _ _ _ Run1 Mu)|split;[split|exact(conj(eq_trans Eq Word)Next)]]|split].
+exact(YcyM start u v lower bo arr(n2w 0)M B Visit U P ltac:(lia)Run1 Low Out).
+intros c C;exact(YeAl start u v lower bo arr pl rows n bs c M B U P ltac:(lia)Visit Run1(Cat c C)).
+exact(proj2(Yej0 u v bs pl rows n bo arr ws hf _(Cat ws eq_refl)H Dom Byte Older Gap)).
+rewrite(YgPX start u v lower bo x M B U P Visit ltac:(lia)BoU XBo Run1);exact W.
- destruct Old as((Mu& [Out Cat] &Word&Rows) &Gap&W).
pose proof(Cat ws eq_refl)as C;pose proof(proj1(proj1 C))as Bs.
assert(Bo:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0&key&owner&tab&_&_&_&_& (N&_) &_);exact N. }
split;[split;[exact(YI _ _ _ _ Run1 Mu)|split;[split|split]]|split].
+apply(YeeL u v bo arr(n2w 0));[|exact Mu|exact Run1|exact Out].
intros q Bq;rewrite Bs in Bq;injection Bq as<-;exact Before.
+intros c Wc;exact(YeYj u v bo arr pl rows n bs c Mu Run1(Cat c Wc)).
+exact(eq_trans(YgPW input ctxt s0 k u v lower bo 24 D M B U P Visit ltac:(lia)Bo ltac:(lia)Run1)Word).
+exact(YewZ u v bo arr pl rows n bs ws Mu Run1 C Rows).
+exact(YewY u v bo arr pl rows n bs ws _ Mu Run1 C Gap).
+rewrite(YgPY input ctxt s0 k u v lower x D M B U P Visit ltac:(lia)ltac:(intros bs' Hb;rewrite Bs in Hb;injection Hb as<-;exact XBs)Run1);exact W.
Qed.
End QcII.
Module QMn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QaX Qab QdK.
Open Scope N_scope.
Local Opaque guestAst Yi.
Example history_call_is_system:exists args,Ygk=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args.
Proof. eexists;reflexivity. Qed.
  End QMn.
Module QcIJ.
Import Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qfq Qbm Qcq QeZ QaT QaL Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdn QhI QbY Qab Qaz Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import QeO Qdq QbX Qq9 QkI Qc7 Qkt QbJo QhA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qs2 QaJ Qpl Qrz.
Import Qc3L.
  Definition Yhr2 {F}(en:state 64 F)bo owner tab(gb:word 64)(gn:N):=exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yan en bs 72(Yo r) /\ Yn en hp/\w2n hp<=w2n Yy/\Ybl en hp r/\Qat.table_stride r=24/\24<=gn/\ forall base bytes,(base=bo/\bytes=72) \/ (base=owner/\bytes=72) \/ (base=tab/\bytes=88) \/ (base=gb/\bytes=gn) ->88<=w2n base/\w2n base+bytes<=w2n hp/\let ar:=table_arrays_at r in YoY base bytes(Yo r)(array_keys ar)(array_nodes ar)(array_order ar)(Yde ar)(Qat.table_stride r).
Theorem Yhr3 {F}(en:state 64 F)bo owner tab gb gn:Yhr2 en bo owner tab gb gn ->YhQb en bo owner tab.
Proof.
intros(bs&hp&r&Bs&Slot&H&Cap&Ready&Stride&_&Outside).
exists bs,hp,r;repeat(split;[eassumption|]);intros base bytes In;apply Outside;intuition.
Qed.
Theorem Yhr4 {F}(en fin:state 64 F)bo owner tab gb gn val(a:word 64):mapped en ->Yhr2 en bo owner tab gb gn ->YD gb gn a ->evaluate(record_read,en)=(Some(panSem.Return val),fin) ->memory fin a=memory en a.
Proof.
intros M(bs&hp&r&Bs&Slot&H&Cap&Ready&Stride&Wide24&Outside)Cell Mark.
destruct(Yp7 en fin bs(Yo r)val(proj1 M)Bs Slot Mark)as(u&z&rv&key&Entry&Exit&Addr&T&K&V&Call).
destruct(Outside gb gn ltac:(intuition))as(Lo&Hi&Apart).
change(memory(Yj fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:Ybl u hp r).
{ destruct Ready as(Low&Width&Wide&Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Ymt en u hp hp(Yo r) (Yaw r) (Qat.table_stride r)3(table_arrays_at r)Content(N.le_refl _)Width Stride).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cell Seg At;change(memory(Yj u)cell=memory en cell);now rewrite Entry. }
assert(Hu:Yn u hp)by(change(Yn(Yj u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(Yj u));now rewrite Entry).
rewrite(Ylk u z hp r key(n2w 1)rv Ru Hu Cap Mu T K V Call gb gn a Lo Wide24 Hi Apart Cell).
change(memory(Yj u)a=memory en a);now rewrite Entry.
Qed.
End QcIJ.
Module QcIK.
Import Qaz Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QgW Qhy QaX Qae.
Import SourceSemantics.
Import Qfq Qbm Qcq QeZ QaT QaL Qaa QfM Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qdn QhI QbY Qab Qaz Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import QeO Qdq QbX Qq9 QkI QtT QtV Qc7 QjP Qaa Qkt QbJo QhA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qc3M.
Import QaJ Qpl Qc3L Qbh Qkk QcIJ Qc3N.
  Definition Yhr5 {F}(sys:state 64 F)lower bo(gb:word 64)(gn:N):=forall st last rv target owner tab stop,reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ya st(strlit "addr")target ->Yt6 st owner tab stop ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals st) ->Yn sys owner ->block_prefix_frame sys st owner ->forall en,reached block_lookup_tail st record_read en ->Yj en=Yj st ->Ya en(strlit "addr")target ->Yhr2 en bo owner tab gb gn.
Lemma Yhr6 {F}(sys:state 64 F)lower bo gb gn:Yhr5 sys lower bo gb gn ->YhQg sys lower bo.
Proof.
intros Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
right;right;exact(Yhr3 _ _ _ _ _ _(Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key)).
Qed.
  Definition Yhr7 {F}(s:state 64 F)cap bo(gb:word 64)(gn:N):=exists bs r,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72(Yo r) /\ 88<=w2n bs/\w2n bs+80<=w2n cap/\88<=w2n bo/\ Ybl s cap r/\Qat.table_stride r=24/\ (let ar:=table_arrays_at r in YoY bo 72(Yo r)(array_keys ar)(array_nodes ar)(array_order ar)(Yde ar)(Qat.table_stride r)) /\ 88<=w2n gb/\24<=gn/\w2n gb+gn<=w2n bo/\ let ar:=table_arrays_at r in YoY gb gn(Yo r)(array_keys ar)(array_nodes ar)(array_order ar)(Yde ar)(Qat.table_stride r).
Theorem Yhr8 {F}(s en:state 64 F)bo owner tab(stop:word 64)gb gn:Yhr7 s owner bo gb gn ->block_prefix_frame s en owner ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->w2n tab+88<=w2n stop ->YaJ(w2n stop)(globals en) ->Yhr2 en bo owner tab gb gn.
Proof.
intros(bs&r&Bs&Slot&BL&BH&BoL& (Low&Width&Wide&Content) &Stride&Outside&GLo&GW&GHi&GOut) (G&Dom&Byte&Cells)Old Gap Tab(hp&H&Bound&Cap).
pose proof(YcE s owner(Yo r) (Yaw r) (Qat.table_stride r) (table_arrays_at r)Content Low Wide)as Bounds.
assert(R:Ybl en hp r).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s en owner hp(Yo r) (Yaw r) (Qat.table_stride r)3(table_arrays_at r)Content ltac:(lia)Width Stride Dom Byte).
intros b n a Seg[L Hi];destruct(Bounds b n Seg)as(Lb&_&End);apply Cells;lia. }
assert(Loaded:Yan en bs 72(Yo r)).
{ destruct Slot as(D&Val);split;[now rewrite Dom|unfold Yl;rewrite Cells;[exact Val|rewrite Yq by(pose proof(w2n_lt owner);lia);lia|rewrite Yq by(pose proof(w2n_lt owner);lia);lia]]. }
exists bs,hp,r;split;[now rewrite G|split;[exact Loaded|split;[exact H|split;[exact Cap|split;[exact R|split;[exact Stride|split;[exact GW|]]]]]]].
intros base bytes Region;destruct Region as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat first[exact Outside|exact GOut|split;[lia|]].
all:unfold YoY;repeat split;right;apply N.le_trans with(w2n owner);try lia.
all:apply Bounds;unfold YIi,Yr5;auto 8.
Qed.
Lemma Yhr9 {F}(sys:state 64 F)lower bo gb gn: (forall owner,Yn sys owner ->Yhr7 sys owner bo gb gn) ->Yhr5 sys lower bo gb gn.
Proof.
intros Entry st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
apply(Yhr8 sys en bo owner tab stop gb gn(Entry owner H));try assumption.
- change(block_prefix_frame sys(Yj en)owner);now rewrite Frame.
- exact(proj1(proj2(proj2 Row))).
- change(YaJ(w2n stop)(globals(Yj en)));now rewrite Frame.
Qed.
End QcIK.
Module QcIL.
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
Import QJ QT QN Qab.
Import Qak.
Import QaA.
Import QJ Qab QN QT.
Import Qak Qab.
Import QT QJ Qab QN.
Import Base.
Import SourceSemantics.
Import QT QJ QN Qak.
Import Parameters.
Import extra.
Import Qab.
Import QJ Qab QN QT.
Import Qab.
Import QJ QN QT.
Import QJ QN QT.
Import list.
Import QJ QN QT.
Import QT QN QJ Qab QaA Qak.
Import QT QN.
Import QT QN QJ Qab.
Import Qak.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qgr QmN QT QN QJ.
Import QT QN QJ Qab.
Import Relations.
Import panSem.
Import Qab.
Import lemmas.
Import QT QN.
Import asm.
Import alignment.
Import QJ QaA.
Import Qab.
Import QT QN.
Import QaA QJ.
Import Qak.
Import QJ.
Import Qab.
Import finite_map alist.
Import QN QT QJ.
Import Qak.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QT QJ.
Import QbY QN.
Import Qak.
Import QJ.
Import QN QT QJ QaA.
Import QN.
Import QT.
Import QJ.
Import QaA.
Import alist.
Import panProps.
Import QT QN QaA.
Import QN QT QJ.
Import QT QaA QN.
Import Qab.
Import QJ.
Import QJ QN QT.
Import QN QT Qab QJ.
Import QN QT QJ Qab.
Import QJ.
Import QT QN QJ Qab.
Import Qak.
Import QN QT QJ.
Import QN QT QJ Qab QaA.
Import QT QN.
Import QJ Qab.
Import Qak.
Import QaA.
Import Qdi.
Import QbY.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import QN QJ.
Import QaA.
Import QN.
Import QaA Qab.
Import Qab.
Import QT QN QaA Qak.
Import Qak.
Import QJ QT QN.
Import QJ QN QT Qab.
Import QaA Qab QJ QN QT.
Import QT QN QJ.
Import QJ.
Import Qab QJ QN QT Qak.
Import QN QT QJ.
Import QaA.
Import Qab.
Import QJ Qab QN QT.
Import QT QN.
Import Qab.
Import QN QT Qab.
Import QJ.
Import QJ.
Import Qab.
Import QaA Qak.
Import Qak.
Import QT QN Qab.
Import QJ.
Import QaA.
Import QaA QN QT.
Import Qab.
Import SourceAllocation.
Import QaA.
Import Qab.
Import Qak QJ QT QN Qab.
Import QaA.
Import Qab.
Import Qab.
Import QT QN QJ.
Import QaA.
Import QN QT QJ.
Import Qab.
Import Qab.
Import QT.
Import QN QJ.
Import QN QT QJ Qab.
Import Qak.
Import QJ QN.
Import QT QJ QN.
Import QN QT QJ.
Import QaA Qak.
Import Qdi.
Import Qak.
Import QaA.
Import QbY.
Import Qab.
Import Ast HostMemory.
Import QT Qab QJ QN Qak.
Import QT Qab QN.
Import QT QJ Qab QN.
Import QN QT.
Import QN QT.
Import QJ.
Import Qab.
Import QN QT Qak.
Import QJ Qab.
Import QJ Qab.
Import QN QT.
Import QT QN.
Import QN QJ.
Import Qak.
Import QN QT.
Import QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT QN QJ Qgr QmN.
Import QT QN QJ.
Import QN QT.
Import QaA.
Import QT Qab QJ QN.
Import QN QT.
Import QJ.
Import QT QN.
Import QaA QN QT.
Import Qab.
Import QN QT QJ.
Import Qab Qak.
Import QN QT.
Import QJ.
Import QaA Qak.
Import Qdi.
Import QbY.
Import Qab.
Import Qab.
Import QN.
Import QJ.
Import QJ QN.
Import QN QT.
Import QN QJ.
Import QN QT QJ.
Import Qab.
Import QJ.
Import QN QT QJ.
Import QN QJ.
Import QT.
Import QaA Qak.
Import QJ.
Import Qab.
Import QN.
Import Qab QN QT QJ Qak.
Import QJ QN.
Import QN QT QJ.
Import QT QN QaA Qab QJ.
Import QN QT QJ.
Import QaA Qak.
Import Qdi.
Import QbY.
Import QN QT QJ.
Import QN QJ.
Import QN QT QJ.
Import Qab.
Import QN QT QJ.
Import QN QT QJ Qak.
Import QJ QN QT.
Import Qab QJ QN QT Qak.
Import QJ QN QT Qak.
Import QJ.
Import QN QJ.
Import Qab QJ QN QT QaA.
Import Qab.
Import QaA.
Import QN QT.
Import Qab QJ QN QT.
Import Qak.
Import QJ.
Import QN QT Qak.
Import QJ Qab QT QN.
Import Qab.
Import QJ QT QN QaA Qdi.
Import Qak.
Import QJ QN QT.
Import QN QT Qab QJ.
Import QT QJ QN Qak Qh5 QaA.
Import QaA Qab.
Import QN QT QJ.
Import QJ Qab QN QT.
Import pan_commonProps.
Import QN QT QJ.
Import Qak QJ.
Import Qak.
Import QJ.
Import Qab.
Import QN QT Qak QJ.
Import QaA.
Import QJ Qab.
Import QJ QN QT.
Import QaA.
Import Qab.
Import QJ QN QT QaA Qak.
Import QN QT QJ Qak.
Import QJ QN QT.
Import Qab QN QJ.
Import QJ.
Import QN QT QJ.
Import QN QT QJ.
Import QJ.
Import Qak.
Import QT QN Qab.
Import QT QJ.
Import QN QT QJ Qak Qab.
Import QJ QN QT.
Import Qab Qak.
Import QJ QN.
Import QN.
Import QT.
Import HostMemory.
Import QT QN.
Import QaA.
Import QN.
Import Qak.
Import QaA.
Import QaA Qak.
Import QN QJ Qab.
Import QT.
Import QT QN QJ.
Import Qak.
Import QaA.
Import QT QN QJ.
Import Qak.
Import QT QN QJ.
Import QJ.
Import QN QJ.
Import Qak.
Import QJ QN QT.
Import QJ QN Qak.
Import QJ QN QT Qak.
Import QN QJ QT.
Import Qab QJ QN QT Qak.
Import QJ Qak.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Qak.
Import QJ.
Import QaA QJ.
Import Qab.
Import QT QN QJ QaA.
Import Qab.
Import Parameters.
Import QJ.
Import Qab.
Import Qab.
Import QJ Qab QN.
Import QT QN.
Import QJ Qab QaA.
Import Qdi Qak.
Import Qdi.
Import Qak.
Import list rich_list.
Import QJ QN QT.
Import QT.
Import Qak.
Import QT QN QJ.
Import QT Qab QJ Qak QaA QN.
Import FunctionalExtensionality PropExtensionality.
Import QT QN QJ.
Import Qab.
Import QN QT.
Import QN QT.
Import QaA QJ.
Import Qak QJ QaA Qdi.
Import QJ QT QN.
Import QT QJ QN Qdi Qak QaA.
Import Qab.
Import QN QJ Qab.
Import QT.
Import Qak.
Import Qh5 QqO.
Import QXX.
Import Qh5.
Import QJ QN QT Qak QbY.
Import Qab.
Import Qh5.
Import Qak QN QT QJ.
Import QJ QN QT.
Import Qh5.
Import QT QN QJ QbY Qak.
Import Qak.
Import QN QT QJ Qak QaA.
Import QbY.
Import Qab.
Import Qh5.
Import QbY QaA.
Import QbY.
Import Qak QaA Qdi.
Import QbY.
Import QXX.
Import QJ QN QT Qab.
Import QbY QN QT QJ.
Import QXX.
Import Qab.
Import QXX QqO QJc QuY.
Import QJc QuY.
Import QJc.
Import QqO QJ QN QT Qak QbY.
Import List.
Import QJ Qak QbY Qab Qh5.
Import QJc QN QT.
Import Qdi QaA.
Import Qab QN QT QJ.
Import QT QJ.
Import QJ Qak QN QT.
Import QbY.
Import QJ Qak.
Import QbY.
Import QN QT QJ QbY.
Import Qh5 Qab QaA Qdi.
Import Qak.
Import QT QN QJ.
Import Qak.
Import QT QJ Qab QN Qak.
Import Qak.
Import QbY.
Import QaA.
Import QbY.
Import QbY.
Import QN QT QJ.
Import QaA.
Import QN QT QJ Qak QaA.
Import QbY QT QN.
Import QT QN.
Import QJ Qak QaA.
Import Qak.
Import QJ QT QN.
Import QcII.
Import QaA.
Import Qak Qdi Qab.
Import Qab QN QT QJ.
Import QaA.
Import QJ.
Import QaA.
Import QaA QSa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma Y1P {F}(u v:state 64 F)args:panSem.code u=Yi ->evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->exists ls rv z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\ v=set_locals(locals u)z/\ reached(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u body(set_locals ls(dec_clock u)) /\ Yvc args u(set_locals ls(dec_clock u)).
Proof.
intros Code Run.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ Code Fn Look)as Eq;subst pc.
exists ls,rv,mid;split;[exact Body|split;[reflexivity|split]].
- eapply reached_child;[apply reached_root|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Run)]].
- exists vs,body,ls,rt;split;[exact Args|split;[exact Look|reflexivity]].
Qed.
      End QcIL.
Module QcIM.
Import Qaz QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah Qfq Qbm Qcq QeZ QaT Qaa QG QfM Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qdn Qac QhI Qan Qcw Qag QbY Qab Qaz Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import QeO Qdq QbX Qq9 QkI QtT QtV QAo Qc7 QgG Qaa Qc3H Qc3G Qkt QhW Qh9 QbJo QhA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QP8.
Import Qpl Qkk QcIJ Qc3N.
Import QcIK Qc3M Qc3H Qh9 QhW Qc3K Qc1 QaYa Qc3L.
  Theorem YhrA input ctxt s0 k sys result fin lower bo off target ret owner tab stop(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals result) ->Yt6 result owner tab stop ->Yd6L sys result fin target ret -> (forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->w2n x+8<=w2n bo ->exists ready last,reached body sys Yml ready/\evaluate(Yml,ready)=(Some(panSem.Return ret),last) /\ Yj fin=Yj last/\clock fin=clock last/\memory ready(bo+n2w off)%w=memory result(bo+n2w off)%w/\memory ready x=memory result x.
Proof.
intros D start Sys U P Time Run Name Small Old Gap(hp&H&Bound&Cap)Row(lookup&codefin&cv&At&Code&Key&Done&Keep)XBuf XBo.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Sys)as C.
assert(G:FLOOKUP(globals lookup)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yoq body=true)At));exact Name).
pose proof(YaP _ _ _ _ At)as End;rewrite Run,Code in End;cbn[snd]in End.
destruct(YhQX _ start sys lookup lower bo(proj2(proj2 lookup_workspace_sites))M(Yaa _ _ _ D)U P Sys At ltac:(pose proof(evaluate_clock _ _ _ _ Code);lia)G)as(_&Front&buf&nib&Klo&Nlo&Live).
destruct(Keep hp H Cap)as(next&New&Sizes&Ts&Dom&_&Cells).
pose proof(proj1(proj2(proj2 Row)))as Fit.
assert(Look:Yt6 lookup owner tab stop).
{ apply(YcbJ result lookup owner tab stop Row Ts Dom);unfold Yl.
- apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros n Sm;apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply Yq;pose proof(w2n_lt hp);lia).
pose proof(YhQa lookup codefin next owner tab stop buf cv a(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)New(proj2 Sizes)Look ltac:(lia)Gap ltac:(lia) (proj1(Live _ _(reached_root _ _)))ltac:(lia)ltac:(lia)ltac:(lia)Code)as W.
pose proof(XBuf _ _ _ At(proj1(Live _ _(reached_root _ _))))as XB.
pose proof(YhQa lookup codefin next owner tab stop buf cv x(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)New(proj2 Sizes)Look ltac:(lia)Gap ltac:(lia) (proj1(Live _ _(reached_root _ _)))ltac:(lia)ltac:(lia)ltac:(lia)Code)as WX.
destruct Done as(ready&finish&Visit&Eq&Tail&Frame&Clock);exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- change(memory(Yj ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a);rewrite W;apply Cells;lia.
- change(memory(Yj ready)x=memory result x);rewrite Eq;change(memory codefin x=memory result x);rewrite WX;apply Cells;lia.
Qed.
Theorem YhrB input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->reached body sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals st) ->Yt6 st owner tab stop ->Ya st(strlit "addr")target ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) -> (forall en,reached block_lookup_tail st record_read en ->Yj en=Yj st ->Ya en(strlit "addr")target ->Yhr2 en bo owner tab gb gn) ->YD gb gn x ->w2n x+8<=w2n bo ->w2n YG<=w2n x -> (forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->w2n nib+64<=w2n x) ->memory last x=memory st x.
Proof.
intros D start Sys At U P Time Name Old Gap Credit Row Addr Run Own XGap XBo XSp XNib.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Ms.
destruct(YqK _ st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&val&MarkAt&Entry&Key&Mark&Next&_&ReadAt&Read&Exit)].
- change(memory(Yj last)x=memory st x);now rewrite Eq.
- pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof(Yhr4 en fin bo owner tab gb gn val x Me(Own en MarkAt Entry Key)XGap Mark)as W.
assert(Ce:YaJ(w2n stop)(globals en))by(change(YaJ(w2n stop)(globals(Yj en)));now rewrite Entry).
pose proof(Ycui(w2n stop)_(proj2 mark_heap_checks)en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:YaJ(w2n stop)(globals before))by(change(YaJ(w2n stop)(globals(Yj before)));now rewrite Next).
destruct Cb as(hp&H&Bound&Cap).
pose proof(QY.reached_trans _ _ _ _ _ _ At ReadAt)as Here.
pose proof(YaP _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")Yoq body=true)Here));exact Name).
destruct(YhQX after_block_read start sys before lower bo(proj1(proj2 lookup_workspace_sites))M(Yaa _ _ _ D)U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia)G)as(_&Front&buf&nib&Klo&Nlo&Live).
pose proof(XNib _ _ _ Here(proj1(proj2(Live _ _(reached_root _ _)))))as XN.
pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib x lower rv D(QY.reached_trans _ _ _ _ _ _ Sys Here)H Cap ltac:(lia) (proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)U P Read ltac:(lia))as Witness.
change(memory(Yj last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x).
rewrite(YkW before done_ x rv(YN _ _(proj1 Ms)_ _ ReadAt)Witness Read).
change(memory(Yj before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite W.
change(memory(Yj en)x=memory st x);now rewrite Entry.
Qed.
Theorem YhrC input ctxt s0 k sys fin lower bo off ret gb gn(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->Yhr5 sys lower bo gb gn ->YD gb gn x ->88<=w2n x ->w2n x+8<=w2n bo ->w2n YG<=w2n x -> (forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->w2n nib+64<=w2n x) -> (forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->exists ready last,reached body sys Yml ready/\evaluate(Yml,ready)=(Some(panSem.Return ret),last) /\ Yj fin=Yj last/\clock fin=clock last/\memory ready(bo+n2w off)%w=memory sys(bo+n2w off)%w/\memory ready x=memory sys x.
Proof.
intros D start Sys U P Time Run Name Small OwnG XGap X88 XBo XSp XNib XBuf.
pose proof(Yhr6 sys lower bo gb gn OwnG)as Own.
destruct(YhQV input ctxt s0 k sys fin lower bo off ret D Sys U P Time Run Name Small)as(st&last&rv&target&At&Read&Cut&Addr&Fresh& (owner&tab&stop&Row&Old&Gap&Credit&Base&Prefix) &result&Exit&Carry).
destruct(YhQf input ctxt s0 k sys st last lower bo off target owner tab stop rv D Sys At U P ltac:(rewrite Run;exact Time)Name Small Old Gap Credit Row Addr Read(Own st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix))as(Rlast&Word).
pose proof(YhrB input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn x D Sys At U P ltac:(rewrite Run;exact Time)Name Old Gap Credit Row Addr Read(OwnG st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix)XGap XBo XSp XNib)as WordX.
assert(PreX:memory st x=memory sys x)by(apply(proj2(proj2(proj2 Prefix)));lia).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yie block_lookup_tail st last(w2n stop)rv(YN _ _(YN _ _(proj1 M)_ _ Sys)_ _ At)eq_refl eq_refl eq_refl Credit Read)as Limit.
assert(R:Yt6 result owner tab stop)by(change(Yt6(Yj result)owner tab stop);now rewrite Exit).
assert(Cr:YaJ(w2n stop)(globals result))by(change(YaJ(w2n stop)(globals(Yj result)));now rewrite Exit).
destruct(YhrA input ctxt s0 k sys result fin lower bo off target ret owner tab stop x D Sys U P Time Run Name Small Old Gap Cr R Carry XBuf XBo)as(ready&finish&Visit&Tail&Frame&Clock&End&EndX).
exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- rewrite End;change(memory(Yj result)(bo+n2w off)%w=memory sys(bo+n2w off)%w);rewrite Exit;exact(eq_trans Word Fresh).
- rewrite EndX;change(memory(Yj result)x=memory sys x);rewrite Exit;exact(eq_trans WordX PreX).
Qed.
End QcIM.
Module QcIN.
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
Import Qag QJ QT QN QaH QY Qab.
Import QJ Qab QN QT QY.
Import Qag.
Import Qab.
Import QT QJ Qab QN.
Import Base.
Import SourceSemantics.
Import QT Qan QJ QY QN Qaz Qbz.
Import Parameters.
Import extra.
Import Qab.
Import QY Qag.
Import Qag QJ QY Qab QN QT.
Import Qab.
Import QJ QY QN QT.
Import QJ QN QT QY Qag.
Import list.
Import Qag QJ QN QT QY.
Import QT QN QaH QJ QY Qab QaB.
Import QaJ.
Import QT QN.
Import QT QN QaH QJ Qab.
Import Qag Qae QY.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qgr QmN QT QN QJ.
Import QY.
Import QT QN QJ QY Qab QaH Qag.
Import QaH.
Import Relations.
Import QY QaH.
Import panSem.
Import Qab.
Import lemmas.
Import QT QN.
Import asm.
Import alignment.
Import QJ.
Import Qab.
Import QY.
Import Qag.
Import Qag.
Import QT QN.
Import QJ.
Import QY QJ.
Import Qae.
Import Qag Qat.
Import Qab.
Import finite_map alist.
Import QN QT QJ.
Import QY.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QT QJ.
Import QbY QN.
Import QJ.
Import QN QT QJ.
Import QY.
Import QN.
Import QT.
Import QJ.
Import alist.
Import panProps.
Import Qan.
Import QY Qag.
Import QT QN.
Import QN QT QJ.
Import QaH.
Import QT QN.
Import Qab.
Import QJ QY.
Import Qae.
Import QJ QN QT Qag QY.
Import QN QT Qab QY QJ.
Import QY.
Import QN QT QJ Qag Qae Qab.
Import Qag QJ.
Import QY.
Import QT QN QaH QJ Qab.
Import Qag QaB.
Import QY.
Import Qag.
Import Qae.
Import Qae QN QT QJ QY.
Import Qae QN QT QJ QY Qab Qag.
Import QT QN.
Import QaH QJ Qab.
Import Qag Qae QY.
Import QaB.
Import Qan.
Import Qa6.
Import Qc1.
Import QaJ.
Import QbO Qaz.
Import Qbz.
Import QbE.
Import Qbm Qat.
Import QbY.
Import QcM QhJ.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Qa6.
Import QkH.
Import ZArith.
Import Qae.
Import Classical.
Import QN QJ QaJ.
Import Qbm.
Import Qbz Qan.
Import Qbm Qbz.
Import QN Qbz.
Import Qat Qab.
Import Qab.
Import Qat QbO QaJ.
Import Qag QaJ.
Import Qa6 Qag QaB.
Import QbE.
Import QbE.
Import Qae.
Import Qag.
Import QT QN Qag.
Import QaB Qag.
Import QJ QT QN QY Qag.
Import Qag.
Import Qae.
Import QJ QN QT Qab Qag QY QaH.
Import Qab QJ QN QT.
Import QT QN QY QJ.
Import Qan QJ.
Import Qag Qab QJ QN QT QY.
Import Qae QN QT QJ QY.
Import Qat.
Import Qab.
Import QaH.
Import Qae.
Import QJ QY Qab QN QT QaH Qag.
Import QT QN.
Import Qab.
Import QN QT Qab.
Import QJ.
Import QJ.
Import Qab.
Import QaH.
Import Qag.
Import Qae.
Import QT QN Qab.
Import QJ.
Import Qae QN QT.
Import Qab.
Import SourceAllocation.
Import Qae.
Import Qbm QaJ.
Import QY.
Import Qab.
Import QaB.
Import QJ QT QN Qab QY.
Import Qag.
Import Qab.
Import Qab.
Import Qae.
Import QT QN QJ.
Import QN QT QJ Qag QY.
Import Qae.
Import Qae.
Import QaB.
Import QY.
Import Qaz.
Import Qab.
Import Qab.
Import Qag.
Import QaB.
Import QT.
Import QN QJ.
Import QN QT QJ Qae Qab.
Import QaB.
Import Qag.
Import Qaz.
Import QbO.
Import QaJ.
Import Qat QbE.
Import Qbm.
Import Qbm QbO QaJ Qat Qae QbE.
Import Qag Qan Qc1 QJ QaJ QN Qae.
Import QT Qag Qa6 Qc1 QJ QkH QN.
Import Qbm.
Import QbO Qaz.
Import QN QT QJ Qag Qbz.
Import Qa6.
Import QY Qae.
Import Qbm.
Import Qan.
Import Qan.
Import Qan.
Import QaB.
Import Qag.
Import QbY.
Import QcM Qab.
Import Qaz.
Import Qat QhJ.
Import QbE.
Import QaJ.
Import Ast HostMemory.
Import QaB QT Qan Qab QJ QY QaJ QN Qae.
Import Qat.
Import Qbm QbE QaJ.
Import Qbm.
Import Qbm QT Qab QaJ QN Qat Qae QbE.
Import QaB QT QJ Qab QaJ QN.
Import QbO.
Import QbE.
Import QbE.
Import QaJ.
Import Qc1.
Import QaJ Qaz.
Import QN QT Qbm QaJ Qat Qae.
Import QN QT Qae.
Import QJ.
Import QY Qae.
Import Qab.
Import QaB Qag.
Import Qbm.
Import Qa6 Qan.
Import QkH Qc1.
Import QaJ.
Import QN QT Qae.
Import QaB.
Import Qag.
Import QJ Qab.
Import QJ Qab.
Import QN QT.
Import QaH.
Import QT QN.
Import QN QJ.
Import Qag.
Import QY Qae.
Import Qan.
Import QY.
Import Qag.
Import QN QT.
Import QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT QN QJ Qgr QmN.
Import QT QN QJ.
Import QbE QaJ Qaz.
Import Qae.
Import QN QT.
Import Qae QaJ Qat.
Import QT QcM QbO Qab QJ QaJ QN Qae.
Import Qbm QbE.
Import QaJ.
Import Qae.
Import Qae.
Import QN QT.
Import QJ.
Import Qag.
Import Qae.
Import QT QN.
Import Qae QN QT.
Import Qab.
Import Qat QaJ.
Import Qag.
Import QN QT QJ Qae.
Import QY Qab Qag Qat.
Import QY.
Import QbO QcM QhJ.
Import QN QT.
Import QJ Qag.
Import Qbz Qa6.
Import QY.
Import Qae.
Import Qbm.
Import Qan.
Import QaB.
Import QbY.
Import QcM.
Import Qab Qaz Qat.
Import QhJ.
Import QbO QbE.
Import Qc1.
Import QaJ.
Import QaH.
Import QY.
Import Qbm Qab QaJ Qat Qae QbE.
Import Qan.
Import Qat.
Import QaB.
Import Qaz.
Import QaJ Qag.
Import QN.
Import QJ.
Import QJ QN.
Import QY.
Import QN QT.
Import QN QJ.
Import QN QT QJ.
Import Qab.
Import QaJ.
Import QaJ.
Import QJ.
Import QN QT QJ.
Import QN QJ QY Qae.
Import QT.
Import QJ.
Import Qab.
Import QN.
Import QbO.
Import QaJ Qae.
Import Qab QN QT QJ QaH.
Import QaH QJ QN.
Import QaH QN QT QJ.
Import Qan.
Import Qag.
Import Qae.
Import QaH QT QN Qab QJ QaB.
Import QaH Qaz.
Import QN QT QJ Qag Qbz.
Import Qa6.
Import QY Qae.
Import Qbm.
Import Qan.
Import QbY.
Import QbO.
Import QbO.
Import Qat Qae.
Import QaJ.
Import QbO.
Import QbO.
Import Qc1.
Import Qat QbE.
Import QaH.
Import QN QT QJ QaH.
Import QN QJ QaH.
Import QY.
Import QN QT QJ Qag.
Import QY Qae.
Import Qbm.
Import Qan.
Import Qab.
Import Qat.
Import QbO.
Import QbO.
Import QbO.
Import QN QT QJ Qag.
Import Qa6.
Import Qan.
Import QN QT QJ QaH.
Import QaH Qag QJ QN QT Qae.
Import QY.
Import Qat QaJ.
Import QY.
Import QaJ.
Import Qab QY Qag QJ QN QT.
Import Qae QfA.
Import Qag QJ QN QT.
Import QY.
Import QaH QJ.
Import QY.
Import Qbz.
Import QaB QY.
Import Qae.
Import Qag QN QY QJ.
Import QaJ Qat Qae Qab QJ QN QT.
Import Qab.
Import QN QT Qag.
Import QaJ QfA Qae QY Qab QJ QN QT QaH Qag.
Import Qan Qaz.
Import QJ QY.
Import QN QT.
Import Qat Qae QbO QbE Qbm QJ QY Qab QT QN Qag.
Import QaJ.
Import QfA.
Import Qag Qab.
Import QaB.
Import Qag.
Import QJ QT QN.
Import QY Qag.
Import Qag.
Import Qag.
Import Qat.
Import Qae.
Import Qat QaB Qae QJ QN QT.
Import QN QT Qae Qab QJ Qat QaB.
Import QaJ.
Import Qat Qae.
Import QbE.
Import QT Qag Qan QJ QY QN Qat Qae Qh5.
Import QaJ Qat Qab.
Import QaJ.
Import Qat Qag QN QT QJ Qae QY.
Import QaJ.
Import Qat QaJ Qae QJ QY Qab QN QT.
Import pan_commonProps.
Import Qaz QcM Qan.
Import Qat QbO Qqm Qae.
Import QaJ.
Import QbE QY QN QT QJ.
Import Qbm QbE.
Import QaJ QbE Qae Qat.
Import QbO.
Import Qbm.
Import Qag QJ Qat.
Import Qbm.
Import Qat.
Import QaJ.
Import QaJ.
Import QY Qag.
Import Qag.
Import QfA Qae.
Import QJ.
Import Qag Qab.
Import QN QT QaB Qae QY QJ.
Import Qae.
Import QaB.
Import QJ Qab.
Import QY Qag.
Import Qag.
Import Qbm Qat QaJ Qae QbE.
Import Qan.
Import Qat.
Import Qat.
Import Qae QY QJ QN QT.
Import Qat.
Import Qab.
Import Qag.
Import Qan.
Import QJ QN QT.
Import QY.
Import QN QT QJ QY Qae.
Import Qan.
Import Qat QaB Qae QJ QN QT.
Import QaJ Qab QN QJ.
Import QbE.
Import QY QJ.
Import QN QT QJ.
Import QN QT Qag Qa6 QJ QY Qbz Qae.
Import Qaz Qat.
Import QaB.
Import QJ.
Import QT QN Qab.
Import QY Qae.
Import QaJ Qat QbO.
Import Qat Qae.
Import QT QJ.
Import QN QT QJ QY Qab Qae Qag.
Import QaB.
Import QJ QfA Qae QN QT.
Import Qab Qag.
Import QJ QN Qag.
Import QN.
Import QT.
Import QY Qae.
Import HostMemory.
Import Qae.
Import QT QN.
Import QaB.
Import QN.
Import Qan.
Import QY.
Import QaJ.
Import Qat.
Import QfA.
Import QbE.
Import QaJ Qat.
Import Qc1 Qan QN QJ QY Qae QbE QbO Qbm Qat Qaz Qab.
Import QT.
Import QT QN QJ Qa6 Qc1 Qae QY.
Import QkH Qag.
Import Qan.
Import QT QN QJ QY Qae.
Import Qan.
Import Qag.
Import Qc1 QkH.
Import Qc1.
Import Qc1.
Import QaH Qae.
Import Qag QY.
Import QT QN QJ QY Qae.
Import QJ.
Import QN QJ QY.
Import Qag.
Import Qbm.
Import Qbz QaH Qa6 Qc1.
Import Qag.
Import Qc1 Qag QJ QN QT QY Qae Qan.
Import Qc1.
Import Qag Qc1 QJ QY QN Qae.
Import Qbm QJ QY QN QT Qae.
Import QN QJ QT.
Import Qab QY QJ Qae QN QT Qag.
Import QJ QY Qag.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Qae QJ QY.
Import Qae QJ.
Import Qat.
Import Qab.
Import QT QN QJ QY.
Import Qab Qae.
Import Parameters.
Import QJ.
Import Qab.
Import QaJ.
Import QbE Qab.
Import Qag.
Import QJ Qab QN Qae.
Import QT QN.
Import QJ QY Qab.
Import QaB.
Import Qae.
Import Qag QaB.
Import list rich_list.
Import QJ QN QT.
Import Qan.
Import QT.
Import QY.
Import QT QN QJ Qan QY.
Import QaB QT Qab QJ QY Qae QN.
Import FunctionalExtensionality PropExtensionality.
Import QT QN QJ QaH.
Import Qab.
Import Qaz.
Import QhJ.
Import QN QT QY.
Import QN QT QaB.
Import Qae.
Import QaB QJ.
Import QJ.
Import Qaz.
Import QcM QhJ QbO.
Import Qa6 Qag QJ QT QN QY Qaz Qbz QaJ.
Import Qbm Qaz.
Import QT Qag Qa6 QJ QY QN Qbz Qae.
Import QaJ.
Import QbE Qat Qae Qab.
Import Qc1 Qan QN QJ QY Qae QbE QbO Qbm Qat Qaz Qab.
Import QT.
Import Qh5 QqO.
Import QaB.
Import QXX.
Import Qag Qa6 Qh5.
Import QJ QN QT QY QbY Qae.
Import Qab.
Import Qh5 QaB.
Import QN QT QJ QY Qae QaB.
Import Qan Qae QJ QY QN QT.
Import Qh5 QcM.
Import QT QN QJ QbY QY.
Import Qag.
Import Qae QN QT QJ.
Import QbY.
Import QY Qab.
Import Qh5.
Import QoN.
Import QoN QbY.
Import QoN QbY.
Import Qag Qa6.
Import QaB.
Import QoN QbY.
Import QXX.
Import QT6.
Import QcM Qa6 Qag QJ QN QT Qab QY Qan Qaz.
Import Qag QbY QN QT QJ QY.
Import QaB.
Import QXX.
Import Qat Qbm Qab.
Import QcM QXX QqO QJc QuY.
Import QJc QuY.
Import Qaz.
Import QT6 QJc QoN.
Import QoN QT6 QqO QJ QN QT QY Qaz Qae Qan QbY.
Import Qat.
Import List.
Import QoN Qat Qae QJ QY QbY Qab Qh5.
Import QJc Qaz QN QT.
Import Qat QbE QbO Qbm Qaz Qab QN QT QJ Qae.
Import QaB.
Import QbO QbE Qat QaJ Qbm Qae QhJ QcM QT QJ.
Import QbO Qat Qaz QaJ.
Import QaJ.
Import QT6.
Import QJ QY Qan QN QT Qae.
Import QbY.
Import Qag.
Import Qa6 Qag QY.
Import QT6.
Import QaB Qag QH7 Qan Qa6 QJ QY Qbz Qae.
Import QbY.
Import QN QT QJ QY QbY.
Import QoN Qh5 Qab QY Qae QaB.
Import Qbz.
Import QT QN QJ Qan Qae QY.
Import Qag.
Import Qa6 Qbz Qag.
Import QaB QT QJ Qab QN Qae.
Import Qa6 QY Qag.
Import QT6.
Import Qae QbY.
Import Qag.
Import QbY.
Import QaB.
Import QbY.
Import QN QT QJ Qa6.
Import Qae.
Import Qag.
Import QY QaB.
Import QN QT QJ.
Import QaB QbY QY Qan QT QN.
Import QaB.
Import QT QN Qae QaB.
Import QJ Qag.
Import QkH.
Import Qc1.
Import Qa6 QY QJ QT QN.
Import Qan Qae.
Import Qag Qbz Qc1 QkH Qa6.
Import QH7.
Import QcII.
Import QbO QcM QaJ.
Import QaJ.
Import QaJ.
Import QaJ.
Import Qab.
Import QaH QaB Qab QY QN QT QJ.
Import QfA.
Import QT6 Qat.
Import QJ.
Import QoN.
Import QcIK.
Import Qc1.
Import Qqm.
Import QbO.
Import QcIL QcIM QcIK.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma YhrD(first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws(s:state 64 HostMemory.HostMemory):YgP first bo arr pl rows n bs ws s ->YkX s bs bo ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->forall owner,Yn s owner ->Yhr7 s owner bo(YE bs)(w2n bo-w2n(YE bs)).
Proof.
intros(Ms& [O C] &Ptr&RowsR)Env K88 KBo owner H.
destruct(C ws eq_refl)as((BsG&_) &_&Ix&_).
destruct Ix as(h&log&buf&items&r&Hh&_&_&_&_&_&Bl&Gr&ND&Bounds&_).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
pose proof(Env owner items Bl(fun q In=>proj1(proj1 Gr q In)))as Apart.
destruct(Ybv s bs _ _ YaL Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(pre&r0&post& -> &Slot&Width&Stride).
assert(In0:List.In r0(pre++r0::post))by(apply List.in_or_app;right;left;reflexivity).
destruct(proj1(Y8M _ _ _ _ Gr)r0 In0)as(Ready&Sep).
assert(OwnBs:YDn bs pl rows n log bo arr buf bs 80)by(unfold YDn,YbE;tauto).
assert(OwnBo:YDn bs pl rows n log bo arr buf bo 72)by(unfold YDn,YbE,journal_output_regions,YLt;tauto).
destruct(Bounds _ _ OwnBs)as(Lo&_&Hi);destruct(Bounds _ _ OwnBo)as(BLo&_&_).
exists bs,r0;split;[exact BsG|split;[exact Slot|split;[exact Lo|split;[exact Hi|split;[exact BLo|split;[exact Ready|split;[exact Stride|split]]]]]]].
- exact(proj1(YfV _ _)Sep bo 72 OwnBo).
- split;[exact K88|split;[lia|split;[lia|]]].
exact(proj1(YfV _ r0)(Apart r0 In0)_ _(conj eq_refl eq_refl)).
Qed.
  Lemma YhrE(before sys:state 64 HostMemory.HostMemory)(x:word 64):panSem.code before=Yi ->reached YpB before body sys ->YgPf before x ->w2n YG<=w2n x/\ (forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->w2n nib+64<=w2n x) /\ (forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x).
Proof.
intros CodeB Rs(Sp&_&Nib&Sk&_).
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
split;[exact Sp|split].
- intros q u nib Ru Hn;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
rewrite(proj2(Yaf _ _ CNib _ _ _ _ CodeB(eq_refl:keeps_key YaF YsS YpB=true)Rq))in Hn.
exact(Nib nib Hn).
- intros q u buf Ru Hb;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
change(FLOOKUP(globals u)sk_key=Some(ValWord buf))in Hb.
rewrite(proj2(Yaf _ _ CSk _ _ _ _ CodeB(eq_refl:keeps_key sk_key YdE YpB=true)Rq))in Hb.
pose proof(Sk buf Hb);lia.
Qed.
      End QcIN.
Module QcIO.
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
Import Qai Qaa QN QT QJ Qaf Qag QU QG QQ Qah QZ Qb8 Qab Qaz QgG QkI QoN QxA QaH QfA QaG QT6 QuJ Qc3y Qc3V.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QKn.
Theorem YhrF input ctxt s0 k b sys fin rv(first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->88<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->YgP first bo arr pl rows n bs ws sys ->YkX sys bs bo ->memory sys x=memory first x ->w2n(YE bs)+52<=w2n x -> (forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,Yf6 pl bo a ->memory t a=memory s a) ->YNZ sys fin rv bs pl rows n bo arr ws ->YNk start sys lower(bo+n2w 24)%w ->YNk start sys lower x -> (exists ready last,reached body sys Yml ready/\evaluate(Yml,ready)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ memory ready(bo+n2w 24)%w=memory sys(bo+n2w 24)%w/\memory ready x=memory sys x) ->YgP first bo arr pl rows n bs ws fin/\YkX fin bs bo/\memory fin x=memory first x.
Proof.
intros D start Pr Sv Rb Pl Sys Run Tfin BoLo KeyBo BoTop XBo WsBs G Gap W XKey Keep Inc CB24 CBx(ready&last&R&Tail&Frame&Clock&Prefix&PreX).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof G as(Ms& [O C] &Ptr&Rows).
destruct(YhVM input ctxt s0 k b sys fin rv lower bs pl rows n bo arr ws D Rb Pl Sys Run Tfin Pr Sv WsBs Keep Inc(C ws eq_refl))as(Cz&Count&RowsF0&IKeep).
pose proof(YhS7 start sys lower _(YN _ _(proj1 M)_ _ Sys)CB24(fun u v Ru Ev=>proj1(IKeep u v Ru Ev)24 ltac:(lia)))as L24.
pose proof(YhS7 start sys lower _(YN _ _(proj1 M)_ _ Sys)CBx(fun u v Ru Ev=>proj2(IKeep u v Ru Ev)x XKey XBo))as Lx.
assert(Bo:FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo)).
{ destruct O as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_);exact N. }
assert(BoArr88:w2n bo+88<=w2n arr)by(destruct O as(h1&buf1&bs1&tab1&_&_&_&BA&_);exact BA).
pose proof(YN _ _(proj1 M)_ _ Sys)as Code.
assert(Name:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")Yoq body=true)R));exact Bo).
assert(Tl:lower<=clock last)by lia.
pose proof(YhQo input ctxt s0 k sys ready last lower bo(bo+n2w 24)%w rv D Pr Sv Sys R Tail Tl Name ltac:(rewrite Yq by(pose proof(w2n_lt arr);change(dimword 64)with 18446744073709551616 in*;lia);lia)L24)as K24.
pose proof(YhQo input ctxt s0 k sys ready last lower bo x rv D Pr Sv Sys R Tail Tl Name ltac:(lia)Lx)as Kx.
assert(F24:memory fin(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
{ change(memory(Yj fin)(bo+n2w 24)%w=memory sys(bo+n2w 24)%w);rewrite Frame;change(memory last(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
rewrite K24;exact Prefix. }
assert(Fx:memory fin x=memory sys x).
{ change(memory(Yj fin)x=memory sys x);rewrite Frame;change(memory last x=memory sys x).
rewrite Kx;exact PreX. }
destruct(Yewu sys fin bs bo arr KeyBo BoTop(fun _=>RowsF0)Gap Rows)as(GapF&RowsF).
split;[|split;[exact GapF|rewrite Fx;exact W]].
split;[exact(YI _ _ _ _ Run Ms)|split;[split|split]].
- exact(YPv fin bo arr pl rows n bs ws _ Cz(eq_trans Count(YeeM sys bo arr _ O))).
- intros c ->;exact Cz.
- unfold Yl;rewrite F24;exact Ptr.
- exact RowsF.
Qed.
End QcIO.
Module QcIP.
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
Import QT Qag QU Qcb Qan QaI QQ Qac QJ QY QN Qau Qak Qh5.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaH QaG QY Qab Qak Qac QaI QU Qan Qaz Qbz QaB Qgr QmN Qb8 QbY Qd5 Qa6 Qcd Qau QdK Qe8 Qcb QfA Q2g Qh5 QqO QXX QUX QoN QQG QIu QcGt QT6 QkP Qqw QTd QcH4 QxA QJc QuY QGz QcIC Q2h QcID Q9n QH7 QcII QMn QSa QcIK QcIL QcIM QcIN Qc3y.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QKn QcIO.
Definition YhrG(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(sys fin:state 64 HostMemory.HostMemory)(rv:panSem.v 64):Prop:= (forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,Yf6 pl bo a ->memory t a=memory s a) /\ YNZ sys fin rv bs pl rows n bo arr ws/\ YNk start sys lower(bo+n2w 24)%w/\ YNk start sys lower x.
Definition YhrH(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(first u:state 64 HostMemory.HostMemory)args:Prop:=forall ls rv z,let sys:=set_locals ls(dec_clock u)in Yvc args u sys ->reached QG.entry_call start body sys ->YgP first bo arr pl rows n bs ws sys ->YkX sys bs bo ->memory sys x=memory first x ->evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->YhrG start lower bo arr pl rows n bs ws x sys z rv.
  Theorem Y6I input ctxt s0 k b(u v first:state 64 HostMemory.HostMemory)args lower bo arr pl rows n bs ws(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->88<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->reached QG.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->panSem.code u=Yi ->evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->lower<=clock v ->YhrH start lower bo arr pl rows n bs ws x first u args ->forall before:state 64 HostMemory.HostMemory,panSem.code before=Yi ->reached YpB before(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->YgPf before x ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n(YE bs)+52<=w2n x ->YgP first bo arr pl rows n bs ws u/\YkX u bs bo/\memory u x=memory first x ->YgP first bo arr pl rows n bs ws v/\YkX v bs bo/\memory v x=memory first x.
Proof.
intros D start U P Rb Pl BoLo KeyBo BoTop XBo WsBs Ru Code Run Tv CW before CodeB RuB Loc K88 KBo KX(G&Gap&Wx).
destruct(Y1P u v args Code Run)as(ls&rv&z&Body& -> &Rs&Ent).
assert(Tz:lower<=clock z)by exact Tv.
assert(E1:Yj(set_locals ls(dec_clock u))=Yj u)by reflexivity.
pose proof(YewL first bo arr pl rows n bs ws u _ E1 G)as Gs.
assert(Gaps:YkX(set_locals ls(dec_clock u))bs bo)by(change(YkX(Yj(set_locals ls(dec_clock u)))bs bo);rewrite E1;exact Gap).
assert(Ws:memory(set_locals ls(dec_clock u))x=memory first x)by(change(memory(Yj(set_locals ls(dec_clock u)))x=memory first x);rewrite E1;exact Wx).
destruct(CW ls rv z Ent(reached_trans _ _ _ _ _ _ Ru Rs)Gs Gaps Ws Body Tz)as(Keep&Inc&CB24&CBx).
destruct(YhrE before _ x CodeB(reached_trans _ _ _ _ _ _ RuB Rs)Loc)as(XSp&XNib&XBuf).
assert(Bo:FLOOKUP(globals(set_locals ls(dec_clock u)))(strlit "bo")=Some(ValWord bo)).
{ pose proof Gs as(_& [O _] &_);destruct O as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_);exact N. }
pose proof(Yhr9 _ lower bo _ _(YhrD first bo arr pl rows n bs ws _ Gs Gaps K88 ltac:(lia)))as Own.
assert(XGap:YD(YE bs)(w2n bo-w2n(YE bs))x)by(unfold YD;lia).
pose proof(YhrC input ctxt s0 k _ z lower bo 24 rv _ _ x D(reached_trans _ _ _ _ _ _ Ru Rs)U P Tz Body Bo ltac:(lia)Own XGap ltac:(lia)XBo XSp XNib XBuf)as Dec.
destruct(YhrF input ctxt s0 k b(set_locals ls(dec_clock u))z rv first lower bo arr pl rows n bs ws x D U P Rb Pl(reached_trans _ _ _ _ _ _ Ru Rs)Body Tz BoLo KeyBo BoTop XBo WsBs Gs Gaps Ws KX Keep Inc CB24 CBx Dec)as(Gz&Gapz&Wz).
assert(E2:Yj(set_locals(locals u)z)=Yj z)by reflexivity.
split;[exact(YewL first bo arr pl rows n bs ws z _ E2 Gz)|split].
- change(YkX(Yj(set_locals(locals u)z))bs bo);rewrite E2;exact Gapz.
- change(memory(Yj(set_locals(locals u)z))x=memory first x);rewrite E2;exact Wz.
Qed.
  Definition YhrI(eligible:word 64->Prop)(start:state 64 HostMemory.HostMemory)(lower:N):=forall b bo arr pl rows n bs ws,reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->YbR b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->eligible ws ->let guard:=YgP b bo arr pl rows n bs ws in let inv:=YlW bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->YhrH start lower bo arr pl rows n bs ws(be+n2w 32)%w b b Yk2/\ forall h hargs,reached YlK b Yja h ->Ygk=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->YhrH start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\ (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->YkX u bs bo ->(guard v/\YkX v bs bo) /\ forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\ (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter/\iteration_descriptor_ceiling iter).
Theorem YhrJ input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhrI eligible start(lower+1) ->YhkM start(lower+1).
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
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,ws,bo;split;[exact Wc|split;[lia|exact JB]].
Qed.
End QcIP.
Module QkV.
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
Import QT QU Qcb Qan QJ QN Qak Qh5.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai QJ QT QN QaH Qab Qak QU Qan Qgr QmN Qb8 QbY Qd5 QdK Qe8 Qcb QfA Q2g Qh5 QqO QXX QoN QQG QcGt QT6 Qqw QJc QuY QcII QcIK QcIL QcIM QcIN Qc3y.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QKn QcIO QcIP QcD6.
Definition Yhq(start:state 64 HostMemory.HostMemory)(lower:N):=forall b bo arr pl rows n bs ws,reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->YbR b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->w2n YG<=w2n ws ->let guard:=YgP b bo arr pl rows n bs ws in let inv:=YlW bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->forall h hargs,reached YlK b Yja h ->Ygk=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->YhrH start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\ (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->YkX u bs bo ->(guard v/\YkX v bs bo) /\ forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\ (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter/\iteration_descriptor_ceiling iter).
Import QbYN QcCt.
Theorem YhrK input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhq start(lower+1) ->YhkM start(lower+1).
Proof.
intros D start U P Res.
refine(YhrJ input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhS9 input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPg Yk2 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhgv input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhgc Yk2 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QkV.
Module QcIQ.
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
Import QaB QbYN QcD6 QcCt Qc3z Qd5 QcID Qb8 Q9n QbY QT Qag QdK Qaw Q2h QH7 QGz QJc QqO QuY Qan QIu QcIG QcIH Qah QaI QxA Qe8 Qa6 Qcd QUX QcII QQ QMn QoN Qac Qai Qaf QJ Qqw QXX Qa5 QY QN QG Qaz Qbz QcIC QcIP QkV QT6 Qak QTd Qh5 QkP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YhrL(start:state 64 HostMemory.HostMemory)lower:=forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc ->Yhqw start sc lower.
Theorem YhrM input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhrI eligible start(lower+1) ->YhrL start(lower+1).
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
exact(Yhqz input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem YhrN input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhq start(lower+1) ->YhrL start(lower+1).
Proof.
intros D start U P Res.
refine(YhrM input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhS9 input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPg Yk2 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhgv input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhgc Yk2 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QcIQ.
Module QcIR.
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
Import QZ QT QgH QFX Qaa QbQ Qap QaMd QaG QdJ QadT QdE QQ QdI Qct QJ QaU Qab Qaj QvI QN QA9.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Parameters.
Theorem YhrO {F}(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:let Live:=fun u=>Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first a b in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Live s -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yb6d r ->clock t<=clock z ->Live z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros Live M Fr Low Gap Init Pro Run.
destruct(YcMK _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Visit&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run in Time.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(Pre:exists u,Live u/\Yx before=Yx u/\memaddrs t=memaddrs u/\be t=be u).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)];rewrite Body in Time;destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
- exists z;refine(conj(Pro en z _ Visit Entry Body Logic.I Time)(conj Eq _)).
rewrite Dt,Bt,Dz,Bz;split;[symmetry;exact(f_equal(@memaddrs _ _)Entry)|symmetry;exact(f_equal(@be _ _)Entry)].
- destruct(Yiv handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(YgQ z st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst(Pro en z _ Visit Entry Body eq_refl Time))as((V&R&B&P) &L).
exists u;split.
+exact(conj(YYP st u ev rec err rv Mst B V Fr R Gap P Loc Hand) (YdC4 st u ev rec err rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mst L B V Fr R Low Gap Loc Hand)).
+split;[exact(f_equal(@Yx F)Res)|].
destruct(evaluate_invariants _ _ _ _ Hand)as(Du&_&Bu&_).
assert(Ds:memaddrs st=memaddrs z)by exact(f_equal(@memaddrs _ _)Hst).
assert(Bs:be st=be z)by exact(f_equal(@be _ _)Hst).
rewrite Dt,Bt,Du,Bu,Ds,Bs,Dz,Bz.
split;[symmetry;exact(f_equal(@memaddrs _ _)Entry)|symmetry;exact(f_equal(@be _ _)Entry)]. }
destruct Pre as(u& (Stack&L) &Data&Dom&Byte).
pose proof(YiU u before ev rec Data Stack)as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YLE _ _ _ _ R Tail)as(Gl&Keep).
assert(W:forall i,i<=232 ->Yl last ev i=Yl before ev i).
{ intros i Small;unfold Yl;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- apply(YiU last t ev rec End).
split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
- injection End as Mt Gt;injection Data as Mu Gu.
apply(YAQ u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);try assumption.
+intros;now rewrite Gt,Gl,Gu.
+intros addr H;rewrite Mt,<-Mu;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;subst addr;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros i I;unfold Yl;rewrite Mt,<-Mu;apply W;lia.
Qed.
End QcIR.
Module QcIS.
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
Import QG QJ QT QN QQ Qap QaH Qab Qa3 FrameIterationWork.
Import Qaj Qac QfF QaX Qas QdE QdI QvI.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qaq QaV QbBq QbCI QUd.
Section Step.
Context {F:Type} (p:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Local Abbreviation Live:=(fun u:state 64 F=>Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
Definition YhrP f:=forall site args x body ls rt r y,YJ site f args ->reached prologue p site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Live x ->Live y.
Theorem YhrQ z outcome:mapped p ->Live p ->evaluate(prologue,p)=(outcome,z) ->Yb6d outcome ->lower<=clock z ->YhrP(strlit "move_ether") ->YhrP(strlit "emit_transfer_log") ->YhrP(strlit "run_precompile") ->Live z.
Proof.
intros M Init Run Exit Time Move Emit Pre.
set(Inv:=fun u:state 64 F=>exists w,Live w/\Yx u=Yx w/\memaddrs w=memaddrs p/\be w=be p).
assert(Get:forall u,memaddrs u=memaddrs p ->be u=be p ->Inv u ->Live u).
{ intros u Dom Byte(w&L&E&D&B).
exact(YdC3 w u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E(eq_trans Dom(eq_sym D))(eq_trans Byte(eq_sym B))L). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Get z D B).
apply(YfEo p z Inv lower outcome(proj1 M)Run Exit Time).
- intros u t E(w&L&A&Rest);exists w;exact(conj L(conj(eq_trans E A)Rest)).
- exists p;auto.
- intros site f args x body ls rt r y Wr Here At En Call Good Low Old.
assert(Dx:memaddrs x=memaddrs p)by exact(eq_trans(proj2(path_mapped _ _ _ _ M At))(eq_sym(proj2 M))).
pose proof(reached_byte_order _ _ _ _ At)as Bx.
destruct(evaluate_invariants _ _ _ _ Call)as(Dy&_&By&_).
exists y;refine(conj _(conj eq_refl(conj(eq_trans Dy Dx)(eq_trans By Bx)))).
pose proof(Get x Dx Bx Old)as L.
destruct(Y5T f Wr)as[->|[->| ->]].
+exact(Move site args x body ls rt r y Here At En Call Good Low L).
+exact(Pre site args x body ls rt r y Here At En Call Good Low L).
+exact(Emit site args x body ls rt r y Here At En Call Good Low L).
Qed.
End Step.
End QcIS.
Module QcIT.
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
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIT.
Module QcIU.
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
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIU.
Module QcIV.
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
Import QCi QbX5 QZ QT QQ QJ QN Qac Qas QbfE Qap Qab QG QaG QDs QbXb Qil Qa4 Qby Qaa QdE Qct Qbh QoB QbYe QbQ Qes.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhrR input ctxt s0 k(x y:S)child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->scratchStart<=w2n floor ->Yhy x child floor ->Ygl x child rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ygl y child rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D start M Reach Fr Lo Fresh((Ev&Cur& (w&Empty) &base&sp&cap&fp&top0&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest) &R& (oldhp&Access) &Link)Run.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgNP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 Fr)as Bottom.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall addr,w2n addr+8<=w2n hp \/w2n child<=w2n addr ->memory y addr=memory x addr).
{ intros addr Zone.
refine(YgQM input ctxt s0 k x y child hp rv addr D M Reach Fr Ev Ptr Lim ltac:(lia)_ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Capacity).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Capacity))_)).
change(w2n hp<=scratchStart)in Lim.
specialize(Off 88 ltac:(lia)).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia. }
assert(Fields:forall i,i<=232 ->Yl y child i=Yl x child i).
{ intros i H;unfold Yl;apply Keep;rewrite Off by lia;lia. }
split.
- unfold YF in Ev;unfold Ya9,YF,empty_word,Yhs.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top0;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(YbU _ _(YbM key 10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run);assumption end.
- destruct(YdBp x y _ _ _ _ _ _ _ _ _ _ _ _ child oldhp a b hp R Ptr Access Link Dom Byte(fun addr Bound0 _=>Keep addr(or_introl Bound0)) (fun i I=>Fields i ltac:(lia)))as(A&L).
split;[|split;[exists hp;exact A|exact L]].
refine(YXQ x y _ _ _ _ _ _ _ _ _ _ _ _ hp top R Ptr Stop Align Span _ _ Dom Byte(fun addr H=>Keep addr(or_introl H))).
+exact(YbU _ _(YbM(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
+exact(YbU _ _(YbM(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
Qed.
End QcIV.
Module QcIW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbq QT Qc6 QQ QD5 QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import QbIa QJ.
Import ListNotations.
Import Qeh Qag Qcf.
Definition YhrS:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"u256_lt";"acct_copy";"u256_sub";"jset";"set_account";"u256_is_zero";"acct_is_empty";"htab_item";"htab_del";"jdel";"destroy_storage";"destroy_account";"modify_state_commit";"u256_add"].
Definition YhrT:=Eval vm_compute in fold_left YrI YhrS storage_seed.
Lemma YgSh:arena_check YhrT(Yh guestFn_move_ether)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhrU {F}(s t:state 64 F)sp v:mapped s ->Ym8 sp(globals s) ->evaluate(Yh guestFn_move_ether,s)=(Some(panSem.Return v),t) ->Ym8 sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)YhrS storage_seed(Yfg8 sp))as Env.
exact(Yqo _(YXT sp)_ Env _ YgSh s t _ M Sp Run Logic.I).
Qed.
Definition YhrV:=List.map strlit["ev";"cur_cont";"frame_mem_ptr";"evm_empty"].
Definition move_names:=Eval vm_compute in Ydz(call_closure 5000[](Qeh.callees(Yh guestFn_move_ether))).
Lemma YhrW:forallb(fun key=>forallb(entry_ok key move_names)(functions guestAst) &&keeps_key key move_names(Yh guestFn_move_ether))YhrV=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhrX {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_move_ether,s)=(r,t) ->forall key,List.In key YhrV ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)YhrW key K)as H;apply andb_true_iff in H as(A&B).
exact(Yao key move_names A(Yh guestFn_move_ether,s)C B r t Run).
Qed.
End QcIW.
Module QcIX.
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
Import QZ QT QQ QJ QN Qac Qas Qap QaV QdI Qab Qaq QG QaG QDs Qil Qby Qaa QbfG QjF QiK QcK QdF Qca Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcIW Qct Qes QbQ.
Theorem YhrY {F}(en x t:state 64 F)ev rec site args body ls rt r:mapped en ->YH ev ->w2n rec+104<=w2n ev -> (forall cell,w2n rec<=w2n cell ->YxS en cell) ->reached prologue en site x ->YJ site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Ya9 x ev rec ->Ya9 t ev rec.
Proof.
intros M Fr Gap Cells At Here Enter Run Flow(Ev&R& (w&E) &base&sp&cap&fp&top&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x t(strlit "move_ether")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Fn:body=Yh guestFn_move_ether)by(rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)Enter);reflexivity).
subst body.
pose proof(YhrX(set_locals ls(dec_clock x))t _(proj1 Mx)Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Fields:forall i,i<=232 ->Yl t ev i=Yl x ev i).
{ intros i H;unfold Yl;refine(Cells _ _ site x args _ ls rt At Here Enter _ t Run Flow).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Ev;unfold Ya9,YF,empty_word,Yhs.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
4:exact(YhrU(set_locals ls(dec_clock x))t top rv Mx Top Run).
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End QcIX.
Module QcIY.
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
Import QCi QbX5 QZ QT QQ QJ QN Qac Qas QbfE Qap QdI Qab Qaq QG QDs Qil Qby Qaa QbfG QjF QiK QcK QdF Qca QcIV QdE QcIS Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcIX QaJ QjU Qb2 Qbv Qau Qfu.
Section Move.
Context {F:Type} (en:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition YhrZ:=forall site args x ls rt rv y,YJ site(strlit "move_ether")args ->reached prologue en site x ->QJ.entry_call x(strlit "move_ether")args(Yh guestFn_move_ether)ls rt ->evaluate(Yh guestFn_move_ether,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->lower<=clock y ->Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yak y bs pl rows n bo arr tx log builder msg fence first/\ (forall i,i=152 \/i=160 ->Yl y msg i=Yl x msg i) /\ forall base len addr,(YV a base len \/YV b base len) ->YD base len addr ->memory y addr=memory x addr.
Theorem Yhra:mapped en ->YH ev ->w2n rec+104<=w2n ev -> (forall cell,w2n rec<=w2n cell ->YxS en cell) ->YhrZ ->YhrP en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "move_ether").
Proof.
intros M Fr Gap Cells Regions site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x y(strlit "move_ether")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Fn:body=Yh guestFn_move_ether)by(rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)Enter);reflexivity).
subst body.
destruct(Regions site args x ls rt rv y Here At Enter Run Time Live)as(Tables&Handles&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Live as(Stack&_& (floor&Pa&Pb&Wa&Wb&Ra&Rb&Apart) &Links).
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(C:forall i,i=168 \/i=176 ->load_table(memory y)ev i=load_table(memory x)ev i).
{ intros i H;unfold load_table;f_equal;refine(Cells _ _ site x args _ ls rt At Here Enter _ y Run Flow).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(H:forall i,i=152 \/i=160 ->load_table(memory y)msg i=load_table(memory x)msg i).
{ intros i I;unfold load_table;f_equal;exact(Handles i I). }
split;[exact(YhrY en x y ev rec site args _ ls rt _ M Fr Gap Cells At Here Enter Run Flow Stack)|].
refine(conj Tables(conj _ _)).
- exists floor;unfold YfF;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+exact(Yfc x y floor a Ra Dom Byte(fun p n c S=>Keep p n c(or_introl S))).
+exact(Yfc x y floor b Rb Dom Byte(fun p n c S=>Keep p n c(or_intror S))).
- unfold Ybi;rewrite !C,!H by auto;exact Links.
Qed.
End Move.
End QcIY.
Module QcIZ.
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
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIZ.
Module QcIa.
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
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIa.
Module QcIb.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QaJ QN Qau Qat Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import QaT QblA QjU QcF Qbv Qap QZ.
Import List.
Import ListNotations.
Lemma Yhrb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s floor child a b ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 -> (forall hp,Yn s hp ->Ygt9 s t bs tx msg hp owns) ->forall base len addr,(YV a base len \/YV b base len) ->YD base len addr ->memory t addr=memory s addr.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)C Ac St.
intros Cells.
pose proof(proj2(Cells hp H)old fresh warm Block Tx Warm Group)as Keep.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold Yl in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yo a=Yo ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yo b=Yo ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(Yba s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Yba s floor hp b storage(proj1 Rb)Bready Pb)).
rewrite Aeq,Beq;intros base len addr[Seg|Seg]Word.
- exact(Keep account base len addr Ia Seg Word).
- exact(Keep storage base len addr Ib Seg Word).
Qed.
End QcIb.
Module QcIc.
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
Import QiZ QmR QT QBG QwL Qca Qaw Qav Qwg Qah QaI QaV QQX QQ Qai Qcc Qf7 QXv Qaf Qaq QJ QN QG Qmo Qae Qar Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Yhrc(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile") |_=>false end.
Example pre_watch_checks:forallb(YaD Yhrc Ynx)(functions guestAst)=true/\ forallb(YaD Yhrc Ykd)(functions guestAst)=true/\ excludes_site Yhrc Ykd YgO=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma Yhrd:YrL(Yh guestFn_run_precompile).
Proof. unfold YrL,YbLi;intros k I;cbn[YKZ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yhre:complete_pairs(Yh guestFn_run_precompile)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhrf input ctxt s0 k lower site x args body ls rt r y hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Yn x hp ->w2n hp<=w2n Yy ->exists top,Yn y top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy.
Proof.
intros D start U P At Here Entry Run Flow Time Ptr Lim.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Y1W x y _ args body ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Entry(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&Stop&Span).
assert(Fn:body=Yh guestFn_run_precompile)by(rewrite(Qca.entry_body x _ _ _ _ _ C Entry);reflexivity).
subst body.
assert(Edge:child_run site x(Yh guestFn_run_precompile)(set_locals ls(dec_clock x))).
{
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Entry. }
destruct pre_watch_checks as(C1&C2&C3).
assert(Ar:YZ x).
{ refine(Yld Yhrc start x site lower C1 C2 eq_refl eq_refl C3 _ _ M(Yaa _ _ _ D)U P _ At _).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(evaluate_clock _ _ _ _ Run)(YBG _ _ _ _ Edge))). }
destruct(YgAD input ctxt s0 k lower _ y _ r D U P(reached_child _ _ _ _ _ _ At Edge)Yhrd Yhre Run Flow Time ltac:(destruct Ar as(h&f&sp&T);exists h,f,sp;exact T))as(h&fp&sp& (Hh&_) &_&_&_&_&_&Ah&_).
rewrite Stop in Hh;injection Hh as<-;exists top;auto.
Qed.
End QcIc.
Module QcId.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QZ Qag Qca Qaa QbQ Qap QaG QVF QaV QlX Qes Qf5 Qct Qaq QJ QN QG.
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
Definition Yhrg:=List.map strlit["add_sat";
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
Definition pre_names(f:mlstring):=existsb(fun g=>pre_eq(explode f)(explode g))Yhrg.
Lemma Yhrh:forallb(fun key=>forallb(entry_ok key pre_names)(functions guestAst) &&keeps_key key pre_names(Yia))pre_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhri {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yia,s)=(r,t) ->forall key,List.In key pre_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)Yhrh key K)as H;apply andb_true_iff in H as(A&B).
exact(Yao key pre_names A(Yia,s)C B r t Run).
Qed.
Local Opaque guestAst Yi evaluate.
Theorem Yhrj input ctxt s0 k site x child rec args b ls rt outcome y:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->code x=Yi ->reached QG.entry_call(set_clock k s0)site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->Ya9 x child rec ->YH child ->evaluate(b,set_locals ls(dec_clock x))=(outcome,y) ->Yah outcome ->Ya9 y child rec.
Proof.
intros D Code At Call Entry(Active&Cur& (w&E) &base&sp&cap&fp&top&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest)Fr Run Flow.
assert(Body:b=Yia).
{ rewrite(Qca.entry_body x _ _ _ _ _ Code Entry);reflexivity. }
subst b.
pose proof(Yhri(set_locals ls(dec_clock x))y outcome Code Run)as Keep.
assert(Fields:forall off,off=8 \/off=16 \/off=232 ->Yl y child off=Yl x child off).
{ intros off Off.
assert(Above:scratchStart<=w2n(child+n2w off)%w).
{ destruct Fr as(Bottom&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YfGc input ctxt s0 k site x args ls rt child(child+n2w off)%w outcome y D At Call Entry Active Fr Above(or_intror(ex_intro _ off(conj(or_intror Off)eq_refl))) (Y5R _ Above)Run Flow). }
unfold YF in Active;unfold Ya9,YF,empty_word,Yhs.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End QcId.
Module QcIe.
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
Import QaD Qas QjU Qb2 Qca Qaa Qap Qah QaV QcIS QdE QQ Qai Qf5 QdI Qaf Qaq QJ Qbv QY QcIb QblA QN Qau Qat QG QcIc QbP0 QcId Qae Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Pre.
Context(en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition Yhrk:=forall site args x ls rt r y hp,YJ site(strlit "run_precompile")args ->reached prologue en site x ->QJ.entry_call x(strlit "run_precompile")args Yia ls rt ->evaluate(Yia,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yn x hp ->Ygt9 x y bs tx msg hp(YS bs pl rows n bo arr tx log builder fence first).
Theorem Yhrl input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->YH ev ->Yhrk ->YhrP en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "run_precompile").
Proof.
intros D start U P Reach Fr Cells site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(reached_trans _ _ _ _ _ _ Reach At)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Rx)as Cx.
assert(Fn:body=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ Cx Enter);reflexivity).
subst body.
pose proof Live as(Stack&Tables& (floor&Pa&Pb&Wa&Wb&Ra&Rb&Apart) &Links).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(Cells site args x ls rt r y hp Here At Enter Run Flow Time Live Ptr)as Frame.
pose proof(Yhrb x y bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Apart)))))) (proj1 Links)(proj2 Links) (fun h H=>Cells site args x ls rt r y h Here At Enter Run Flow Time Live H))as Keep.
destruct(Yhrf input ctxt s0 k lower site x args _ ls rt r y hp D U P Rx Here Enter Run Flow Time Ptr Lim)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yhri(set_locals ls(dec_clock x))y r Cx Run)as Keys.
assert(C:forall i,i=168 \/i=176 ->load_table(memory y)ev i=load_table(memory x)ev i).
{ intros i H;unfold load_table;f_equal;exact(Yg02 input ctxt s0 k site x ev args _ ls rt r y i D Rx Here Enter(proj1 Stack)Fr H Run Flow). }
assert(H:forall i,i=152 \/i=160 ->load_table(memory y)msg i=load_table(memory x)msg i).
{ intros i I;unfold load_table;f_equal;apply(proj1 Frame);right;right;unfold YD.
destruct Tables as(h&_&_&_&_&_&_&_&_&_&Top&First&_).
pose proof(w2n_lt h);rewrite Yq by lia;lia. }
split;[exact(Yhrj input ctxt s0 k site x ev rec args _ ls rt r y D Cx Rx Here Enter Stack Fr Run Flow)|].
refine(conj(YgtA x y _ _ _ _ _ _ _ _ _ _ _ _ hp top Tables Ptr Stop Align Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte Frame)(conj _ _)).
- exists floor;unfold YfF;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+exact(Yfc x y floor a Ra Dom Byte(fun p n c S=>Keep p n c(or_introl S))).
+exact(Yfc x y floor b Rb Dom Byte(fun p n c S=>Keep p n c(or_intror S))).
- unfold Ybi;rewrite !C,!H by auto;exact Links.
Qed.
End Pre.
End QcIe.
Module QcIf.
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
Import Qas Qap QaX QaH QJ Qab QfF QN QcIe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIf.
Module QcIg.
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
Import Qas Qap QdI QJ QN Qat QG Qae QcIe Qw2 QbfK QcK Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Pre.
Context(en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Theorem Yhrm input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)prologue en ->YH ev ->Yhrk en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D Root Fr site args x ls rt r y hp Here At Enter Run Flow Time(Stack&Tables&_)Ptr.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Tables as(h&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory y addr=memory x addr).
{ intros addr Above Below.
exact(Ygg7 input ctxt s0 k en(set_locals ls(dec_clock x))ev bs hp addr r y D Root Visit(proj1 Stack)Fr Bs Ptr Lim Above Below Run Flow). }
split.
- intros addr[[L E]|[[L E]|[L E]]];apply Keep;lia.
- intros old' fresh' warm' _ _ _ Group row base len addr I Seg[Low End].
destruct(proj1 Group row I)as(Ready&Apart).
pose proof(Ylb bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yerk x hp row bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
destruct Ready as(Base&Width&Wide&Rep).
destruct(YcE x hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Upper).
apply Keep;lia.
Qed.
End Pre.
End QcIg.
Module QcIh.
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
Import Qas Qap QaX QaH QJ Qab QfF QN QcIe QcIg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIh.
Module QcIi.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qab Qae.
Open Scope N_scope.
Import QaR Qae.
Lemma Yhrn {F}(x:state 64 F)bs tx msg fence first owns fence' first' hp:Y7 x bs tx msg fence first owns ->Yn x hp ->w2n tx+72<=w2n fence' ->w2n fence'<=w2n msg ->w2n msg+176<=w2n first' ->w2n first'+88<=w2n hp ->Y7 x bs tx msg fence' first' owns.
Proof.
intros(h&os&fs&ws&H&Al&Max&BsTx&_&_&_&_&Rest)Ptr A B C D.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists hp,os,fs,ws;exact(conj Ptr(conj Al(conj Max(conj BsTx(conj A(conj B(conj C(conj D Rest)))))))).
Qed.
End QcIi.
Module QcIj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QU Q9Z QQ QbF Qac Qaq QJ QN QG Q1B.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import QbN5 QZ Qap Qbr QaG QdI QjF QcK.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qab QT1 Q44.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(YdbC en caller site args msg(proj1 M)At Here(Y0w en ev msg E(Ycr en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydb7 en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(Ydp6 caller _ _ from(Ybj _ _ _ _ Msg)A) |exact(Ydp6 caller _ _ to(Ybj _ _ _ _ Msg)B)].
Qed.
Import QbZn.
End QcIj.
Module QGm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qav Qam Qbs Qeh QjF QdI Qaq QJ QbG QN.
Import extra.
Import Q90 Qad2 QEh QiX.
Open Scope N_scope.
Local Definition move_site(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qeh.callees Yly).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.
Local Example no_move_away_from_transfer_branch:forallb(YaD move_site dispatch_name)(functions guestAst)=true/\ excludes_site move_site dispatch_name Yly=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example prologue_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly)).
Proof. reflexivity. Qed.
Local Definition transfer_guard:exp 64:=Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match Ywq with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:Ywq=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma zero_test_entry {F}(s:state 64 F)body ls rt:code s=Yi ->QJ.entry_call(set_var(strlit "v")YLQ s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->body=Yh guestFn_u256_is_zero/\FLOOKUP ls(strlit "a")=Some YLQ.
Proof.
intros C(vs&Args&Lookup&_).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")YLQ s))[Var Local(strlit "v")]=Some[YLQ]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _;split;reflexivity|discriminate Lookup].
Qed.
Local Lemma Yhro {F}(s caller:state 64 F)site:code s=Yi ->eval s Yd8g=Some YLQ ->reached guarded_transfer s site caller ->move_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_move_away_from_transfer_branch as(Closed&_).
destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb[One;One;One;One])Yd8g(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s Yd8g=Some _|-_=>rewrite V in Eq;injection Eq as<- end.
destruct(Ya3 _ _ _ _ Rest)as[(<- & <-)|(p&u&Edge&Within)];[discriminate Move|].
cbv beta iota delta[guarded_transfer Ywq prologue guestFn_frame_prologue Yh body]in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &_)end.
pose proof(YaR move_site dispatch_name Closed(Yh guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")YLQ s)))site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &Arg)end.
match goal with E:evaluate(Yh guestFn_u256_is_zero,?st)=_|-_=>rewrite(Yd8h st Arg)in E;injection E as<- <- end.
destruct(Ya3 _ _ _ _ Within)as[(<- & <-)|(p' &u' &Branch&Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E;destruct(decide(strlit "z"=strlit "z"))in E;[injection E as<-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;pose proof(YaR move_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.
Theorem Y6f {F}(en caller:state 64 F)site args ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=Word msg ->memaddrs en(msg+n2w 136)%w ->YiP en msg ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag&Field& [->|Value]).
{ exact(Yfuc en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:move_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaR move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya3 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(Y0w en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ybc _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YFh en msg)in*.
destruct(Ya3 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya3 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s Yd8g=Some YLQ).
{ unfold Yd8g;cbn[eval];rewrite(Ybj s(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached(if ?test then _ else _)_ _ _=>destruct test in After end.
+exact(Yhro s caller site Code V After Move).
+pose proof(YaR move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaR move_site dispatch_name Closed Yly at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End QGm.
Module QcIk.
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
Import Qas Qap QaX QaH QJ Qab QfF QN QcIe QcIg QT Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIk.
Module QcIl.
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
Import Qas Qap QaX QaH QJ Qab QfF QN QcIe QcIg QT Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIl.
Module QcIm.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN Qau Qat.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import QaT Qap.
Import List.
Import ListNotations.
Import Qby.
Import QblB QEo QdJ.
Lemma Yhrp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->YKR s t msg ->forall base len addr,(YV a base len \/YV b base len) ->YD base len addr ->memory t addr=memory s addr.
Proof.
intros((hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_) & (floor&Access) &Links)(_&_&_&Keep).
destruct(YWl s hp floor ev msg old fresh warm a b _ Rows Group Access Links)as(-> &_).
destruct(Keep hp Ptr)as(stop&_&_&W).
specialize(W[a;b]Rows(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))).
intros base len addr[Seg|Seg]Word.
- exact(W a(or_introl eq_refl)base len addr Seg Word).
- exact(W b(or_intror(or_introl eq_refl))base len addr Seg Word).
Qed.
End QcIm.
Module QcIn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbZd QT QcK QbN2 QbF Qf2 QbN4 QJ QN Q1B.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import Qby.
End QcIn.
Module QcIo.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QU Q9Z QQ QbF Qac Qaq QJ QN QG Q1B.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import QbN5 QZ Qap Qbr QaG QdI QjF QcK.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qab QT1 Q44.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(YdbC en caller site args msg(proj1 M)At Here(Y0w en ev msg E(Ycr en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydb7 en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(Ydp6 caller _ _ from(Ybj _ _ _ _ Msg)A) |exact(Ydp6 caller _ _ to(Ybj _ _ _ _ Msg)B)].
Qed.
Import QbZn.
Import QcIn Qls.
End QcIo.
Module QcIp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBo Qsi Qcd QvZ Qa6 Qbd QaW Qdf Qag QG Qaf QJ QQ QT Qaz Qbz QaE QeA Qaw Qah QdI Qc5 QmG QZ QfK Qba.
Open Scope N_scope.
Local Opaque evaluate.
Import Qdp Qan.
Import QlS.
Definition Yhrq {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,Ybu en bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\Yl en msg 16=panSem.Word sender/\ Yl en msg 32=panSem.Word recipient/\ (Ycv bs sender \/YgS en bs tx msg fence first sender) /\(Ycv bs recipient \/YgS en bs tx msg fence first recipient) /\ Yaj bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)).
Definition Yhrr {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,Ybu en bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ Yl en msg 16=panSem.Word sender/\Yl en msg 32=panSem.Word recipient/\ (Ycv bs sender \/YgS en bs tx msg fence first sender) /\(Ycv bs recipient \/YgS en bs tx msg fence first recipient).
Theorem Yhrs input ctxt s0 k en msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue en ->Yhrr en msg ->Yhrq en msg.
Proof.
intros D start At(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&recipient&Live&Journal&From&To&Sender&Recipient).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good prologue_requires_initialization At)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Msg&Bound&B&T&_).
destruct(YyF input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(buf&G&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
exists block,pl,rows,n,bo,arr,tx,j,builder,fence,first,sender,recipient.
split;[exact Live|split;[exact Sponge|split;[exact From|split;[exact To|split;[exact Sender|split;[exact Recipient|]]]]]].
split;[split;lia|split;[rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key|]].
split;[lia|split;[exact BeforeTx|split]].
- rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J.
- rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap.
Qed.
End QcIp.
Module QcIq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaD Qio Qbf QZ QT QbMi QbMl Qb0t Qav Qeu QajN QQ Qba Qeh Qf2 Qac QdF QEa Qaf Qaq Qaci QJ Qec Qaj QaJ QN Qau QblB QblE QblD QblC Qaz Qbz QaT Qae QdB Qak Qkg Qa0 QFq.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yu9:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qeh.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaD clear_site in_clear)(functions guestAst)=true/\ reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu9,One)) /\ YeU(strlit "htab_set")=true/\YeU(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Theorem Yhrt {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->reached clear_storage en site caller ->YJ site f args ->storage_clear_summarized_call f=true ->YKR en caller msg.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>YKR en s msg).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Cov;exact(YQ4 en s t msg Cov(YgtB s t msg(f_equal fst Data)(f_equal snd Data)Dom Byte)). }
assert(Seed:P en)by exact(YgtE en en msg eq_refl).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\Yb0 s bs tx/\Yb7 s tx/\ (forall spec,List.In spec tx_rows ->Ygp s tx spec) /\ (forall off,off+8<=72 ->Yl s tx off=Yl en tx off) /\ (forall a,scratchStart<=w2n a ->memory s a=memory en a) /\ (forall a,YD msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(YxO s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yl t tx off=Yl s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yic s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YBQ s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(YdbD clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(YdJ _(@Yb3 F 10)p Good s t r(YN _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@Yb3 F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YSZ en s p(strlit "htab_set")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y2V en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
refine(YQ4 en z t msg(Same s z eq_refl eq_refl eq_refl Live)_).
refine(YgtD z t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)storage_mark_row tab key(n2w 1)ret Tables _(or_introl(conj MemberMark Field)) (path_mapped _ _ _ _ Map Entered)T K V Run).
right;auto.
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yu9 z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YSZ en s p(strlit "sk_make")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym2 en z clear_storage Yu9(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YftC z t bs pl rows n bo arr tx log builder msg fence first ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(YjU z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
exact(YQ4 en z t msg(Same s z eq_refl eq_refl eq_refl Live) (YgtH z t bs pl rows n bo arr tx log builder msg fence first hp hp(YE bs)64 Tables Ptr Stop(N.le_refl _)Buffer(proj2 Order)Domain Byte Writes)).
Qed.
End QcIq.
Module QcIr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QZ QT QU Qaa QQ QqA Qm5 QqV QaJ QN Qau Qat QhP QblB QaT Qae QbE Qa0.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import lemmas.
Local Opaque evaluate Yi.
Theorem Yhru {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec dst ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YKR s t msg.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T Run.
destruct(Ybv s tx _ _ spec Tx Member)as(pre&target&post&Fresh& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(U:List.In target(front++target::tail))by apply in_elt.
pose proof(Ywu s t target hp ret(proj1(proj1 Gr target U))(proj1 M)T Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(conj Domain(conj Byte(conj _ _))).
{ intros i Off;apply Keep;intros(c&k&Hit& [Lo Hi]).
assert(Owner:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
pose proof(proj2(proj1 Gr target U)_ _ c k Owner Hit)as Sep.
unfold YU in Sep;rewrite Yq in Lo,Hi by(pose proof(w2n_lt hp);lia);lia. }
intros h H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact Ptr).
exists hp;split;[exact Stop|split;[apply N.le_refl|]].
intros ws Binding Live r InR b len a Seg Cell.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(Yif s hp hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R.
assert(Ne:Yo target<>Yo r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yo front)(map Yo tail)(Yo target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }
apply Keep;intros(c&k&Hit& [Lo Hi]).
pose proof(proj2 Gr target r U R Ne b len c k Seg Hit)as Sep.
unfold YU in Sep;unfold YD in Cell;lia.
Qed.
End QcIr.
Module QcIs.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QUm QaE QiN QQ QP9 Qac QbO QJ Qec Qb0k QaJ QblB QcIr QblE QblD QaT QdB Qkg Qa0.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem Yhrv {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb0 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->YKR s t msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YZP en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(YebS clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YgtB s t msg(f_equal fst Early)(f_equal snd Early)Domain Byte).
- assert(Frame:Yy8 s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbE;right;right;right;left;right;split;reflexivity. }
destruct(YV2 s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yl z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
refine(YQ4 s z t msg _(YQ4 z last t msg _(YgtE last t msg Exit))).
+exact(YgtH s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia))).
+exact(Yhru z last bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab value Tables Member Slot(path_mapped _ _ _ _ Map Seen)T Eval).
Qed.
End QcIs.
Module QcIt.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbYb QbZf QZ QT QbMl QaE QQ Qba QEa Qec Qab Qaj QaJ Qaz QbMq Qbz QaT QdB Qkg Qa0 QFq QbZg.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Import QblB QblD QcIq QcIs.
Theorem Yhrw {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->YKR en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(YftY en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YgtB en t msg(f_equal fst Early)(f_equal snd Early)Domain Byte).
- destruct(YSZ en caller(YJx)(strlit "jdel")Y6F bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yl z tx 32=Yl en tx 32).
{ change(Yl(Yj z)tx 32=Yl en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym2 en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(YQ4 en caller t msg _(YQ4 caller z t msg(YgtE caller z msg Entry) (YQ4 z last t msg _(YgtE last t msg Exit)))).
+exact(Yhrt en caller YJx(strlit "jdel")Y6F bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(Yhrv en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval).
Qed.
End QcIt.
Module QcIu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZi QfZ Qbfd QbZ QDl QT QbLy QU QaE QQ Qba Qac QEa Qec Qab Qaj Qfc QbMs QbMr QaJ QN Qaz Qbz QaT QdB Qkg Qa0 QFq.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Import QlS QblF QblB QblD QcIt.
Theorem Yhrx {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya en(strlit "addr")ca ->YgS en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec) /\ Ycb en t bs tx msg fence first/\ YKR en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec) /\ Ycb en st bs tx msg fence first/\ YKR en st msg).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Warm);split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(Yrx u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
exact(YQ4 en u v msg Warm(YgtB u v msg(f_equal fst Data)(f_equal snd Data)Dom Byte)). }
assert(Writers:Yyp commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Warm).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YgtJ en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr(YmF en u _ _ _ _ _ _ Pass CK)Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
exact(YQ4 en u v msg Warm KeepMessage).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y4e u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgTM u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
exact(YQ4 en u v msg Warm(Yhrw u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
exact(Y0H en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(YgtE en en msg eq_refl))))))).
Qed.
End QcIu.
Module QcIv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZi QbZj QZ QT QbMm QU QaE QQ Qba Qac QEa QJ Qec Qab Qaj Qfc QbMs QbMr QaJ QOB QN Qat Qaz Qbz QaT Qae QdB Qkg Qa0 QFq QbZg Q1f.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Import QblB QblE QcIt.
Theorem Yhry {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) -> (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->Yaw row=20 ->w2n tx+72<=w2n(Yo row) ->YO7 z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YKR en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec) /\ YKR en st msg).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(YQ4 en u v msg Cov(YgtB u v msg(f_equal fst Data)(f_equal snd Data)Dom Byte)))))).
- apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yyp commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YftQ en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YQ4 en u v msg Cov _))))).
exact(YgtI en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y4e u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YQ4 en u v msg Cov _))))).
exact(Yhrw u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y0H en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(YgtB en en msg eq_refl eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End QcIv.
Module QcIw.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbZk QbZZ QT QJs QDz QU QaE QQ Qba QJ Qec QaJ Qc5 Qaz Qbz QdB Qkg Qa0 QFq QbMu Q1f.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Import Parameters.
Import QblB QcIv.
Theorem Yhrz {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya en(strlit "addr")address ->Ynu tx address ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->YKR en t msg.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(Yhry en t bs pl rows n bo arr tx log builder msg fence first ret Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yzb en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QcIw.
Module QcIx.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbZi QbZl QbiQ Qbfe Qbfd QbZZ QT QDz QU QaE QQ Qba Qac QJ Qab QbMs QbMr Qc5 Qaz Qbz QaT QFq QbMu.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Import QblB QlS QcIu QcIw QbZ.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Import Parameters.
Theorem Yhs0 {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ynu tx sender \/YgS z bs tx msg fence first sender) -> (Ynu tx recipient \/YgS z bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\Ycb z t bs tx msg fence first/\YKR z t msg.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym2 en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ynu tx key \/YgS z bs tx msg fence first key)).
{ destruct(YId en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgT2 z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgTP z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj(fun X V=>proj1(proj2 Step X V))(Yhrz z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run))).
- destruct(Yhrx z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&Warm).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep Warm)).
Qed.
End QcIx.
Module QcIy.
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
Import QeO QaB Qc7 Qas QZ QT QU Qan Qaa Qah QRI Q1v QUw Qgo QS3 QQ QbF QtJ Qnz QO5 QbA4 Qac Qai Qkt QJ QgY Qab QqA QY Qw2 QaJ Qnc QQ6 QN QG QblB QblD Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yhs1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YKR s t msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&Warm&Gr&_)H P Le D B Keep.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(conj D(conj B(conj _ _))).
- intros off[->| ->];unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg[Low End].
assert(Same:ws=warm)by(exact(Yif s hp hp msg _ _ _ Binding Warm Live(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as(Ready&Apart).
pose proof(Ylb bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yerk s hp r bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
pose proof(YSc s hp r base len Ready Seg).
apply Keep;lia.
Qed.
Lemma Yhs2 {F}(origin s t:state 64 F)(bs tx msg:word 64):Yj t=Yj s ->YKR origin s msg ->YKR origin t msg.
Proof. intros E I;exact(YQ4 _ _ _ _ I(YgtE _ _ _ E)). Qed.
Lemma Yhs3 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:let RM:=fun x=>Yak x bs pl rows n bo arr tx log builder msg fence first in RM s ->account_key_phase phase s tx addr ->mapped s ->Ya s(strlit "addr")addr ->evaluate(Yep 8 "addr",s)=(None,t) ->YKR origin s msg -> (RM t/\YKR origin t msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run Init.
assert(Post:RM t/\Y3C t tx/\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A&Hi&Fit)|Heap].
- destruct(YdaL s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt&At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(Ydb0 phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt&At).
split;[exact Rt|destruct phase].
+split;[|intro E;right;exact At]. destruct At as(h&r&H&S&Tr&W&_);exists h,r;auto.
+split;[exact At|discriminate]. }
destruct Post as(R&PostIndex&Repeat).
refine(conj(conj R _)Repeat).
exact(YQ4 _ _ _ _ Init(YgtF s t bs pl rows n bo arr tx log builder msg fence first addr R0 M K Run)).
Qed.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>YKR origin x msg).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t/\Pin t.
Lemma Yhs4(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->Yfv s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Yhs2 origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycu s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(Yi7 s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(YdaK mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydav mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(Yhs2 origin s mark bs tx msg Entry Init)as Pm.
pose proof(YQ4 _ _ _ _ Pm(YgtG mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Mm Write))as Pz.
destruct(Witness before done_ ret AtWitness(Ycu marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)Read(Yhs2 origin marked before bs tx msg Next Pz))as(_&End).
exact(Yhs2 origin done_ t bs tx msg Exit End).
Qed.
Lemma Yhs5(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Yoe(Yh guestFn_get_account_optional)).
destruct(YaG(Yep 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yhs3 origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A&PhaseU).
pose proof(proj1 A)as Ru.
pose proof(Y3F s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Yhs2 origin u t bs tx msg Same(proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(Yhs3 origin mark marked bs pl rows n bo arr tx log builder msg fence first key false Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM(Yhs2 origin u mark bs tx msg Entry(proj2 A)))as(C&_).
pose proof(Y3F mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(Yi7 u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yhs4 marked last key value AtBlock(proj1 C)BlockZ(YFZ mark marked key AddrM MarkM)Read(proj2 C))as D.
exact(Yhs2 origin last t bs tx msg Exit D).
Qed.
End Account.
Theorem Yhs6 origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YKR origin s msg ->YKR origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(Yhs5 bs pl rows n bo arr tx log builder msg fence first origin(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(YQ4 _ _ _ _ I(Yhs1 x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn(proj1 Span)Dom Be Keep)).
Qed.
End QcIy.
Module QcIz.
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
Import Qjr QbZd QbrP QbZh QT QU Qan QmG Qf8 QbF Qnz QbA4 Qai QJ QY Qbh QaJ QN Qc5 QG QblB QblD QcIy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation account:=(Yh guestFn_get_account).
Theorem Yhs7 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start account s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ycv bs key ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->YKR s t msg.
Proof.
intros D start At U P Run Time Floor Addr Range(R&Ix&_&Links).
assert(Mode:Yet s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(Ygo s bs tx key Ix Mode)as(Tx&Bl).
set(Tables:=fun u:S=>Yak u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u/\YKR s u msg).
refine(proj2(YMw input ctxt initial k account s s t ret Q D At(reached_root _ _)(conj R(YgtE s s msg eq_refl))_ _ _ _ Run)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh51 bs pl rows n bo arr tx log builder msg fence first u w L Frame)) (Yhs2 s u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YIP u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(YQ4 _ _ _ _ Read(Yhs1 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After(proj1 Span)Dom Byte(fun a _=>Keep a))).
- intros en last rv Here Fr Ad(L&Read)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ At Here)as Visit.
pose proof(account_key_phase_frame true s en tx key Fr Tx)as Te.
pose proof(Yi7 s en bs key Fr Bl)as Be.
split.
+exact(proj1(YgTK input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L _ L)).
+exact(Yhs6 s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L Read).
Qed.
End QcIz.
Module QcJ0.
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
Import QbYv Qbcd QT QU Qan Qah QS3 QQ QbF Qac Qai QJ Qnu QY QaJ QQ6 QN Qat QG QaT QbrP Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QblB QblD QcIy.
Theorem Yhs8 origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YKR origin s msg ->YKR origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(Y8D bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(fun x=>YKR origin x msg)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init)).
- intros x y R E I;exact(Yhs2 origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
exact(YQ4 _ _ _ _ I(YgtF x y bs pl rows n bo arr tx log builder msg fence first addr R Mx A Mark)).
- intros x y addr v R T Mx Kx A Mark I.
exact(YQ4 _ _ _ _ I(YgtG x y bs pl rows n bo arr tx log builder msg fence first v R Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(YQ4 _ _ _ _ I(Yhs1 x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn(proj1 Span)Dom Be Keep)).
Qed.
End QcJ0.
Module QcJ1.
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
Import Qjr QbZd QbrP QT QU Qan QbF Qai QJ QY Qbh QaJ QN Qc5 QG QblB QblD QcIy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation account:=(Yh guestFn_get_account).
Import QcJ0 QbiO Qnu.
Theorem Yhs9 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start account s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->YKR s t msg.
Proof.
intros D start At U P Run Time Floor Addr Tx Bl(R&Ix&_&Links).
set(Tables:=fun u:S=>Yak u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u/\YKR s u msg).
refine(proj2(YMw input ctxt initial k account s s t ret Q D At(reached_root _ _)(conj R(YgtE s s msg eq_refl))_ _ _ _ Run)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh51 bs pl rows n bo arr tx log builder msg fence first u w L Frame)) (Yhs2 s u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YIP u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(YQ4 _ _ _ _ Read(Yhs1 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After(proj1 Span)Dom Byte(fun a _=>Keep a))).
- intros en last rv Here Fr Ad(L&Read)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ At Here)as Visit.
pose proof(YoZ s en tx 8 20 key Fr Tx)as Te.
pose proof(YoZ s en bs 72 20 key Fr Bl)as Be.
split.
+exact(proj1(YgoH input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L _ L)).
+exact(Yhs8 s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L Read).
Qed.
End QcJ1.
Module QcJ2.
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
Import Qjr QfZ Qbfg QbYX QD8 QbiO QT QU Qan Qtt QbF Qai QJ Qaj QY QN Qc5 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QlS.
Theorem YhsA input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->YgS s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Ytq s t bs tx msg fence first/\YgQ1 s t tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\Ytq s u bs tx msg fence first/\YgQ1 s u tx msg).
refine(YMw input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I(conj(Ywr s s bs tx msg fence first eq_refl)(YgQ3 s s tx msg eq_refl)))_ _ _ _ Call).
- intros u w Frame(L&Own&Msg).
split;[exact(Yd0 u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
exact(conj(YrE s u w bs tx msg fence first Own(Ywr u w bs tx msg fence first Frame)) (YgQ2 s u w tx msg Msg(YgQ3 u w tx msg Frame))).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Own&Msg)F.
pose proof(Yq1 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)as Post.
split;[exact Post|split;[exact(YrE s u w bs tx msg fence first Own(Yv4 u w bs tx msg fence first hp next F))|]].
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
exact(YgQ2 s u w tx msg Msg(YgQ5 u w bs pl rows n bo arr tx log builder msg fence first hp Live(proj1 Post)Before Dom Byte(fun a _=>Keep a))).
- intros en last rv At Fr Ad(L&Own&Msg)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Y2g en bs tx msg fence first ca(YmF s en _ _ _ _ _ _(fun X V=>proj1(Own X V))Key) (proj1(proj2 L)))as(Tx&Bl).
destruct(Yggx input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New&Words).
split;[exact New|split].
+exact(YrE s en last bs tx msg fence first Own(YgoH input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L))).
+exact(YgQ2 s en last tx msg Msg(proj2(YgoG input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)))).
Qed.
End QcJ2.
Module QcJ3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbZd QbiP Qbg4 QD8 QbZ QT QDz QU QcK Qan Qah Qtt QmG QaE QQ QbF Qba Qf2 QbN4 Qac Qai QdF Qaf QJ QY QN Qc5 QG Qaz Qbz Qak Q1B.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import Qby Qae QblB QblD QlS QcIx QcIz QcJ1 QcJ2.
Theorem YhsB input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/YgS en bs tx msg fence first sender) -> (Ycv bs recipient \/YgS en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->R fin/\Ycb en fin bs tx msg fence first/\YKR en fin msg.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ Ycb en x bs tx msg fence first/\YKR en x msg).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YfuL en fin P value M(conj Live(conj(fun X V=>V) (YgtE en en msg eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Pass&Word).
refine(conj(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)(conj _ _)).
+intros X V;exact(proj1(YgQD x y bs tx msg fence first Same Domain Byte X(Pass X V))).
+exact(YQ4 en x y msg Word(YgtB x y msg(f_equal fst Same) (f_equal snd Same)Domain Byte)).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Pass&Word)Frame Upper _ _.
refine(conj(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)(conj _ _)).
+intros X V;exact(proj1(Yv4 x y bs tx msg fence first hp top Frame X(Pass X V))).
+refine(YQ4 en x y msg Word(YgtC x y msg hp top Frame _)).
destruct Tables as(h&_&_&_&Ptr&_&_&_&_&_&End&Limit&_).
unfold Yn in Ptr;rewrite(table_heap_before _ _ _ _ Frame)in Ptr;injection Ptr as<-;lia.
- intros site args Here x body ls rt r y At(Tables&Pass&Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yd0 x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya0 x z _ _ _ _ _ eq_refl X(Pass X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ycv bs key \/YgS z bs tx msg fence first key)).
{ destruct(YLI en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycb z y bs tx msg fence first/\YKR z y msg).
{ destruct Safe as[K|K].
- destruct(YP6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
exact(conj Post(conj Own(Yhs7 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz))).
- destruct(YhsA input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
destruct(Y2g z bs tx msg fence first key K(proj1(proj2 Tz)))as(Tx&Bl).
exact(conj Post(conj(fun X V=>proj1(Own X V))(Yhs9 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr Tx Bl Tz))). }
destruct Out as(Post&Own&Warm).
exact(conj Post(conj(fun X V=>Own X(Oz X V))(YQ4 en x y msg Word(YQ4 x z y msg(YgtE x z msg eq_refl)Warm)))).
- intros u last rv Seen(Ready&Pass&Word)Run.
assert(Lift:forall key,Ycv bs key \/YgS en bs tx msg fence first key ->Ynu tx key \/YgS u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(YmF en u _ _ _ _ _ _ Pass K)]. }
destruct(Yhs0 en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Own&Upper).
exact(conj New(conj(fun X V=>Own X(Pass X V))(YQ4 en u last msg Word Upper))).
Qed.
End QcJ3.
Module QcJ4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QU Qah Q9Z QmG QaE QQ QbF Qac Qai Qaq QJ QY QN Qc5 QG Qaz Qbz Q1B.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import QbN5 QZ Qap Qbr QaG QdI QyB QjF QcK.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qab QT1 Q44 Qbk.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(YdbC en caller site args msg(proj1 M)At Here(Y0w en ev msg E(Ycr en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydb7 en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(Ydp6 caller _ _ from(Ybj _ _ _ _ Msg)A) |exact(Ydp6 caller _ _ to(Ybj _ _ _ _ Msg)B)].
Qed.
Import QbZn QaD.
Import QblB QcIn Qls.
Import QlS QcJ3 QcIp QcIi QbZ QEu QaJ Qbh QaR Qae.
Lemma YhsC {F}(x y:state 64 F)bs tx msg fence first owns fence' first' other:YKR x y msg ->Ycb x y bs tx msg fence first ->Y7 x bs tx msg fence first owns ->Y7 x bs tx msg fence' first' other ->Y7 y bs tx msg fence' first' other.
Proof.
intros(_&_&_&Cov)Rel(hp&_&_&_&Ptr&_&_&_&T&Fm&M&B&_)X.
pose proof X as(h&_&_&_&H&_&_&_&T' &Fm' &M' &B' &_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Cov hp Ptr)as(stop&Stop&Span&_).
pose proof(Yhrn x bs tx msg fence' first' other fence first hp X Ptr T Fm M B)as Y.
exact(Yhrn y bs tx msg fence first other fence' first' stop(Rel other Y)Stop T' Fm' M' ltac:(lia)).
Qed.
Theorem YhsD input ctxt s0 k lower en ev msg site args x ls rt rv y bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Yhrr en msg ->YJ site(strlit "move_ether")args ->reached prologue en site x ->QJ.entry_call x(strlit "move_ether")args move ls rt ->evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->lower<=clock y ->Yak x bs pl rows n bo arr tx log builder msg fence first ->Yak y bs pl rows n bo arr tx log builder msg fence first/\ YKR x y msg.
Proof.
intros D start U P Pro Ev Fr Msg Index Here Visit Enter Run T Original.
destruct(Yhrs input ctxt s0 k en msg D Pro Index)as(block&pl' &rows' &n' &bo' &arr' &transaction&journal&builder' &fence' &first' &sender&recipient&Live&Sponge&From&To&SR&RR&Order&Buffer&Before&After&Journal&Cap).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en x site args move ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en x site args move ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(_&Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs x=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(J:FLOOKUP(globals m)(strlit "journal")=Some(ValWord journal))by(now rewrite G).
assert(Buf:FLOOKUP(globals m)sk_key=Some(ValWord(YE block)))by(now rewrite G).
assert(Cap':FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(now rewrite G).
assert(Lift:forall key,Ycv block key \/YgS en block transaction msg fence' first' key ->Ycv block key \/YgS m block transaction msg fence' first' key).
{ intros key[K|K];[now left|right;refine(YmF en m _ _ _ _ _ _ _ K)].
intros X H;exact(YR3 en m _ _ _ _ _ X H Same Dom(reached_byte_order _ _ _ _ Visit)). }
destruct(YhsB input ctxt s0 k m y rv lower block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' sender recipient D At Initial U P Run T Sponge Sender Recipient(Lift _ SR)(Lift _ RR)Order Buf Before After J Cap')as(_&Pass&Warm).
pose proof(proj1 Initial)as(_&_&_&_&_&_&_&_&_&_&_&_&B&Tx&_).
pose proof Original as(hp&_&_&_&H&A&L&_&_&_&_&_&B0&Tx0&_).
change(globals m)with(globals x)in B,Tx;rewrite B0 in B;rewrite Tx0 in Tx;injection B as<-;injection Tx as<-.
split.
- refine(YhsC m y bs tx msg fence' first' (YS bs pl' rows' n' bo' arr' tx journal builder' fence' first')fence first(YS bs pl rows n bo arr tx log builder fence first)Warm Pass(proj1 Initial)_).
exact(YXQ x m _ _ _ _ _ _ _ _ _ _ _ _ hp hp Original H H A(conj(N.le_refl _)L)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
- exact(YQ4 x m y msg(YgtB x m msg eq_refl eq_refl eq_refl eq_refl)Warm).
Qed.
End QcJ4.
Module QcJ5.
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
Import Qas Qap QaX QaH QJ Qab QfF QN QcIe QcIg QT Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcJ5.
Module QcJ6.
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
Import QG QT QN QJ Qaf Qac QQ Qah Qaw QbP QgE Qzg Q33 Qzr Qai QzZ QfF QZ QBz QU QaH QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap.
Definition opened_child_layout {F}(t:state 64 F)child:=YH child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Import Qacf QZ QaG.
Theorem YhsE input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall m,Ya x(strlit "msg")m ->Yl t child 112=panSem.Word m/\w2n m+176<=scratchStart/\ YF t child/\exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yf3 en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YY6 en t _ Run)as Strict.
pose proof(Y8d start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Site),Ybqp in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(YfI v(eq_sym Shape))as[msg ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&msg&Arg&Msg).
destruct(YbeO start x msg C Site Arg)as(proc&Clock&At&Ptr&_).
assert(Ord:clock en<=clock x)by(unfold en;cbn[clock set_locals dec_clock set_clock];lia).
pose proof(YcTK start proc msg(lower+1)M(YNg start(lower+1)M B U P)ltac:(lia)At Ptr)as Extent.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
intros m Mx;unfold Ya in Mx,Arg;rewrite Mx in Arg;injection Arg as<-.
destruct(Yd81 en t parent(n2w 0)m _ Me Arena Extent Ev Cur Kind Msg Run)as(ev&rec&E&Active&Current&Gap&Cells&Value&_).
injection E as<-;exact(conj Value(conj Extent(conj Active(ex_intro _ rec(conj Current Gap))))).
Qed.
End QcJ6.
Module QcJ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdx QZJ Qap QZ QJ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import QbF.
Import QaH Qgk QyN QJ Qaa Qad7.
  Import QfF.
Import Qad QlS QcIp Qtt Qby Qae QD8 QmG Qab.
Lemma YhsF {F}(s en:state 64 F)msg:globals en=globals s ->memaddrs en=memaddrs s ->be en=be s -> (forall a,w2n a+8<=scratchStart ->memory en a=memory s a) ->Yhrr s msg ->Yhrr en msg.
Proof.
intros G D B Keep(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&recipient& (R&Ix&Fl&Links) &J&From&To&SR&RR).
pose proof R as(hp&old&fresh&warm&Ptr&A&Limit&_&_&_&Mf&Fh&_).
assert(Frame:table_heap_frame s en hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite G|exact A|split;[apply N.le_refl|exact Limit]|now rewrite G|now rewrite G|exact D|exact B|].
intros q Low;apply Keep;change(w2n Yy)with scratchStart in Limit;lia. }
assert(Lift:forall key,Ycv bs key \/YgS s bs tx msg fence first key ->Ycv bs key \/YgS en bs tx msg fence first key).
{ intros key[K|K];[now left|right;refine(YmF s en _ _ _ _ _ _ _ K)].
intros X H;exact(proj1(Yv4 s en bs tx msg fence first hp hp Frame X H)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,recipient.
refine(conj(Yq1 s en bs pl rows n bo arr tx log builder msg fence first hp hp R Ix Fl Links Frame) (conj _(conj _(conj _(conj(Lift _ SR)(Lift _ RR)))))).
- now rewrite G.
- unfold Yl;rewrite(table_older_words _ _ _ _ Frame);[exact From|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- unfold Yl;rewrite(table_older_words _ _ _ _ Frame);[exact To|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcJ7.
Module QcJ8.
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
Import Qas Qap QaX QaH QJ Qab QfF QN QcIe QcIg QT Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcJ8.
Module QcJ9.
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
Import Qas Qap QaX QaH QJ Qab QfF QN QcIe QcIg QT Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdx QZJ Qap QN QT.
Import QbF.
Import QaH Qgk QyN QJ Qad7.
  Import QfF.
End QcJ9.
Module QcJA.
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
Import Qas Qap QaX QaH QJ Qab QfF QN QcIe QcIg QT Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdx QZJ Qap QN QT.
Import QbF.
Import QaH Qgk QyN QJ Qad7.
  Import QfF.
End QcJA.
Module QcJB.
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
Import Qas Qap QaX QaH QJ Qab QfF QN QcIe QcIg QT Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdx QZJ Qap QN QT.
Import QbF.
Import QaH Qgk QyN QJ Qad7.
  Import QfF.
End QcJB.
Module QcJC.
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
Import Qwr Qnu QaR Qat QaT.
Open Scope N_scope.
Import Qbh Qa9 QlS QcH Qek Qau.
Lemma YhsG {F}(s:state 64 F)bs tx msg fence first addr owns:aligned 3 addr ->Ycg 20 owns addr ->Y7 s bs tx msg fence first owns ->YgS s bs tx msg fence first addr.
Proof.
intros Al(Size&Cover)(hp&old&fresh&warm&Ptr&A&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tx&W&Gr&ND&Bounds).
split;[exact Al|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
assert(Lane:forall j,j<20 ->j mod 8=0 ->exists b len,owns b len/\w2n b<=w2n addr+j/\w2n addr+j+8<=w2n b+len).
{ intros j J Mod.
destruct(Cover _(ex_intro _ j(conj J eq_refl)))as(b&len&O&L&H).
exists b,len;split;[exact O|].
rewrite(YoW addr 20 j Size J)in L,H.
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
destruct(YcE s hp _ _ _ _ Rep Base Wide c k Seg)as(_&SizeK&_).
unfold YU in*;lia.
- intros b len[-> ->];pose proof(Bounds _ _ O0);pose proof(Bounds _ _ O2);lia.
Qed.
End QcJC.
Module QcJD.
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
Import Qas Qap QaX QaH QJ Qab QfF QN QcIe QcIg QT Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdx QZJ Qap QN QT.
Import QbF.
Import QaH Qgk QyN QJ Qad7.
  Import QfF.
Import alignment.
End QcJD.
Module QcJE.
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
Import Qas QT Qap QaX QaH QJ Qab QfF QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcJE.
Module QvU.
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
Import Qas QT Qap Qgo QaX QaH QJ Qab QfF QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcp.
Import QcIF.
Definition YhsH(start:state 64 HostMemory.HostMemory)lower:=forall pre m env first bs pl rows n bo arr ws cells,Y9o start pre m env first lower bs pl rows n bo arr ws cells ->YcB pre bs/\(Yav m ->Yav env).
End QvU.
Module QcJF.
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
Import QG QJ QN Qap QaH QaG Qa3 QaP Qbp Qcj QaI QjI QgA QbSb Qgd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YhsI(start:state 64 HostMemory.HostMemory)cut:Ynp start(cut+1) ->forall head pre child,reached QG.entry_call start driver head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->cut+1<=clock pre ->YF(dec_clock pre)child ->YBh(dec_clock pre)child.
Proof.
intros Warm head pre child At Past On Time Ev.
pose proof(Yas _ _ _ _(Yck head pre Past))as Ck.
destruct(Warm head At ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
exact(Yf6m bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)child Ev(YKi bs pl rows n bo arr tx log builder msg fence first head(cut+1)Mh Seed Fin Oth pre Past On Time)).
Qed.
  End QcJF.
Module QCY.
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
Import QZ Qa3 QaP Qab QG QN QQ Qap Qaa QaG QaH QJ Qaf QY Qb7 Qcs Qbw QfH QlR QkX Qcy Qb6 Qah Qaw Qai Qad QwU QGi Qgf QlD QaI Qbv Qyz Qwd QaZ Qf9 QkE Qgz QdH Qjc Qgd QcJF Qia.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YhsJ {F}p(s:state 64 F)q u:child_run p s q u ->forall kind f args,p=panLang.Call kind f args ->clock u+1<=clock s.
Proof.
intros R kind0 f0 args0 E.
destruct R as[| | | |kind f args s body ls rt Ent| | | |dst tag key h f args s body ls rt exn u sh Ent Run Shape Eq Valid| ];try discriminate E.
- pose proof Ent as(vs&Get&Look&Tick);change(clock s-1+1<=clock s);lia.
- pose proof Ent as(vs&Get&Look&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock u<=clock s-1)in Le;change(clock u+1<=clock s);lia.
Qed.
  Theorem YhsK input ctxt s0 k lower fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(lower+1) ->Ydyw start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Qcs.finish_body fin ->lower<=clock fin ->exists ev rec,YF fin ev/\FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\ Y2n(load_table(memory fin)rec 48)(load_table(memory fin)rec 56)=true.
Proof.
intros D start Layout Records U P Site T.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdDM start fin C Site)as(head&pre&call&AtHead&Prefix&On&Route&Edge&Fin).
assert(Loop:reached driver head Yce pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply Yaxn|].
destruct(Yfo a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(Yfo pre On)as(w&G&Nz&Tick).
pose proof(reached_trans _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge)as Inside.
pose proof(Yas _ _ _ _ Inside)as Clock;pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Route))as Site0;change(clock call<=clock pre-1)in Site0.
pose proof(YhsJ _ _ _ _ Edge _ _ _ eq_refl)as Two.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev&rec&Ev&Cur&Fr&Lo&Gap&Valid).
pose proof(YN _ _ C _ _ Iter)as Ci.
assert(EvFin:YF fin ev)by exact(eq_trans(YdyO _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(YdyP _ _ Ci Inside)Cur).
assert(Keep:forall off,off<104 ->Yl fin rec off=Yl pre rec off).
{ intros off Small;destruct(classic(Y0V(dec_clock pre)))as[Clean|Dirty].
- pose proof(YdDZ(dec_clock pre)call fin Ci Route Fin Clean)as E.
change(Yl(Yj fin)rec off=Yl(Yj(dec_clock pre))rec off);now rewrite E.
- apply(YgNd input ctxt s0 k(lower+1)head pre call fin rec off D Layout AtHead Prefix On ltac:(lia)Iter Route Edge Cur Dirty).
intros _;change(w2n Yy)with scratchStart;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;split;[exact EvFin|split;[exact CurFin|split;[exact Fr|]]].
destruct Valid as[Root|Safe].
- destruct(YZc _ _ _ C Site CurFin)as(kind&Kind&NZ);rewrite(Keep 16 ltac:(lia)),Root in Kind;congruence.
- unfold load_table in*;change(Y2n(theWord(Yl fin rec 48))(theWord(Yl fin rec 56))=true).
now rewrite(Keep 48 ltac:(lia)),(Keep 56 ltac:(lia)).
Qed.
  Theorem YhsL input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YcNB start ->(forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yf7 start(lower+1)) ->Ydyw start ->Yhl start.
Proof.
intros D start Out Layout Records tag s Live Site U P;destruct tag.
- exact(Out _ _(or_introl eq_refl)Site U P).
- exact(Out _ _(or_intror eq_refl)Site U P).
- apply YcMD;intros sp fp S Fm.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yb6N start s sp fp C Site(Yb63 _ _ _ _ S Fm))as(fin&r&At&T&Rc&M48&M56).
destruct(YhsK input ctxt s0 k(clock s)fin D(Layout(clock s)U P)Records U P At T)as(ev&rec&_&Cur&_&Valid).
rewrite Cur in Rc;injection Rc as<-.
change(Y2n(theWord(Yl fin rec 48))(theWord(Yl fin rec 56))=true)in Valid.
rewrite M48,M56 in Valid;exact(Ydyx sp fp Valid).
- contradiction Live;reflexivity.
Qed.
  Definition YXO(start:T)(cut:N):Prop:=Ynp start(cut+1) /\Yf7 start(cut+1) /\Yf2m start cut.
  Theorem YhsM(start:T):code start=Yi ->YXO start 0 ->Yf7 start 0.
Proof.
intros C(Warm& (_&Replay&_) &Made);split;[exact(YhsI start 0 Warm)|split;[|exact Made]].
intros head pre site fin child H P On Time Route Fs Fin Ev Need.
destruct(N.le_gt_cases(0+1+1)(clock pre))as[Late|Low];[exact(Replay head pre site fin child H P On Late Route Fs Fin Ev Need)|exfalso].
assert(Loop:reached driver head Yce pre).
{ clear - P;induction P as[|a b P IH E S];[apply Yaxn|].
destruct(Yfo a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
pose proof(YN _ _ C _ _(reached_trans _ _ _ _ _ _ H Loop))as Cp.
destruct(YdDY(dec_clock pre)site Cp Route)as(mid&ep&Step&_&Run&_).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock mid<=clock pre-1)in Le.
apply(Yerq _ _ _ _ _ Run);lia.
Qed.
  Theorem YhsN input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YcNB start -> (forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YXO start lower) ->Ydyw start ->Yhl start/\Yf7 start 0.
Proof.
intros D start Out Timed Records.
pose proof(YhsL input ctxt s0 k D Out(fun lower U P=>proj1(proj2(Timed lower U P)))Records)as Pairs;split;[exact Pairs|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Pairs))as[U P].
destruct(YcDl QG.entry_call start 0 1 ltac:(lia)U P)as(U1&P1).
exact(YhsM start(proj1 M) (Timed 0 U1 P1)).
Qed.
End QCY.
Module QcJG.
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
Import Qai QY QaH QeG Qa2 QG QT QN QJ Qgr Q6O QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque YcAb baselineSubmission YYf.
Import Qwd.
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
Import QG QN Qap QaG QaH QJ Qaf QY Qa3 Qb7 QaP Qcs Qbw QfH Qai QaI Qyz Qwd Qf9.
Open Scope N_scope.
Open Scope N_scope.
Import Qa3 QaP QaG Qcs QfH Qap Qbp QaX QJ QY.
Lemma YhsO input ctxt s0 k lower fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ydyw start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Qcs.finish_body fin ->lower<=clock fin ->exists rec,FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start Records U P Site T.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdDM start fin C Site)as(head&pre&call&AtHead&Prefix&On&Route&Edge&Fin).
assert(Loop:reached driver head Yce pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply Yaxn|].
destruct(Yfo a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(Yfo pre On)as(w&G&Nz&Tick).
pose proof(reached_trans _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge)as Inside.
pose proof(Yas _ _ _ _ Inside)as Clock;change(clock fin<=clock pre-1)in Clock.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev&rec&Ev&Cur&Fr&Lo&Gap&Valid).
pose proof(YN _ _ C _ _ Iter)as Ci.
assert(EvFin:YF fin ev)by exact(eq_trans(YdyO _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(YdyP _ _ Ci Inside)Cur).
exists rec;exact(conj CurFin Lo).
Qed.
End QcJG.
Module Qcl.
Import Qart QCY QwU.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgt Qgr QfC QwU QmN.
Open Scope N_scope.
Import QaN5 Qa3.
Import Qai QaH Qd9 QeG Qa2 QG QT QN QJ Qgr Qgt QfC Qb6 Q6O QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgy Qot QdG Qb8.
Local Opaque YcAb baselineSubmission YYf.
Import QuR QDK QCL QahP.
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
Import QG QN Qap QaH QJ Qa3 QaP Qcs Qai.
Open Scope N_scope.
Open Scope N_scope.
Import Qa3 QaP Qcs Qap Qbp QaX QJ Qb0.
  Definition covered_starts(P:_ ->_ ->_ ->_ ->Prop):Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Y6s input=18 ->YUG input=62 ->le64 input 474<=200000000 ->Yy6 input<=134217712 ->forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YXZ res out ->P input ctxt s0 k.
  Definition YhsP credit(_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory)k:Prop:=let start:=set_clock k s0 in let root:=QG.entry_call in Ydyh start credit/\YcNB start/\ (forall lower,YC root start(lower+1) ->YB root start(lower+1) ->Ydz1 start(lower+1)) /\ (Yhl start ->Ye2q root start credit) /\ (forall b,reached root start YaM b ->YlE YaM b(YjA start)Y8g) /\ Ye2t start/\(Yhl start ->YdWZ start) /\ (forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YXO start lower).
  Definition Indexed(_:N):Prop:=covered_starts(YhsP YYi).
Theorem YhsQ credit score:Ydfz credit=Some score -> (forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Y6s input=18 ->YUG input=62 ->le64 input 474<=200000000 ->Yy6 input<=134217712 ->forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YXZ res out ->let start:=set_clock k s0 in let root:=QG.entry_call in Ydyh start credit/\YcNB start/\ (forall lower,YC root start(lower+1) ->YB root start(lower+1) ->Ydz1 start(lower+1)) /\ (Yhl start ->Ye2q root start credit) /\ (forall b,reached root start YaM b ->YlE YaM b(YjA start)Y8g) /\ Ye2t start/\(Yhl start ->YdWZ start) /\ (forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YXO start lower)) ->covered_starts(YhsP credit).
Proof. intros _ Producer;exact Producer. Qed.
End Qcl.
Module Qcn.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr Q3G QmN.
Open Scope N_scope.
Import QaN5 Qar Qa3.
Import QaH QeG Qa2 QQ QG QT QN QJ Qgr Qb6 Q3G QafS Q6O QmN Qid Qh8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque YcAb baselineSubmission YYf.
Import QgB.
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
Import QG QN Qap QaH QJ Qa3 QaP Qcs.
Open Scope N_scope.
Open Scope N_scope.
Import Qa3 QaP Qcs Qap Qbp QaX QJ Qb0 Qcl QpE.
  Lemma Ya8(P Q:_ ->_ ->_ ->_ ->Prop):(forall input ctxt s0 k,P input ctxt s0 k ->Q input ctxt s0 k) ->covered_starts P ->covered_starts Q.
Proof. intros Step H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact(Step _ _ _ _(H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)). Qed.
Lemma Yab(P Q:_ ->_ ->_ ->_ ->Prop):covered_starts P ->covered_starts Q ->covered_starts(fun input ctxt s0 k=>P input ctxt s0 k/\Q input ctxt s0 k).
Proof. intros A B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;split;[exact(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)|exact(B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)]. Qed.
Definition start_setup(input:InputBlob)ctxt(s0:state 64 HostMemory.HostMemory) (k:N):Prop:=evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Lemma Ye5:covered_starts start_setup.
Proof. intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact D. Qed.
  Definition Yef(_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory)k:Prop:=let start:=set_clock k s0 in let root:=QG.entry_call in mapped start/\Yhl start/\YcIm start/\YdQQ start/\ Y0Q root start/\ (forall h,reached root start(Yh guestFn_run_frames)h ->mapped h ->exists n,Yfx h n/\n<=YYi) /\ YbZ root start(Yh guestFn_mpt_set)YcDV/\ YbZ root start(Yh guestFn_mpt_root)YcAy/\ YbZ root start(Yh guestFn_htab_truncate) (8+Yaa3(2^64)) /\ (forall u,reached root start(Yh guestFn_decode_witness_to_mpt)u ->mapped u ->YZ u).
End Qcn.
Module Qds.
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
Import QbT QaP QeQ Qay QbM Qao QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Fixpoint str_eqb(a b:string):bool:=match a,b with| [],[]=>true|x::a,y::b=>andb(Ascii.eqb x y) (str_eqb a b) |_,_=>false end.
Definition Ydc(a b:mlstring):bool:=match a,b with implode x,implode y=>str_eqb x y end.
Lemma YhsR a b:reflect(a=b) (str_eqb a b).
Proof.
revert b;induction a as[|x a IH];destruct b as[|y b];cbn[str_eqb];try solve[constructor;congruence].
destruct(Ascii.eqb_spec x y)as[->|N0];cbn[andb];[|constructor;congruence].
destruct(IH b)as[->|N0];constructor;congruence.
Qed.
Lemma Yc8 a b:reflect(a=b) (Ydc a b).
Proof. destruct a as[x],b as[y];cbn[Ydc];destruct(YhsR x y)as[->|D];constructor;congruence. Qed.
Definition env:=list(mlstring*panSem.v 64).
Fixpoint assoc(x:mlstring) (l:env):option(panSem.v 64):=match l with[]=>None|(y,v)::r=>if Ydc x y then Some v else assoc x r end.
Fixpoint upd(x:mlstring)v(l:env):env:=match l with[]=>[]|(y,u)::r=>if Ydc x y then(y,v)::r else(y,u)::upd x v r end.
Fixpoint drop_name(x:mlstring) (l:env):env:=match l with[]=>[]|(y,u)::r=>if Ydc x y then drop_name x r else(y,u)::drop_name x r end.
Lemma YhsS x v l y:assoc y(upd x v l)=if Ydc x y then match assoc x l with Some _=>Some v|None=>None end else assoc y l.
Proof.
induction l as[|[z u]r IH];cbn[assoc upd];[destruct(Ydc x y);reflexivity|].
destruct(Yc8 x z)as[->|D];cbn[assoc].
- destruct(Yc8 y z)as[->|E];[destruct(Yc8 z z);congruence|destruct(Yc8 z y);congruence].
- rewrite IH;destruct(Yc8 y z)as[->|E];[destruct(Yc8 x z);congruence|reflexivity].
Qed.
Lemma YhsT x l y:assoc y(drop_name x l)=if Ydc x y then None else assoc y l.
Proof.
induction l as[|[z u]r IH];cbn[assoc drop_name];[destruct(Ydc x y);reflexivity|].
destruct(Yc8 x z)as[->|D];cbn[assoc].
- rewrite IH;destruct(Yc8 z y)as[->|E];[reflexivity|destruct(Yc8 y z);congruence].
- rewrite IH;destruct(Yc8 y z)as[->|E];[destruct(Yc8 x z);congruence|reflexivity].
Qed.
Record world:={wm:word 64 ->panSem.word_lab 64;wg:mlstring ->option(panSem.v 64)}.
Definition YgM(w:world) (x:word 64):word 64:=match wm w x with Word c=>c end.
Definition stored(w:world)x(c:word 64):world:={|wm:=fun y=>if decide(x=y)then Word c else wm w y;wg:=wg w|}.
Definition YhsU(w:world)x v:world:={|wm:=wm w;wg:=fun y=>if Ydc x y then Some v else wg w y|}.
Definition YhsV(w:world)m:world:={|wm:=m;wg:=wg w|}.
Definition YoB(w:word 64):=ordinaryDomain(byte_align w).
Section Eval.
Variable e0:env.
Variable w0:world.
Fixpoint fresh(sh:shape) (K:panSem.v 64 ->Prop):Prop:=match sh with|One=>forall c,K(ValWord c) |Comb l=>(fix go l acc:=match l with[]=>K(panSem.RStruct(rev acc))|s::r=>fresh s(fun v=>go r(v::acc))end)l[] |Named n=>forall v,K v end.
Fixpoint words_of(l:list(panSem.v 64)):option(list(word 64)):=match l with| []=>Some[] |panSem.Val(Word c)::r=>match words_of r with Some x=>Some(c::x)|None=>None end|_=>None end.
Definition op_word op(ws:list(word 64)):option(word 64):=match op,ws with|asm.Add,[a;b]=>Some(a+b)%w|asm.Add,[a;b;c]=>Some(a+(b+c))%w|asm.And,[a;b]=>Some(word_and a(word_and b(word_1comp(n2w 0)))) |asm.Or,[a;b]=>Some(word_or a(word_or b(n2w 0))) |asm.Sub,[a;b]=>Some(a-b)%w|_,_=>wordLang.word_op op ws end.
Definition word_of(v:panSem.v 64) (K:word 64 ->Prop):Prop:=match v with panSem.Val(Word c)=>K c|_=>True end.
Fixpoint ev(e:exp 64) (K:panSem.v 64 ->Prop):Prop:=match e with|panLang.Const c=>K(ValWord c) |Var Local x=>match assoc x e0 with Some v=>K v|None=>forall v,K v end|Var Global x=>forall v,wg w0 x=Some v ->K v|panLang.RStruct es=>(fix go l acc:=match l with[]=>K(panSem.RStruct(rev acc))|e::r=>ev e(fun v=>go r(v::acc))end)es[] |RField i e=>ev e(fun v=>match v with panSem.RStruct vs=>K(EL i vs)|_=>True end) |panLang.Load One e=>ev e(fun v=>word_of v(fun c=>ordinaryDomain c ->K(ValWord(YgM w0 c)))) |panLang.Load sh e=>ev e(fun v=>word_of v(fun c=>fresh sh K)) |LoadByte e=>ev e(fun v=>word_of v(fun c=>YoB c ->forall b:word 8,K(ValWord(w2w b)))) |Op op es=>(fix go l acc:=match l with[]=>match words_of(rev acc)with Some ws=>match op_word op ws with Some c=>K(ValWord c)|None=>True end|None=>True end|e::r=>ev e(fun v=>go r(v::acc))end)es[] |Panop Mul[a;b]=>ev a(fun x=>ev b(fun y=>word_of x(fun c=>word_of y(fun d=>K(ValWord(c*d)%w))))) |Cmp c a b=>ev a(fun x=>ev b(fun y=>word_of x(fun p=>word_of y(fun q=>K(ValWord(if word_cmp c p q then n2w 1 else n2w 0)))))) |panLang.Shift c a b=>ev a(fun x=>ev b(fun y=>word_of x(fun p=>word_of y(fun q=>match wordLang.word_sh c p(w2n q)with Some d=>K(ValWord d)|None=>True end)))) |_=>forall v,K v end.
Definition evs(es:list(exp 64)) (K:list(panSem.v 64) ->Prop):Prop:= (fix go l acc:=match l with[]=>K(rev acc)|e::r=>ev e(fun v=>go r(v::acc))end)es[].
End Eval.
Definition spec:=list(panSem.v 64) ->world ->(N ->Prop) ->(panSem.v 64 ->world ->N ->Prop) ->Prop.
Definition specs:=list(mlstring*spec).
Fixpoint YdxZ(f:mlstring) (T:specs):option spec:=match T with[]=>None|(g,Sp)::r=>if Ydc f g then Some Sp else YdxZ f r end.
  Definition after(a k:N):=a+k.
Fixpoint ecost(e:exp 64):positive:=match e with|panLang.RStruct xs|Op _ xs|Panop _ xs=>(fix go l:=match l with[]=>1|x::r=>Pos.add(ecost x) (go r)end)%positive xs|panLang.NStruct _ fs=>(fix go l:=match l with[]=>1|(_,x)::r=>Pos.add(ecost x) (go r)end)%positive fs|RField _ x|NField _ x|panLang.Load _ x|Load32 x|LoadByte x=>Pos.succ(ecost x) |Cmp _ x y|panLang.Shift _ x y=>Pos.succ(Pos.add(ecost x) (ecost y)) |_=>1%positive end.
Definition ecosts:list(exp 64) ->positive:=fix go l:=match l with[]=>1%positive|x::r=>Pos.add(ecost x) (go r)end.
Definition pcost(p:prog 64):N:=N.pos match p with|Dec _ _ e _|Assign _ _ e|If e _ _|While e _|Raise _ e|panLang.Return e|ShMemLoad _ _ _ e=>Pos.succ(ecost e) |panLang.Store e v|Store32 e v|StoreByte e v|ShMemStore _ e v=>Pos.succ(Pos.add(ecost e) (ecost v)) |Primitive _ _ xs|panLang.Call _ _ xs|DecCall _ _ _ xs _=>ecosts xs|ExtCall _ x y z t=>Pos.succ(Pos.add(ecost x) (Pos.add(ecost y) (Pos.add(ecost z) (ecost t)))) |_=>1%positive end.
Lemma YhsW:forall e,operand_steps e=N.pos(ecost e).
Proof.
fix IH 1;intro e.
assert(L:forall l,(forall e,List.In e l ->operand_steps e=N.pos(ecost e)) ->1+fold_right(fun x k=>operand_steps x+k)0 l=N.pos(ecosts l)).
{ induction l as[|x r JH];intro H;[reflexivity|];cbn[fold_right ecosts].
rewrite(H x(or_introl eq_refl));specialize(JH(fun e I=>H e(or_intror I)));change(N.pos(ecost x+ecosts r))with(N.pos(ecost x)+N.pos(ecosts r));lia. }
destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[operand_steps ecost];try reflexivity.
all:try(refine(L es _);clear -IH;induction es as[|x r JH];intros e' I;[destruct I|destruct I as[<-|I];[exact(IH x)|exact(JH e' I)]]).
all:rewrite ?IH;try lia.
induction fs as[|[n0 x]r JH];[reflexivity|cbn[fold_right snd];rewrite(IH x)].
match goal with|- _=N.pos(?a+?b)=>change(N.pos(a+b))with(N.pos a+N.pos b);rewrite<-JH end;lia.
Qed.
Lemma YhsX l:1+fold_right(fun x k=>operand_steps x+k)0 l=N.pos(ecosts l).
Proof. induction l as[|x r JH];[reflexivity|cbn[fold_right ecosts];rewrite YhsW;change(N.pos(ecost x+ecosts r))with(N.pos(ecost x)+N.pos(ecosts r));lia]. Qed.
Lemma YhsY p:YA p=pcost p.
Proof. destruct p;unfold YA,pcost;rewrite ?YhsX,?YhsW;try reflexivity;lia. Qed.
Section Conditions.
Variable T:specs.
  Definition rest:=prog 64 ->env ->world ->N ->(N ->Prop) ->(env ->world ->N ->Prop) ->(env ->world ->N ->Prop) ->(panSem.v 64 ->world ->N ->Prop) ->Prop.
Variable R:rest.
Definition YhsZ f vs w kx kr:Prop:=match YdxZ f T with Some Sp=>Sp vs w kx kr|None=>False end.
Fixpoint vc(p:prog 64) (e0:env) (w:world) (a:N) (kx:N ->Prop) (kb kn:env ->world ->N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop) {struct p}:Prop:=let a1:=after a(pcost p)in match p with|panLang.Skip|Annot _ _=>kn e0 w a1|Dec x sh e q=>kx a1/\ev e0 w e(fun v=>vc q((x,v)::e0)w a1 kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr) |Assign Local x e=>kx a1/\ev e0 w e(fun v=>kn(upd x v e0)w a1) |Assign Global x e=>kx a1/\ev e0 w e(fun v=>kn e0(YhsU w x v)a1) |panLang.Store d e=>kx a1/\ev e0 w d(fun x=>word_of x(fun c=>ev e0 w e(fun v=>match v with|panSem.Val(Word u)=>ordinaryDomain c ->kn e0(stored w c u)a1|_=>forall m,kn e0(YhsV w m)a1 end))) |StoreByte d e=>kx a1/\ev e0 w d(fun x=>word_of x(fun c=>ev e0 w e(fun v=>YoB c ->forall m,kn e0(YhsV w m)a1))) |Seq p q=>vc p e0 w a1 kx kb(fun l w a=>vc q l w a kx kb kn kr)kr|If e p q=>kx a1/\ev e0 w e(fun v=>word_of v(fun c=>(c<>n2w 0 ->vc p e0 w a1 kx kb kn kr) /\(c=n2w 0 ->vc q e0 w a1 kx kb kn kr))) |panLang.Break=>kb e0 w a1|panLang.Return e=>kx a1/\ev e0 w e(fun v=>kr v w a1) |Raise _ _=>kx a1|While _ _=>R p e0 w a kx kb kn kr|panLang.Call None f args=>kx a1/\evs e0 w args(fun vs=>YhsZ f vs w(fun c=>kx(after a1 c)) (fun v w c=>kx(after a1 c) /\kr v w(after a1 c))) |panLang.Call(Some(None,None))f args=>kx a1/\evs e0 w args(fun vs=>YhsZ f vs w(fun c=>kx(after a1 c)) (fun v w c=>kx(after a1 c) /\kn e0 w(after a1 c))) |panLang.Call(Some(Some(Local,x),None))f args=>kx a1/\evs e0 w args(fun vs=>YhsZ f vs w(fun c=>kx(after a1 c)) (fun v w c=>kx(after a1 c) /\kn(upd x v e0)w(after a1 c))) |panLang.Call(Some(Some(Global,x),None))f args=>kx a1/\evs e0 w args(fun vs=>YhsZ f vs w(fun c=>kx(after a1 c)) (fun v w c=>kx(after a1 c) /\kn e0(YhsU w x v) (after a1 c))) |DecCall x sh f args q=>kx a1/\evs e0 w args(fun vs=>YhsZ f vs w(fun c=>kx(after a1 c)) (fun v w c=>kx(after a1 c) /\(shape_of v=sh ->R q((x,v)::e0)w(after a1 c)kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr))) |_=>False end.
  Definition turn(e:exp 64) (q:prog 64) (I:env ->world ->N ->Prop)l w a kx kn kr:Prop:=let a1:=after a(pcost(While e q))in kx a1/\ev l w e(fun v=>word_of v(fun c=>(c<>n2w 0 ->vc q l w a1 kx kn I kr) /\(c=n2w 0 ->kn l w a1))).
End Conditions.
Definition YND {F} (s:state 64 F) (w:world):=memory s=wm w/\forall x,FLOOKUP(globals s)x=wg w x.
  Definition env_is {F} (s:state 64 F) (l:env):=forall x v u,assoc x l=Some v ->FLOOKUP(locals s)x=Some u ->u=v.
  Definition loop_price(e:exp 64) (q:prog 64) (e0:env) (w:world) (n:N):Prop:=forall F(s:state 64 F),mapped s ->env_is s e0 ->YND s w ->QbT.Ybq s(While e q)n.
Fixpoint goes(T:specs) (n:nat) (p:prog 64) (e0:env) (w:world) (a:N)kx kb kn kr:Prop:=match n with O=>False|S n=>match p with|While e q=>(exists I:env ->world ->N ->Prop,I e0 w a/\forall l w a,I l w a ->turn T(goes T n)e q I l w a kx kn kr) \/ (exists j(J:env ->world ->Prop),loop_price e q e0 w j/\(forall k,k<=a+j ->kx k) /\J e0 w/\forall l w b,J l w ->turn T(goes T n)e q(fun l w _=>J l w)l w b(fun _=>True) (fun l w _=>forall k,k<=a+j ->kn l w k) (fun v w _=>forall k,k<=a+j ->kr v w k)) |_=>vc T(goes T n)p e0 w a kx kb kn kr end end.
Section Sound.
Context {F:Type}.
Lemma Yhsa(s:state 64 F):env_is s[].
Proof. intros x v u H;discriminate H. Qed.
Lemma Yhsb(s:state 64 F)l x v:env_is s l ->env_is(set_var x v s) ((x,v)::l).
Proof.
intros H y u z;cbn[assoc set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(Yc8 y x)as[->|D];[intros[= <-];destruct(decide(x=x));congruence|intro E;destruct(decide(x=y));[congruence|exact(H _ _ _ E)]].
Qed.
Lemma Yhsc(s:state 64 F)l x v:env_is s l ->env_is(set_var x v s) (upd x v l).
Proof.
intros H y u z;rewrite YhsS;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(Yc8 x y)as[->|D];[destruct(assoc y l);[intros[= <-];destruct(decide(y=y));congruence|discriminate]|].
intro E;destruct(decide(x=y));[congruence|exact(H _ _ _ E)].
Qed.
Lemma Yhsd(t:state 64 F)l x old:env_is t l ->env_is(set_locals(res_var(locals t) (x,old))t) (drop_name x l).
Proof.
intros H y u z;rewrite YhsT;cbn[set_locals locals];destruct(Yc8 x y)as[->|D];[discriminate|intro E].
unfold res_var;destruct old;rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;exact(H _ _ _ E).
Qed.
Lemma Yhse(s:state 64 F)w m:YND s w ->YND(set_memory m s) (YhsV w m).
Proof. intros[M G];split;[reflexivity|exact G]. Qed.
Lemma fresh_sound sh:forall K v,fresh sh K ->shape_of v=sh ->K v.
Proof.
revert sh;fix IH 1;intros sh K v H E;destruct sh as[|l|n];cbn[fresh]in H.
- destruct v as[[c]|vs|nm fs];try discriminate E;exact(H c).
- destruct v as[[c]|vs|nm fs];try discriminate E;cbn[shape_of]in E;injection E as E.
assert(G:forall l acc vs,(fix go l acc:=match l with[]=>K(panSem.RStruct(rev acc))|s::r=>fresh s(fun v=>go r(v::acc))end)l acc ->map(shape_of(a:=64))vs=l ->K(panSem.RStruct(rev acc++vs))).
{ clear H E vs l;fix JH 1;intros l acc vs H E;destruct l as[|s r];destruct vs as[|v vs];try discriminate E.
- rewrite app_nil_r;exact H.
- cbn[map]in E;injection E as E1 E2.
pose proof(IH s _ v H E1)as H1;cbn beta in H1.
pose proof(JH r(v::acc)vs H1 E2)as H2;cbn[rev]in H2;rewrite<-app_assoc in H2;exact H2. }
exact(G l[]vs H E).
- exact(H v).
Qed.
Lemma Yhsf vs:EVERY(fun w=>match w with panSem.Val(Word _)=>true|_=>false end)vs=true ->words_of vs=Some(map(fun w:panSem.v 64=>match w with panSem.Val(Word n)=>n|_=>ARB end)vs).
Proof.
induction vs as[|[[c]|xs|nm fs]r IH];cbn;intro H;try discriminate H;[reflexivity|].
rewrite(IH H);reflexivity.
Qed.
Lemma Yhsg op ws:op_word op ws=wordLang.word_op op ws.
Proof. destruct op,ws as[|a[|b[|c[|d r]]]];try reflexivity;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Yhsh(s:state 64 F)sh c v:mapped s ->mem_load sh c(memaddrs s) (memory s) (structs s)=Some v ->shape_of v=sh/\(sh=One ->ordinaryDomain c/\v=panSem.Val(memory s c)).
Proof.
intros M L;split;[exact(mem_load_some_shape_eq _ _ _ _ _ _ L)|intros ->].
cbn in L;rewrite(proj2 M)in L;destruct(classical_dec _)as[D|];[|discriminate L].
injection L as<-;split;[exact D|reflexivity].
Qed.
Lemma Yhsi(s:state 64 F)c b:mapped s ->mem_load_byte(memory s) (memaddrs s) (be s)c=Some b ->YoB c.
Proof.
intros M L;unfold mem_load_byte in L;rewrite(proj2 M)in L;destruct(memory s _);destruct(classical_dec _)as[D|];[exact D|discriminate L].
Qed.
Lemma Yhsj(s:state 64 F)e0 w(Q:list(panSem.v 64) ->Prop)es: (forall e,List.In e es ->forall K v,ev e0 w e K ->eval s e=Some v ->K v) ->forall acc vs,(fix go l acc:=match l with[]=>Q(rev acc)|e::r=>ev e0 w e(fun v=>go r(v::acc))end)es acc ->extra.OPT_MMAP(eval s)es=Some vs ->Q(rev acc++vs).
Proof.
induction es as[|e es IH];intros Each acc vs H E.
- injection E as<-;rewrite app_nil_r;exact H.
- cbn[extra.OPT_MMAP]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)es)as[r|]eqn:R;[|discriminate E].
injection E as<-;pose proof(Each e(or_introl eq_refl)_ v H V)as H1;cbn beta in H1.
pose proof(IH(fun e I=>Each e(or_intror I)) (v::acc)r H1 eq_refl)as H2;cbn[rev]in H2;rewrite<-app_assoc in H2;exact H2.
Qed.
Lemma Yhsk(s:state 64 F)e0 w:mapped s ->env_is s e0 ->YND s w ->forall e K v,ev e0 w e K ->eval s e=Some v ->K v.
Proof.
intros M E0 W;fix IH 1;intros e K v H E.
assert(Lst:forall es,(forall e,List.In e es ->forall K v,ev e0 w e K ->eval s e=Some v ->K v) ->forall Q vs,(fix go l acc:=match l with[]=>Q(rev acc)|e::r=>ev e0 w e(fun v=>go r(v::acc))end)es[] ->extra.OPT_MMAP(eval s)es=Some vs ->Q vs)by(intros es Each Q vs H' E';exact(Yhsj s e0 w Q es Each[]vs H' E')).
destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[ev]in H;cbn[eval]in E.
- injection E as<-;exact H.
- destruct k;[|exact(H v(eq_trans(eq_sym(proj2 W x))E))].
destruct(assoc x e0)as[u|]eqn:A;[|exact(H v)].
rewrite<-(E0 _ _ _ A E)in H;exact H.
- destruct(extra.OPT_MMAP _ es)as[vs|]eqn:V;[|discriminate E];injection E as<-.
refine(Lst es _(fun vs=>K(panSem.RStruct vs))vs H V);clear -IH.
induction es as[|e r JH];intros e' I;[destruct I|destruct I as[<-|I];[exact(IH e)|exact(JH e' I)]].
- destruct(eval s e)as[u|]eqn:V;[|discriminate E];pose proof(IH e _ u H V)as H1;cbn beta in H1.
destruct u as[|vs|];try discriminate E;destruct(_<? _)%N;[injection E as<-;exact H1|discriminate E].
- exact(H v).
- exact(H v).
- destruct(is_wf_shape _ _);[|discriminate E].
destruct(eval s e)as[[[c]|vs|nm fs]|]eqn:V;try discriminate E.
destruct(Yhsh s sh c v M E)as[Sh At].
destruct sh as[|l|n].
+pose proof(IH e _ _ H V)as H1;cbn[word_of]in H1;destruct(At eq_refl)as[D ->];specialize(H1 D).
unfold YgM in H1;rewrite<-(proj1 W)in H1;destruct(memory s c);exact H1.
+pose proof(IH e _ _ H V)as H1;cbn[word_of]in H1;exact(fresh_sound _ _ _ H1 Sh).
+pose proof(IH e _ _ H V)as H1;cbn[word_of]in H1;exact(fresh_sound _ _ _ H1 Sh).
- exact(H v).
- destruct(eval s e)as[[[c]|vs|nm fs]|]eqn:V;try discriminate E.
destruct(mem_load_byte _ _ _ c)as[b|]eqn:B;[|discriminate E];injection E as<-.
exact(IH e _ _ H V(Yhsi s c b M B)b).
- destruct(extra.OPT_MMAP _ es)as[vs|]eqn:V;[|discriminate E].
assert(H1:match words_of vs with Some ws=>match op_word op ws with Some c=>K(ValWord c)|None=>True end|None=>True end).
{ refine(Lst es _(fun vs=>match words_of vs with Some ws=>match op_word op ws with Some c=>K(ValWord c)|None=>True end|None=>True end)vs H V);clear -IH.
induction es as[|e r JH];intros e' I;[destruct I|destruct I as[<-|I];[exact(IH e)|exact(JH e' I)]]. }
destruct(EVERY _ vs)eqn:All;[|discriminate E].
rewrite(Yhsf vs All),Yhsg in H1.
destruct(wordLang.word_op op _)as[c|];[injection E as<-;exact H1|discriminate E].
- destruct op;destruct es as[|a[|b[|c r]]];try exact(H v).
cbn[extra.OPT_MMAP]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH b _ y(IH a _ x H A)B)as H1;cbn beta in H1.
destruct x as[[x]|vs|nm fs];try discriminate E;destruct y as[[y]|vs|nm fs];try discriminate E.
injection E as<-;exact H1.
- destruct(eval s a)as[x|]eqn:A;[|discriminate E].
destruct x as[[x]|vs|nm fs];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH b _ y(IH a _ _ H A)B)as H1;cbn beta in H1.
destruct y as[[y]|vs|nm fs];try discriminate E;injection E as<-;exact H1.
- destruct(eval s a)as[x|]eqn:A;[|discriminate E].
destruct x as[[x]|vs|nm fs];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH b _ y(IH a _ _ H A)B)as H1;cbn beta in H1.
destruct y as[[y]|vs|nm fs];try discriminate E;cbn[word_of]in H1;destruct(wordLang.word_sh _ _ _);[injection E as<-;exact H1|discriminate E].
- exact(H v).
- exact(H v).
- exact(H v).
Qed.
Lemma Yhsl(s:state 64 F)e0 w es K vs:mapped s ->env_is s e0 ->YND s w ->evs e0 w es K ->extra.OPT_MMAP(eval s)es=Some vs ->K vs.
Proof. intros M E W H V;exact(Yhsj s e0 w K es(fun e _=>Yhsk s e0 w M E W e) []vs H V). Qed.
  Definition entry_env(ps:list(mlstring*shape)) (vs:list(panSem.v 64)):env:=ZIP(map fst ps,vs).
Definition spec_ok(f:mlstring) (Sp:spec):Prop:=forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->forall(s:state 64 F)w vs kx kr,mapped s ->YND s w ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->Sp vs w kx kr ->forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YA body s=Some k ->match r with Some(panSem.Return v)=>exists w',YND t w' /\kr v w' k|_=>kx k end.
Definition specs_ok(T:specs):=forall f Sp,YdxZ f T=Some Sp ->spec_ok f Sp.
Lemma specs_nil:specs_ok[].
Proof. intros f Sp H;discriminate H. Qed.
Lemma specs_cons f Sp T:spec_ok f Sp ->specs_ok T ->specs_ok((f,Sp)::T).
Proof. intros A B g R;cbn[YdxZ];destruct(Yc8 g f)as[->|];[intros[= <-];exact A|apply B]. Qed.
Definition outcome(r:option(panSem.result 64)) (t:state 64 F)k kx(kb kn:env ->world ->N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):Prop:=match r with|None=>exists l w,env_is t l/\YND t w/\kn l w k|Some panSem.Break=>exists l w,env_is t l/\YND t w/\kb l w k|Some(panSem.Return v)=>exists w,YND t w/\kr v w k|Some panSem.Continue=>False|Some _=>kx k end.
Lemma call_paid T f args(s:state 64 F)e0 w kx kr vs body ls sh k r t:specs_ok T ->mapped s ->env_is s e0 ->YND s w ->evs e0 w args(fun vs=>YhsZ T f vs w kx kr) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k ->match r with Some(panSem.Return v)=>exists w',YND t w' /\kr v w' k|_=>kx k end.
Proof.
intros Ts M E W H V L Run Nt K;pose proof(Yhsl s e0 w args _ vs M E W H V)as C;unfold YhsZ in C.
destruct(YdxZ f T)as[Sp|]eqn:Q;[|destruct C].
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as<- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f Sp Q ps b ret D(set_locals _(dec_clock s))w vs kx kr M W eq_refl _ C r t k Run Nt K).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Lemma YUB r t k j kx kb kn kr:outcome r t k kx kb kn kr ->k=j ->outcome r t j kx kb kn kr.
Proof. intros H<-;exact H. Qed.
Lemma Yhsm r(u:state 64 F)x old k kx kb kn kr:outcome r u k kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr ->outcome r(set_locals(res_var(locals u) (x,old))u)k kx kb kn kr.
Proof.
destruct r as[[]|];cbn[outcome];try exact(fun H=>H);intros(l&w' &E&W&H).
all:exists(drop_name x l),w';split;[apply Yhsd;exact E|split;[exact W|exact H]].
Qed.
Lemma paid_eq n j k:Yix n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Ltac here W:=pay W;rewrite ?N.add_0_r.
Ltac bad E W Hx:=injection E as<- <-;here W;exact Hx.
Ltac use_ev V H H1:=match type of V with eval ?s ?e=Some ?v=>match goal with M:mapped s,E0:env_is s ?l,W0:YND s ?w|- _=>pose proof(Yhsk s l w M E0 W0 e _ v H V)as H1;cbn beta in H1 end end.
Definition rest_ok(R:rest):=forall p(s:state 64 F)e0 w a kx kb kn kr,mapped s ->env_is s e0 ->YND s w ->R p e0 w a kx kb kn kr ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->outcome r t(a+k)kx kb kn kr.
Theorem vc_sound T R:specs_ok T ->rest_ok R ->rest_ok(vc T R).
Proof.
intros Ts Rs;unfold rest_ok;fix IH 1;intros p s e0 w a kx kb kn kr M E0 W0 H r t k E Nt W.
destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];cbn[vc]in H;cbv zeta in H;unfold after in H;try rewrite<-!YhsY in H;try solve[destruct H].
8:exact(Rs _ _ _ _ _ _ _ _ _ M E0 W0 H r t k E Nt W).
all:rewrite YaO in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;here W;exists e0,w;auto.
- destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
destruct(bool_decide _)eqn:Sh;[|bad E W Hx].
rewrite<-YaO in W.
change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(Yaz YA p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[o u]eqn:B;injection E as<- <-.
use_ev V H H1.
apply Yhsm;eapply YUB;[exact(IH p(set_var x v s) ((x,v)::e0)w _ _ _ _ _ M(Yhsb s e0 x v E0)W0 H1 o u j B Nt J)|lia].
- destruct vk;destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;try(bad E W Hx);use_ev V H H1; (destruct(is_valid_value _ _ _ _);[|bad E W Hx]);injection E as<- <-;here W;cbn[outcome set_kvar].
+exists(upd x v e0),w;split;[apply Yhsc;exact E0|split;[exact W0|exact H1]].
+exists e0,(YhsU w x v);split;[exact E0|split;[|exact H1]].
split;[exact(proj1 W0)|intro y;cbn[set_global set_globals globals YhsU wg];rewrite FLOOKUP_UPDATE].
destruct(Yc8 x y),(decide(x=y));try congruence;apply(proj2 W0).
- destruct H as[Hx H].
destruct(eval s d)as[dv|]eqn:D;[|bad E W Hx];use_ev D H H1.
destruct dv as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1.
destruct(eval s e)as[v|]eqn:V;[|bad E W Hx];use_ev V H1 H2.
destruct(mem_stores _ _ _ _)as[m|]eqn:St;[|bad E W Hx].
injection E as<- <-;here W;cbn[outcome].
destruct v as[[u]|vs|nm fs];[|exists e0,(YhsV w m);split;[exact E0|split;[exact(Yhse s w m W0)|exact(H2 m)]]..].
cbn[flatten mem_stores]in St;unfold mem_store in St;rewrite(proj2 M)in St;destruct(classical_dec _)as[Dm|];[|discriminate St].
injection St as<-;exists e0,(stored w c u);split;[exact E0|split;[|exact(H2 Dm)]].
split;[|exact(proj2 W0)];cbn[set_memory memory stored wm].
apply functional_extensionality;intro y;rewrite<-(proj1 W0);unfold combin.UPDATE;destruct(decide _);reflexivity.
- destruct H as[Hx H].
destruct(eval s d)as[dv|]eqn:D;[|bad E W Hx];use_ev D H H1.
destruct dv as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1.
destruct(eval s e)as[v|]eqn:V;[|bad E W Hx];use_ev V H1 H2.
destruct v as[[u]|vs|nm fs];try(bad E W Hx).
destruct(mem_store_byte _ _ _ _ _)as[m|]eqn:St;[|bad E W Hx].
assert(B:YoB c)by(unfold mem_store_byte in St;rewrite(proj2 M)in St;destruct(memory s _);destruct(classical_dec _)as[Dm|];[exact Dm|discriminate St]).
injection E as<- <-;here W;exists e0,(YhsV w m);split;[exact E0|split;[exact(Yhse s w m W0)|exact(H2 B m)]].
- destruct(evaluate(p,s))as[o u]eqn:A;destruct(Yaz YA p s)as[j J].
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s e0 w _ _ _ _ _ M E0 W0 H o u j A No J)as Out.
destruct o as[o|].
+cbn beta iota in W;rewrite<-?YaO,J in W;injection E as<- <-;pay W;refine(YUB _ _ _ _ _ _ _ _(_:outcome _ _(a+YA(Seq p q)+j)_ _ _ _)_);[destruct o;exact Out|lia].
+cbn beta iota in W;rewrite<-?YaO,J in W;destruct(Yaz YA q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &w' &E' &W' &H').
eapply YUB;[exact(IH q u l' w' _ _ _ _ _(YI _ _ _ _ A M)E' W' H' r t h E Nt Hh)|lia].
- destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
use_ev V H H1;destruct v as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1;destruct H1 as[Go Stop].
destruct(bool_decide(c=n2w 0))eqn:Z;cbn[negb]in E,W;rewrite<-YaO in W.
+apply bool_decide_spec in Z;destruct(Yaz YA q s)as[j J];rewrite J in W;pay W.
eapply YUB;[exact(IH q s e0 w _ _ _ _ _ M E0 W0(Stop Z)r t j E Nt J)|lia].
+assert(NZ:c<>n2w 0)by(intro e';apply(proj2(bool_decide_spec _))in e';congruence).
destruct(Yaz YA p s)as[j J];rewrite J in W;pay W.
eapply YUB;[exact(IH p s e0 w _ _ _ _ _ M E0 W0(Go NZ)r t j E Nt J)|lia].
- injection E as<- <-;here W;exists e0,w;auto.
- unfold YgK in W;destruct kind as[[[[k0 x]|] [h|]]|];try(destruct k0);cbn[vc]in H;cbv zeta in H;unfold after in H;try rewrite<-!YhsY in H;try solve[destruct H];destruct H as[Hx H].
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|bad E W Hx].
all:rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|bad E W Hx].
all:destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
all:rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[o u]eqn:B.
all:assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
all:destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
all:pose proof(call_paid T f args s e0 w _ _ vs body ls ret j o u Ts M E0 W0 H Args L B No J)as Out.
all:destruct o as[o|];[destruct o|];cbn beta iota in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;eapply YUB;[exact Out|lia]].
all:destruct Out as(w1&W1&Hy&Out);destruct(negb _);[injection E as<- <-;pay W;eapply YUB;[exact Hy|lia]|].
+destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;(eapply YUB;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]);[|exact Hy].
exists(upd x v e0),w1;split;[apply(Yhsc(set_locals(locals s)u));exact E0|split;[exact W1|exact Out]].
+destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;(eapply YUB;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]);[|exact Hy].
exists e0,(YhsU w1 x v);split;[exact E0|split;[|exact Out]].
split;[exact(proj1 W1)|intro y;cbn[set_kvar set_global set_globals globals YhsU wg set_locals];rewrite FLOOKUP_UPDATE].
destruct(Yc8 x y),(decide(x=y));try congruence;apply(proj2 W1).
+injection E as<- <-;pay W;(eapply YUB;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]).
exists e0,w1;split;[exact E0|split;[exact W1|exact Out]].
+injection E as<- <-;pay W;(eapply YUB;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]).
exists w1;split;[exact W1|exact Out].
- destruct H as[Hx H];unfold YgK in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|bad E W Hx].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|bad E W Hx].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[o u]eqn:B.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(call_paid T f args s e0 w _ _ vs body ls ret j o u Ts M E0 W0 H Args L B No J)as Out.
destruct o as[o|];[destruct o|];cbn beta iota in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;eapply YUB;[exact Out|lia]].
destruct Out as(w1&W1&Hy&Out).
destruct(bool_decide(shape_of v=sh))eqn:Sh;cbn[andb]in E,W;[|injection E as<- <-;pay W;eapply YUB;[exact Hy|lia]].
destruct(bool_decide(shape_of v=ret));[|injection E as<- <-;pay W;eapply YUB;[exact Hy|lia]].
apply bool_decide_spec in Sh;cbn beta iota in E,W;idtac.
destruct(Yaz YA p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Q;injection E as<- <-.
apply Yhsm.
eapply YUB;[refine(Rs p(set_var x v(set_locals(locals s)u)) ((x,v)::e0)w1 _ _ _ _ _ _(Yhsb(set_locals(locals s)u)e0 x v E0)W1(Out Sh)z y h Q Nt Hh);exact(YI _ _ _ _ B M)|lia].
- pay W;rewrite N.add_0_r;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;exact H.
- destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
use_ev V H H1;destruct(_<=? _)%N;[|bad E W Hx].
injection E as<- <-;here W;exists w;split;[exact W0|exact H1].
- injection E as<- <-;here W;exists e0,w;auto.
Qed.
Lemma turn_sound T R e p I kx kb kn kr:specs_ok T ->rest_ok R ->(forall l w a,I l w a ->turn T R e p I l w a kx kn kr) ->forall n(s:state 64 F)a w e0,clock s=n ->mapped s ->env_is s e0 ->YND s w ->I e0 w a ->forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While e p)s=Some k ->outcome r t(a+k)kx kb kn kr.
Proof.
intros Ts Rs Step;induction n as[n JH]using(well_founded_induction N.lt_wf_0);intros s a w e0 Cl M E0 W0 H0 r t k E Nt W.
pose proof(Step _ _ _ H0)as[Hx H];unfold after in Hx,H;rewrite<-YhsY in Hx,H.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
use_ev V H H1;destruct v as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1;destruct H1 as[Go Stop].
destruct(bool_decide(c=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;injection E as<- <-;here W;exists e0,w;exact(conj E0(conj W0(Stop Z))). }
assert(NZ:c<>n2w 0)by(intro e';apply(proj2(bool_decide_spec _))in e';congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C].
cbn[negb andb]in W;destruct(evaluate(p,dec_clock s))as[o u]eqn:B.
rewrite<-YaO in W;destruct(Yaz YA p(dec_clock s))as[j J];rewrite J in W.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(vc_sound T R Ts Rs p(dec_clock s)e0 w _ _ _ _ _ M E0 W0(Go NZ)o u j B No J)as Out.
pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound.
pose proof(YI _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(Yaz YA(While e p)u)as[h Hh].
destruct o as[o|];[destruct o|];cbn[Ykh]in W;cbn[outcome]in Out;try contradiction.
all:try solve[injection E as<- <-;pay W;eapply YUB;[exact Out|lia]].
destruct Out as(l' &w' &E' &W' &I').
rewrite Hh in W;pay W.
eapply YUB;[exact(JH(clock u)ltac:(lia)u _ w' l' eq_refl Mu E' W' I' r t h E Nt Hh)|lia].
Qed.
Theorem goes_sound T n:specs_ok T ->rest_ok(goes T n).
Proof.
intro Ts;induction n as[|n IH];intros p s e0 w a kx kb kn kr M E0 W0 H;[destruct H|].
destruct p;try exact(vc_sound T _ Ts IH _ s e0 w a kx kb kn kr M E0 W0 H).
destruct H as[(I&H0&Step)|(j&J&Pay&Hx&H0&Step)];[exact(turn_sound T _ e p I kx kb kn kr Ts IH Step _ s a w e0 eq_refl M E0 W0 H0)|].
intros r t k E Nt W;pose proof(Pay F s M E0 W0 r t k E Nt W)as Le.
pose proof(turn_sound T _ e p(fun l w _=>J l w) (fun _=>True) (fun _ _ _=>False)_ _ Ts IH Step _ s 0 w e0 eq_refl M E0 W0 H0 r t k E Nt W)as Out.
assert(Bd:a+k<=a+j)by lia;destruct r as[[]|];cbn[outcome]in*;try exact(Hx _ Bd);try contradiction.
- destruct Out as(? & ? &_&_& []).
- destruct Out as(w1&W1&Q);exists w1;split;[exact W1|exact(Q _ Bd)].
- destruct Out as(l1&w1&E1&W1&Q);exists l1,w1;split;[exact E1|split;[exact W1|exact(Q _ Bd)]].
Qed.
End Sound.
End Qds.
Module Qg3.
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
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qbn Qds.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Section Contracts.
Variable F:Type.
Local Abbreviation specs_ok:=(@specs_ok F).
Local Abbreviation spec_ok:=(@spec_ok F).
  Fixpoint distinct(l:list mlstring):bool:=match l with[]=>true|x::r=>andb(forallb(fun y=>negb(Ydc x y))r) (distinct r)end.
Lemma Yhsn(l:env) (f:fmap mlstring(panSem.v 64))x:forallb(fun y=>negb(Ydc x y)) (map fst l)=true ->FLOOKUP(f|++l)x=FLOOKUP f x.
Proof.
revert f;induction l as[|[y v]r IH];intros f H;[reflexivity|].
cbn[map fst forallb]in H;apply andb_true_iff in H as[A B].
change(f|++ ((y,v)::r))with((f|+ (y,v)) |++r);rewrite IH,FLOOKUP_UPDATE by exact B.
destruct(Yc8 x y);[discriminate A|destruct(decide(y=x));congruence].
Qed.
Lemma list_env(l:env) (f:fmap mlstring(panSem.v 64))x v:distinct(map fst l)=true ->assoc x l=Some v ->FLOOKUP(f|++l)x=Some v.
Proof.
revert f;induction l as[|[y u]r IH];intros f D H;[discriminate H|].
cbn[map fst distinct]in D;apply andb_true_iff in D as[A B];cbn[assoc]in H.
change(f|++ ((y,u)::r))with((f|+ (y,u)) |++r);destruct(Yc8 x y)as[->|N0].
- injection H as<-;rewrite Yhsn,FLOOKUP_UPDATE by exact A;destruct(decide(y=y));congruence.
- exact(IH _ B H).
Qed.
Lemma zip_names {A B} (l:list A) (m:list B):length l=length m ->map fst(ZIP(l,m))=l.
Proof. revert m;induction l as[|x l IH];intros[|y m]H;try discriminate H;[reflexivity|cbn;f_equal;apply IH;injection H;auto]. Qed.
Theorem body_ok T n f Sp ps body sh:specs_ok T ->FLOOKUP Yi f=Some(ps,(body,sh)) ->distinct(map fst ps)=true -> (forall vs w kx kr,List.map snd ps=List.map(shape_of(a:=64))vs ->Sp vs w kx kr ->goes T n body(entry_env ps vs)w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr) ->spec_ok f Sp.
Proof.
intros Ts D Nd H ps' body' sh' D' s w vs kx kr M W L Sh S0 r t k E Nt K.
rewrite D in D';injection D' as<- <- <-.
assert(En:env_is s(entry_env ps vs)).
{ intros x v u A U;enough(Q:FLOOKUP(locals s)x=Some v)by congruence;rewrite L;apply list_env;[|exact A];unfold entry_env;rewrite zip_names;[exact Nd|].
rewrite length_map;pose proof(f_equal(@length _)Sh)as Q;rewrite !length_map in Q;exact Q. }
pose proof(goes_sound T n Ts body s _ w 0 _ _ _ _ M En W(H vs w kx kr Sh S0)r t k E Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try exact Out;try contradiction;destruct Out as(l&w' &_&_&Q);exact Q.
Qed.
Lemma YB4(s:state 64 F):YND s {|wm:=memory s;wg:=FLOOKUP(globals s)|}.
Proof. split;reflexivity. Qed.
Theorem goes_work T d p(s:state 64 F)l n:specs_ok T ->mapped s ->env_is s l -> (forall w,YND s w ->goes T d p l w 0(fun k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n)) ->QbT.Ybq s p n.
Proof.
intros Ts M E H r t k Run Nt K.
pose proof(goes_sound T d Ts p s l _ 0 _ _ _ _ M E(YB4 s) (H _(YB4 s))r t k Run Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try exact Out;try contradiction;[destruct Out as(l' &w' &_&_&Q)|destruct Out as(w' &_&Q)|destruct Out as(l' &w' &_&_&Q)];exact Q.
Qed.
  Lemma Yhso(s:state 64 F)xs:exists vs,length vs=length xs/\env_is s(ZIP(xs,vs)).
Proof.
induction xs as[|x xs(vs&L&E)];[exists[];split;[reflexivity|apply Yhsa]|].
exists((match FLOOKUP(locals s)x with Some v=>v|None=>ValWord(n2w 0)end)::vs);split;[cbn[length];congruence|].
intros y v u;change(ZIP(x::xs,_::vs))with((x,match FLOOKUP(locals s)x with Some v=>v|None=>ValWord(n2w 0)end)::ZIP(xs,vs));cbn[assoc].
destruct(Yc8 y x)as[->|D];[intros[= <-] ->;reflexivity|apply E].
Qed.
Theorem Ypa T d p xs n:specs_ok T -> (forall vs w,length vs=length xs ->goes T d p(ZIP(xs,vs))w 0(fun k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n)) ->@Yb1 F YA p n.
Proof.
intros Ts H s r t k M E Nt W;destruct(Yhso s xs)as(vs&L&En).
exact(goes_work T d p s _ n Ts M En(fun w _=>H vs w L)r t k E Nt W).
Qed.
  Definition priced(n:list(panSem.v 64) ->N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=> (forall k,k<=n vs ->kx k) /\forall v w' k,k<=n vs ->P vs v ->kr v w' k.
Definition returns(P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>(forall k,kx k) /\forall v w' k,P vs v ->kr v w' k.
Definition Ye4(n:N):spec:=priced(fun _=>n) (fun _ _=>True).
Lemma Yt8 f ps body sh n:FLOOKUP Yi f=Some(ps,(body,sh)) ->@Yb1 F YA body n ->spec_ok f(Ye4 n).
Proof.
intros D B ps' body' sh' D' s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K;rewrite D in D';injection D' as<- <- <-.
pose proof(B s r t k M E Nt K)as Le;destruct r as[[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|exact(Hr _ _ _ Le I)].
Qed.
Lemma Yhsp f n P:(forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->forall(s:state 64 F)vs,mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->QbT.Ybq s body(n vs)) ->spec_ok f(returns P) ->spec_ok f(priced n P).
Proof.
intros B R ps body sh D s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
pose proof(B ps body sh D s vs M L Sh r t k E Nt K)as Le.
pose proof(R ps body sh D s w vs(fun _=>True) (fun v _ _=>P vs v)M W L Sh(conj(fun _=>I) (fun v _ _ H=>H))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Le);destruct Q as(w' &W' &Pv);exists w';split;[exact W'|exact(Hr _ _ _ Le Pv)].
Qed.
End Contracts.
End Qg3.
Module QcJH.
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
Import QN QT QU Qaa Qbe Qf0 QZ Qae Qad QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QZ Qaa Qad QQ Qae Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV QY Qkb QiP.
Import Base.
Import QmZ QWV QWq Q2y QaX QayL.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QayM.
  Theorem Yhsq {F}(s t:state 64 F)ad tab1 ret:mapped s ->Yn s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n tab1 ->evaluate(Y9X,s)=(Some(panSem.Return ret),t) ->exists(caller fin:state 64 F)tab2 stop,YeLn caller/\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\ reached Y9X s YZ0 caller/\evaluate(YZ0,caller)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yn caller stop/\ w2n tab1+88<=w2n tab2/\w2n tab2+88<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\ YCS caller ad tab1 tab2(Build_record_table 0 32 32 4) /\ exists l1,Yl caller ad 16=Word l1/\w2n tab2+88<=w2n l1<=w2n stop/\YCS caller ad tab2 l1(Build_record_table 8 32 32 4).
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(YeLq s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u&fin1&tab2&P1& (Mu&Hu&Au&AdU&Space1&T1&Keep1) &Tail1&Mem&KA1).
destruct(YeLr u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)as(v&l1&P2& (Mv&Hv&Av&AdV&Space2&T2&Keep2) &Tail2&KA2).
destruct(YeLu v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)as(caller&fin&l2&l3&d1&d2&d3&stop&HA&KA3&P3&Publish&Exit&Mc&AdC&Hc&L1&S1&L2&S2&L3&S3&Keep3&Lists).
assert(T1v:YCS v ad tab1 tab2(Build_record_table 0 32 32 4)).
{ apply(Ye3c u v ad tab1 tab2 tab2 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(T1c:YCS caller ad tab1 tab2(Build_record_table 0 32 32 4)).
{ apply(Ye3c v caller ad tab1 tab2 tab2 0[16;24;32]Mv Mc T1v);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep3;[lia|exact Off]. }
assert(T2c:YCS caller ad tab2 l1(Build_record_table 8 32 32 4)).
{ apply(Ye3c v caller ad tab2 l1 l1 8[16;24;32]Mv Mc T2);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,stop;split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
assert(Cell16:Yl caller ad 16=Word l1).
{ destruct(Lists(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;unfold sourceBase in*;lia))as(((_&Slot&_) &_) &_);exact Slot. }
split;[lia|split;[lia|split;[|split;[exact T1c|exists l1;split;[exact Cell16|split;[lia|exact T2c]]]]]].
intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite Yq in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i[<-|[<-|[<-|[]]]];apply Away;lia.
Qed.
End QcJH.
