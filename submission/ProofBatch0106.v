From Candidate Require Import ProofBatch0054 ProofBatch0086 ProofBatch0096 ProofBatch0080 ProofBatch0089 ProofBatch0006 ProofBatch0000 ProofBatch0002 ProofBatch0066 ProofBatch0081 ProofBatch0077 ProofBatch0047 ProofBatch0011 ProofBatch0055 ProofBatch0003 ProofBatch0105 ProofBatch0073 ProofBatch0046 ProofBatch0098 ProofBatch0034 ProofBatch0001 ProofBatch0076 ProofBatch0045 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0092 ProofBatch0013 ProofBatch0062 ProofBatch0040 ProofBatch0044 ProofBatch0057 ProofBatch0085 ProofBatch0097 ProofBatch0100 ProofBatch0101 ProofBatch0060 ProofBatch0025 ProofBatch0059 ProofBatch0102 ProofBatch0090 ProofBatch0067 ProofBatch0014 ProofBatch0095 ProofBatch0094 ProofBatch0012 ProofBatch0051 ProofBatch0065 ProofBatch0078 ProofBatch0032 ProofBatch0087 ProofBatch0088 ProofBatch0069 ProofBatch0023 ProofBatch0035 ProofBatch0053 ProofBatch0056 ProofBatch0093 ProofBatch0083 ProofBatch0021 ProofBatch0103 ProofBatch0058 ProofBatch0043 ProofBatch0091 ProofBatch0004 ProofBatch0063 ProofBatch0084 ProofBatch0079 ProofBatch0018 ProofBatch0022 ProofBatch0082 ProofBatch0074 ProofBatch0071 ProofBatch0052 ProofBatch0036 ProofBatch0026 ProofBatch0010 ProofBatch0009 ProofBatch0019 ProofBatch0072 ProofBatch0005 ProofBatch0037 ProofBatch0070 ProofBatch0029 ProofBatch0075 ProofBatch0038 ProofBatch0020 ProofBatch0041 ProofBatch0068 ProofBatch0064 ProofBatch0099 ProofBatch0008.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
Module Qbrl.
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
Import QiD QbYo Qas QZ QT QU Qco Qaa QQ Qbu Qab QkB QN Qat Qae QcU Qad.
Import QbrO QbrR Qbrk QaJ FirstDirectRows.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma Yh5a {F}(origin s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b rv:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->Ypz origin s bs tx msg ->Ypz origin t bs tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr E.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
destruct(YgQo s t ev a _ rv Fr M Act S168 Addr E)as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(pinned_frame origin s t bs tx msg Frame).
- intros Pins;apply(pinned_frame origin fin t bs tx msg End).
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Start;exact M).
assert(Pe:Yn entry hp)by(change(Yn(Yj entry)hp);rewrite Start;exact Hp).
assert(Slot:Yl entry msg 152=Word(Yo a))by(change(Yl(Yj entry)msg 152=Word(Yo a));rewrite Start;exact S152).
pose proof(Yh6 s entry hp a(f_equal(@memory 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start)Row)as Re.
assert(Width:w2n(ev+n2w 240)%w+Yaw a<=dimword 64)by(now rewrite Bytes).
assert(Rt:Yak entry bs pl rows n bo arr tx log builder msg fence first)by(exact(YgW s entry _ _ _ _ _ _ _ _ _ _ _ _ RM(f_equal(@memory 64 _)Start)(f_equal(@globals 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start))).
destruct Rt as(h&u&v&w&L).
pose proof L as(H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Gr&_).
unfold Yn in Pe,H;rewrite Pe in H;injection H as<-.
refine(Yh5Y origin entry fin bs pl rows n bo arr tx log builder msg fence first hp u v w a _ _ ret L _ Re(or_introl(conj Hi Width))Me T K V SetCall(pinned_frame origin s entry bs tx msg Start Pins)).
destruct(Yh4z entry bs tx msg u v w msg 152 hp a hp _ Bl Tx W Gr(or_intror(or_intror(conj eq_refl(or_introl eq_refl))))Slot Re)as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
Qed.
End Qbrl.
Module Qbrm.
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
Import QeO QbYv Qbcd QT QU Qan Qah QS3 QQ QbF Qac Qai QJ Qnu QY QaJ QQ6 QN Qat QG QaT QZ Qae QbrO QbrP Qbrh QbrR Qbrk QgY Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yh5b origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ypz origin s bs tx msg ->Ypz origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(Y8D bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(fun x=>Ypz origin x bs tx msg)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init)).
- intros x y R E I;exact(pinned_frame origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&TG&_).
pose proof Kx as(_&item&_&Slot&_).
destruct(Ymj x y 8 "addr" tx(Yo item)addr(proj1 Mx)TG Slot A Mark)as(en&fin&ret0&Tab&Key&V&Entry&Body&Exit).
destruct(Ycu x en bs pl rows n bo arr tx log builder msg fence first Entry R)as(hp&old&fresh&warm&Lay).
destruct(YoZ x en tx 8 20 addr Entry Kx)as(h&q&H&Sq&Tr&Wq&Q).
pose proof Lay as(Ptr&_&_&_&_&_&_&_&_&_&Bl&Tx&Wa&Gr&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
pose proof(proj2 Sq)as Fld;change(Yl(Yj en)tx 8=Word(Yo q))in Fld.
rewrite Entry in Fld;change(Yl x tx 8=Word(Yo q))in Fld.
rewrite(proj2 Slot)in Fld;injection Fld as Same;rewrite Same in Tab.
apply(pinned_frame origin fin y bs tx msg Exit).
refine(Yh5Z origin en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm q addr(n2w 1)ret0 Lay _ Tr Q _ Tab Key V Body(pinned_frame origin x en bs tx msg Entry I)).
+pose proof(Yh4z en bs tx msg old fresh warm tx 8 hp q hp _ Bl Tx Wa Gr(or_intror(or_introl(conj eq_refl(or_introl eq_refl)))) (proj2 Sq)Tr)as L.
destruct L as[L|[(L&_)|L]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
+change(mapped(Yj en));now rewrite Entry.
- intros x y addr v R T Mx(hp&q&H&Sq&Tr&Wq&Q)A Mark I.
refine(Yh5T origin x y bs pl rows n bo arr tx log builder msg fence first addr v R T _ Mx A Mark I).
exists hp,q;exact(conj H(conj Sq(conj Tr(conj Wq(or_intror Q))))).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(Y8n origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry(proj2(Yh53 bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep))Dom I).
Qed.
End Qbrm.
Module Qbrn.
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
Import Qjr QfZ Qbri QEb QbrP QbrR Qdl QbZh QD8 QbiO Qbrm QT QU Qan Qf8 QbF Qai QJ QY Qbh QaJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh5c(origin:S)input ctxt initial k(s t:S)key lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Yak u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")key ->Ycp bs tx msg fence first s key ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ypz origin s bs tx msg ->Tables t/\Ypz origin t bs tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time Pins.
set(R:=fun u:S=>Tables u/\Ypz origin u bs tx msg).
refine(YMw input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I Pins)_ _ _ _ Call).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh51 bs pl rows n bo arr tx log builder msg fence first u w L Frame)) (pinned_frame origin u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YIP u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
split;[exact Post|].
exact(Y8n origin u w bs pl rows n bo arr tx log builder msg fence first Live Post(proj2(Yh53 bs pl rows n bo arr tx log builder msg fence first u w hp Live Post Before Dom Byte(fun a _=>Keep a)))Dom Read).
- intros en last rv At Fr Ad(L&Read)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Visit.
pose proof(proj1 Read)as(Cache&Ix&_).
destruct Key as[Key|Created].
+assert(Mode:Yet en bs tx key).
{ destruct Key as[Low|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first key(conj L(conj Cache Ix))Low)|now left]. }
destruct(Ygo en bs tx key Ix Mode)as(Tx&Bl).
split.
*exact(proj1(YgTK input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L _ L)).
*exact(Yh5W origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L Read).
+destruct(YlJ en bs tx msg fence first key(Yca s en _ _ _ _ _ _(fun X V=>proj1(Ywr s en bs tx msg fence first Fr X V))Created)Ix)as(Tx&Bl).
split.
*exact(proj1(YgoH input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L _ L)).
*exact(Yh5b origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L Read).
Qed.
End Qbrn.
Module Qbro.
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
Import extra.
Import alignment.
Import Ast HostMemory.
Import Qjr QiD Qbrj QbYq Qzv QbiM Qbrl Qbrn QbrR Qdl QbZ Qh0 Qas QT QU Qan Qaa Qf8 QQ Qba Qbu Qac Qai Qaq QJ Qab QY QN SiteTracker QG Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Section WarmRead.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Yh5d origin(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ypz origin x bs tx msg ->Ypz origin z bs tx msg.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Yh5a origin y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygj o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Run(pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
End WarmRead.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yh5e origin input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ypz origin x bs tx msg ->Ypz origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B At Here En Run Bound Old.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YVA h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaK _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygo y bs tx(ev+n2w 240)%w(proj2(proj2 I))(or_introl(conj Hi Fit)))as(Tx&Bl).
exact(Yh5X origin input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))U P Run Bound Sponge _ Tx Bl eq_refl(proj1 I) (pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
Theorem Yh5f origin input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yj h=Yj o ->YcA bs tx msg fence first o ev ->Yaj bs tx ->lreach opcode h site x ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ypz origin x bs tx msg ->Ypz origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YgoA input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
exact(proj2(Yh5c origin input ctxt s0 k y z key lower bs pl rows n bo arr tx log builder msg fence first v D(reached_trans _ _ _ _ _ _ Sys Path)U P(proj1 I)A(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)Key)Sponge Run Bound(pinned_frame origin x y bs tx msg eq_refl Old))).
Qed.
End Qbro.
Module Qbrp.
Import Qc1 Qd4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qbl4 Qbl7 Qbl8 Qbl6 Qbl9 Qdl QE5 Qas QT QeY Qan QaF Qah QaE QQ Qba Qbu Qac Qai Qaq QJ Qab QN SiteTracker QG.
Import QblQ QqS Qb8m Qbl5 QblX QbWw Qbla QbrT QbrV QbrW QbrX QA1 QdZ Qbra Qbrd Qbro Qup.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>YoI s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Context(head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Definition destruct_move_site sys lower:Prop:=forall h site args x body ls rt v z,reached(Yh guestFn_process_unchecked_system_transaction)sys opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->G x ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->G z/\Yr0 x z bs tx msg.
Theorem Yh5g input ctxt s0 k sys t lower root stack ev rec tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysm msg tx s ->YgC s tx ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s ->destruct_move_site sys lower ->G t/\Yr0 s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run PL O BA Low SP Nib OriginHead FP FB Gs Mut.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(Yh5A s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After head cell dir floor packet stop main sys t lower ev rec M(proj1 St)Site Fetch Fr Gap(YcS s ev rec St)Time _ _ Gs Run).
2:{ intros x Old.
destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1 St)))as(ws&item&items&Placed&Gap0&Seed&Prefix).
destruct(Old ws item items Placed Gap0 Seed Prefix)as(_&_&_&_&hp&o&f&w&Lay&_).
exists hp,o,f,w;exact Lay. }
intros h site f args x body ls rt v z Hit Eq Name At Here(Gx&Old)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Yfyu start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
assert(Post:G z/\Yr0 x z bs tx msg).
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- split.
2:{ intros R;exact(Yh5d s bs pl rows n bo arr tx log buf msg fence first x h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call(conj R(fun _ _=>eq_refl))). }
exact(Yh5E s bs pl rows n bo arr tx log buf msg fence first Before After head h x z cell dir floor packet stop root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low ltac:(lia)Gx).
- split.
2:{ intros R;exact(Yh5e x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh At Here En Call Bound(conj R(fun _ _=>eq_refl))). }
exact(Yh5H input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq At Here En Call Old Packet PL O BA Low SP Nib OriginHead Gx).
- split.
2:{ intros R;exact(Yh5f x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh Eq Loc Order At Here En Call Bound(conj R(fun _ _=>eq_refl))). }
exact(Yh5F input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old Packet PL O BA Low SP Nib OriginHead Gx).
- exact(Mut h site args x body ls rt v z Hit Eq At Here Gx Old En Call Bound).
- exact(Yh5K input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old FP FB Gx).
- exact(Yh5N input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old FP FB Gx). }
split;[split;[exact(proj1 Post)|]|exact(proj2 Post)].
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Ygsy s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(Ygsw input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(Ygsx input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Ygtd input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygtl input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygto input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qbrp.
Module Qbrq.
Import Qc1 Qd4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QfZ Qdl Qas QT QU Qan Qvo Qah QaE Qf8 QQ Qai QJ QN Qc5 Qat QG QaT QWt QA1 Qbjh Qbjp QdZ.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Theorem Yh5h input ctxt s0 k head cell dir floor packet stop sys y z v lower bs pl rows n bo arr tx log buf address msg fence first lo items key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let R:=fun x=>YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)y ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybu y bs pl rows n bo arr tx log builder msg fence first ->Ya y(strlit "addr")key ->Ycp bs tx msg fence first y key ->R y ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder R Sys Path U P Run Bound Sponge Before After(Tables&Ix&_)A Key Rows PL O BA Low SP Nib OriginHead Gy.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Key as[Sep|New].
- assert(Mode:Yet y bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key(conj Tables Ix)Small)|now left]. }
destruct(Ygo y bs tx key Ix Mode)as(Kp&Kb).
exact(Ygqc input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v D M0 Sys Path U P Gy PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(YlJ y bs tx msg fence first key New Ix)as(Tx&Bl).
refine(proj1(Ygqm input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior& (rn&State) &Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qbrq.
Module Qbrr.
Import Qc1 Qd4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qju QbYb QbZd QbYY QbiP QfZ QbiR QblL QblM Qbl4 Qbg4 Qbl6 QTg Qe5 Qdl QbYX QbZh QD8 QbZ QE5 QWt QblO QDl QEU Qas QT QDz QU QcK Qan Qah Qtt QmG QaE QQ QbF Qba Qf2 Qac Qai QdF Qaf QJ QbR QY QN Qc5 QG Qaz Qbz Qak QFq QbMu Q1B Qbl5 Qaj QaG QA1 Qbrq Qbrb QbWw Qup QdZ.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import Qup QbrO QbrR QbrP Qbrn Qbh QaJ Qab.
Lemma Yh5i {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak x bs pl rows n bo arr tx log builder msg fence first ->Yak y bs pl rows n bo arr tx log builder msg fence first ->Yh4v x y bs tx msg ->memaddrs y=memaddrs x ->Yr0 x y bs tx msg.
Proof.
intros Rx Ry Peers D R.
exact(Y8n x x y bs pl rows n bo arr tx log builder msg fence first Rx Ry Peers D(conj R(fun _ _=>eq_refl))).
Qed.
Theorem Yh5j head cell dir floor packet stop ev input ctxt initial k sys origin en fin value lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/Yci en bs tx msg fence first sender) -> (Ycv bs recipient \/Yci en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YF origin ev ->Yge origin bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G en -> (forall u last rv key,reached move en(Yh guestFn_modify_state_commit)u ->Step u ->R u ->G u ->Ya u(strlit "addr")key ->Ycp bs tx msg fence first u key ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return rv),last) ->G last/\Yr0 u last bs tx msg) ->G fin/\Yr0 en fin bs tx msg.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap G Ev Packet PL O BA LowFloor SP Nib OriginHead FP FB Ge Commit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(Q:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->G y).
assert(LiftG:forall x,mapped x ->G x ->Q x).
{ intros x Mx Gx y Same Dom Byte.
refine(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte _ _ _ Gx).
- intros;now rewrite(f_equal snd Same:globals y=globals x).
- now rewrite(f_equal snd Same:globals y=globals x).
- intros;now rewrite(f_equal fst Same:memory y=memory x). }
set(P:=fun x=>Yr0 en x bs tx msg/\ Q x/\ Step x/\ R x/\ YKT en x bs tx msg fence first).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qju.YbV origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->QbR.Ya1 start ws).
{ intros ws item Prefix;destruct Layout as(w&row&_&W&_&_&_&C&_).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin ->G fin/\Yr0 en fin bs tx msg)by(intros(E&Qf&_);exact(conj(Qf fin eq_refl eq_refl eq_refl)E)).
apply Done.
apply(Ygta en fin P value M(conj(YAX en en bs tx msg eq_refl)(conj(LiftG _ M Ge)(conj Initial(conj Live(Yrx en en bs tx msg fence first eq_refl eq_refl eq_refl))))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Replay&Qx&Old&Tables&Word);split.
{ refine(YBX en x y bs tx msg Replay _).
exact(Yh5i x y bs pl rows n bo arr tx log builder msg fence first(proj1 Tables) (proj1(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)) (Yh4x x y bs tx msg(f_equal fst Same)Domain Byte)Domain). }
split.
{ intros z A B C;exact(Qx z(eq_trans A Same)(eq_trans B Domain)(eq_trans C Byte)). }
split.
{ apply(Ygss origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YAB en x y bs tx msg fence first Word(Yrx x y bs tx msg fence first Same Domain Byte)).
- intros x(_&_&_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My(Replay&Qx&Old& (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ pose proof(YIP x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Frame)as Post.
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(YBX en x y bs tx msg Replay(Yh5i x y bs pl rows n bo arr tx log builder msg fence first Tables Post(proj2(Yh53 bs pl rows n bo arr tx log builder msg fence first x y hp Tables Post Ptr Dom Byte(fun a _=>Below a)))Dom)). }
split.
{ apply(LiftG _ My).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
refine(proj1(Yh5L head cell dir floor packet stop start origin x y ev bs pl rows n bo arr tx log buf address msg fence first lo kb(fun _ _=>False)hp top Ev After Layout Packet Old Ptr Pt Al Span Dom Byte _ _ _ Mx FP FB(Qx x eq_refl eq_refl eq_refl))).
- intros name Hit;apply Keys;destruct Hit as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros b len Bad;contradiction.
- intros a Small _;exact(Below a Small). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+exact(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YAB en x y bs tx msg fence first Word(conj _(Yv4 x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y7i x y tx msg hp top Ptr Pt(proj1 Span)Dom Byte(marked_links x tx Links)_).
exact(YgQ5 x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Replay&Qx&Old&Tables&Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yd0 x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya0 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ycv bs key \/Yci z bs tx msg fence first key)).
{ destruct(YLI en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\YKT z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YP6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+exact(conj(YgTE input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz) (YZ4 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YgoJ input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ refine(YBX en x y bs tx msg Replay _).
intros Rx.
exact(proj2(Yh5c x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved(proj1 Tz)Addr Safe Sponge Run Time(pinned_frame x x z bs tx msg eq_refl(conj Rx(fun _ _=>eq_refl))))). }
split.
{ pose proof(path_mapped _ _ _ _ Map Visit)as Mz.
apply(LiftG _(YI _ _ _ _ Run Mz)).
destruct(Ygsr origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Ev)as(ws&item&items&Placed&Gap&Seed&Prefix).
exact(Yh5h input ctxt initial k head cell dir floor packet stop sys z y v lower bs pl rows n bo arr tx log buf address msg fence first lo items key D Sys(reached_trans _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time Sponge Before After Tz Addr Safe(proj1(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item items Placed Gap Seed Prefix))PL O BA LowFloor SP Nib OriginHead(Qx z eq_refl eq_refl eq_refl)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
exact(YgtY input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key D Sys(reached_trans _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YAB en x y bs tx msg fence first Word(YAB x z y bs tx msg fence first(Yrx x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Replay&Qu&Old&Ready&Word)Run.
assert(Lift:forall key,Ycv bs key \/Yci en bs tx msg fence first key ->Ynu tx key \/Yci u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(YgoM en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
assert(Addr:exists key,Ya u(strlit "addr")key/\Ycp bs tx msg fence first u key).
{ destruct(YId en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key&A&Read).
pose proof(path_mapped _ _ _ _ M Seen)as Mu.
destruct(Commit u last rv key Seen Old Ready(Qu u eq_refl eq_refl eq_refl)A Read Run)as(Gl&Repl).
split;[exact(YBX en u last bs tx msg Replay Repl)|].
split.
{ exact(LiftG _(YI _ _ _ _ Run Mu)Gl). }
split.
{ pose proof(Ym2 en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct(Yk9 origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
exact(conj New(YAB en u last bs tx msg fence first Word Upper)).
Qed.
End Qbrr.
Module Qbrs.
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
Import Qno QbjQ QA1 Qbja Qbgg QT QU Qap QmG QaE QQ Qba QJ QY QN QG Qbjb QfZ Qbjw Qbk4 Qbk7 Qac Qbk2 Qup.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh5k input ctxt s0 k head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->reached QG.entry_call start(Yh guestFn_modify_state_commit)en ->G en ->Live en ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yaj bs tx -> (Ycv bs key \/Yci en bs tx msg fence first key) ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return rv),fin) ->G fin/\Yr0 en fin bs tx msg.
Proof.
intros D start G Live Map Site Ge Le PL Before After Output Array Floor Order Sep Ke Run.
pose proof(path_mapped _ _ _ _ Map Site)as Me.
refine((fun result=>conj(proj1(proj1 result))(proj2(proj2(proj2(proj2(proj2(proj1 result))))))) (commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)en fin key rv Me Ge Le Ke Run _ _)).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:Ycv bs key \/Yci x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right;exact(Yca en x bs tx msg fence first key ToJournal K0)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(Ygqw start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Lx Ready PL Before After Output Array Floor Slot T K V Here Eval)as(Gy&Ly&Regions&Records).
destruct(YgqC start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v Map Lx Before After ltac:(cbn;tauto)Slot T K V Here Eval)as(Safe&Replay&Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(YHs x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx&Lx&_).
refine(Ygr2 input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v D Mx(reached_trans _ _ _ _ _ _ Site Hit)Gx Lx PL Before After ltac:(lia)Array ltac:(lia)Order Eval _ _).
+intros a b Ma Ga La K Ev.
exact(clear_mark head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Ma Ga La After Order K Ev).
+intros a b r tab q Visit _ Ga La Sl T K Ev.
exact(YgrG start head a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r Map Ga La PL Before After Output Array Floor Sl T K Visit Ev).
Qed.
End Qbrs.
Module Qbrt.
Import Qc1 Qd4.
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
Import QBo QiD Qbl4 Qbl6 Qzv QFg QE4 Qdl QbZ QE5 Qbrr Qbrs QA1 QbWw QaG QdZ Qh0 QfK QeA Qas QT Qag QU Qaw Qan QaF QaW Qah Qa6 QmG QaE QvZ Qcd Qbd QQ Qba Qac Qai Qdf Qaf Qaq Qsi QJ Qab Qaj QY QN Qc5 SiteTracker QG Qaz Qbz.
Import Qbl5 Qup.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh5l input ctxt s0 k head cell dir floor packet stop ev sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycv bs recipient ->Step en ->YF origin ev ->Yge origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\Yr0 en t bs tx msg.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Ev Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &limit& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(Yh5j head cell dir floor packet stop ev input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0 Ev Packet PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead FP FB Ge _).
intros u last rv key Seen Su Ready Gu A Read Run.
destruct(Ygsr origin block pl rows n bo arr tx j buf address msg fence first lo start ev kb Layout Packet Ev)as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior& (rn&State) &Fl) &_).
refine(Yh5k input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop msg fence first address key rv D M(reached_trans _ _ _ _ _ _ Pro Seen)Gu _ PL Before BeforeTx Out BA Low Order Read A Run).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.
Theorem Yh5m input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe boot pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC boot))YaF ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Yr0 x z bs tx msg.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Packet L0 PL Out BA Low SP Nib OriginHead FP FB Gx.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yd0 s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgoF input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(Yh5l input ctxt initial k head cell dir floor packet stop ev start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Layout U P Call Bound(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)SR)RR(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old) (proj1(proj1(proj1(proj2(proj2 B)))))Packet L0 PL Out BA Low SP Nib OriginHead FP FB(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))as(Gz&E).
exact(conj Gz(YBX x y z bs tx msg(YAX x y bs tx msg eq_refl)E)).
Qed.
End Qbrt.
Module Qbru.
Import QnM.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QmW Qbl5 Qblb Qb8m QbWw QbgI QE5 Qas QT Qan QaF QaG Qzs QaE QoL QQ QaH Qai QJ QY QN QG QbrN Qbrp Qbrt QA1 QqS QdZ QbU8 Qup.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh5n cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\Yr0 s t bs tx msg.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.
intros L0 PL Out BA Low SP Nib FP FB Gs.
destruct Read as(Loc&Marks&_).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(B:QiD.Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))). }
refine(Yh5g s bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout B(Loc ev E)Order Fetch Call PL ltac:(lia)BA ltac:(lia)SP Nib(YjX input ctxt s0 k sys driver head D Root Path)FP FB Gs _).
intros h site args x body ls rt v z Hit Eq A Here Gx Old En Run Bound.
destruct(Yfyu start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
exact(Yh5m input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Root U P Before After(Qac.path_mapped _ _ _ _ M Root)Site Fetch B(Loc ev E)Order Floor Time Init Journal Hit Eq A Here En Run Bound Old Good L0 PL Out BA Low SP Nib(YjX input ctxt s0 k sys driver head D Root Path)FP FB Gx).
Qed.
Theorem Yh5o cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs.
exact(proj1(Yh5n cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)).
Qed.
End Qbru.
Module Qbrv.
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
Import QN Qap Qb2 QoL Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaJ Qb9E QjU QZ QnJ Qbv QcF QaD Qat Qajt Qiq.
Lemma Yh5p {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->YbF s msg ->YMT s bs tx msg ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya9 s child rec ->Ybi s child msg ->Yvr bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache&Idx&Aa&Ak)Fr Low Gap St Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
pose proof Order as(OL&OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &Wa&_);change(Yl s msg 152=Word(Yo a))in WordA.
destruct BindB as((_&WordB) &Wb&_);change(Yl s msg 160=Word(Yo b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' &Sa&Ta);destruct(Ak hp H)as(b' &Sb&Tb).
assert(a'=a)by(apply(Yba s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Yba s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:load_table(memory s)msg 152=Yo a)by(change(theWord(Yl s msg 152)=Yo a);now rewrite WordA).
assert(B:load_table(memory s)msg 160=Yo b)by(change(theWord(Yl s msg 160)=Yo b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L&_);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia)) (conj(YdB9 s hp a child RA Floor)(YdB9 s hp b child RB Floor))))))).
Qed.
End Qbrv.
Module Qbrw.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QiD Qbru Qb8m QbU8 QbWw QbNm QA1 QbRJ Qiq Qbif QbgI Qbrv QE5 Qas Qb2 QZ QT Qan QaF Qaa QaG Qzs QaE QoL QQ QaH Qac Qai Qct QJ Qbv QY QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh5q cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s -> (exists ev rec,Ya9 t ev rec) ->Yvr bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.
intros L0 PL Out BA Low SP Nib FP FB Gs(ev2&rec2&Stack).
destruct(Yh5n cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)as(Gt&Replay).
destruct(Replay(YRL s bs pl rows n bo arr tx log builder msg fence first Joint))as(Post&Pins).
destruct Read as(Loc&Marks&_).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(B:QiD.Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))). }
destruct(Ygop input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P(path_mapped _ _ _ _ M Root)Site Fetch B(Loc ev E)Order Floor Time Layout Orders Marks(proj1(proj1 Good)ev E)Call)as(_&Et&Rt&Saved).
pose proof Stack as(Et' &Rt' &_).
unfold YF in Et,Et';rewrite Et in Et';injection Et' as<-.
rewrite Rt in Rt';injection Rt' as<-.
refine(Yh5p t ev rec bs pl rows n bo arr tx log builder msg fence first(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt) (proj1(proj1(proj2 Gt)))Post Fr Lo Sep Stack _).
assert(Cells:forall i,i=168 \/i=176 ->Yl t ev i=Yl s ev i).
{ intros i I;unfold Yl;apply Saved;split.
- right;destruct I as[->| ->];auto.
- pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold Ybi,load_table;unfold Yl in Pins,Cells.
rewrite(Cells 168(or_introl eq_refl)),(Cells 176(or_intror eq_refl)), (Pins 152(or_introl eq_refl)),(Pins 160(or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qbrw.
Module Qbrx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfa QVo Qgu QZ QT QU QoG Qaa Qap QaG QaV Qbo QQ Qbc Qfx QJ Qab QN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Theorem Yh5r {F} root(start s t:state 64 F)ev msg target r(P:state 64 F->Prop):reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YH ev -> (w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->Yl s ev 112=Word msg ->Yl s msg 32=Word target -> (forall x,P x ->YF x ev) -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall stmt x y o fuel,Yeo(effect_function YcN fuel)stmt=true ->mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaX o ->P y) -> (forall mid en z v,evaluate(YrS,s)=(None,mid) ->Yj en=Yj mid ->reached root start(Yh guestFn_get_account)en ->Ya en(strlit "addr")target ->P en ->evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yah r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YrS,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Phrase YrS s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good||contradiction. }
pose proof(Phrase YrS s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yl mid ev 112=Word msg).
{ unfold Yl;rewrite(YfZh s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid msg 32=Word target).
{ unfold Yl;rewrite(YfZh s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YF3]balance_tail)in*.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YF3])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZi mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YF3](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(Getter mid en z v Fee eq_refl GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as<- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YI _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yip(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End Qbrx.
Module Qbry.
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
Import QVo QbFs Qlu Q7y QfZ QEb QbhQ Qbgi Qbrx QZ QT Qkq Qan Qaa Qah QrX QmG Qf8 QaV QtB QdJ QdE QQ Qwm Qba Qbu Qbc QeU Qac Qai QJ QaU QY QN Qkc QG QMy QdB Qaj Qs6 QP6 QbD QdU Qjr.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem Yh5s input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yb7 h tx -> (Ycv bs target \/Yci h bs tx msg fence first target) ->let P:=fun s=>Yad s ev/\rj_inv h ev rec tail l bs tx msg fence first s/\ Yff s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target Fields TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(Yh5r body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Buf&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yem x y ev(f_equal(@Yx _)F)Buf)|].
refine(conj(Ykm x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))_)).
exists a,b;exact(proj2(YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))).
- intros stmt x y o fuel Check Mx(Buf&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(Ytd stmt x y ev rec fuel o Check Mx Fr(conj St Buf)Call Flow))|].
refine(conj(YuY x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(Ysa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))_)).
exists a,b;exact(proj2(YtG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)).
- intros mid en z v Fee Eq Site Key(Buf&J&Ix&a&b&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Keep:(forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q) ->Yad z ev).
{ intro High;apply(YjP en z ev).
- exact(Yua en z _(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit)))Get _(or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold Yl;unfold Yn8 in I.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact Buf. }
destruct TK as[Sep|TK].
{ assert(Mode:Yet en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split.
{ apply Keep;intros q Hi Top.
exact(Y7G input ctxt s0 k en z v q sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit) (proj1 L)_ Kp Key Sp Top Hi U V Get(N.le_trans _ _ _ Time T)). }
split.
+exact(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+destruct(YfZf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(Iz&Lz).
split;[exact Iz|exists a,b;exact Lz]. }
destruct Live as(_&J0&Ix0&_).
assert(FieldsE:Yb7 en tx).
{ apply(Yic h en tx Fields).
intros spec I;pose proof(YDh spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yt0 YrS h mid ev rec 2%nat None eq_refl Ms Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:Yfz h en bs tx msg fence first).
{ apply(YvD h mid en _ _ _ _ _ Eq).
apply(YgMa YrS h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr(proj1(proj1(proj1 J0)))Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(YTV h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YlJ en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(YgjU input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&LinkedZ&_&Protected&Pass&Marks&Words).
pose proof(Ygm2 en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
exact(conj(Keep(proj1(Protected sp Sp))) (conj Jz(conj Iz LinkedZ))).
Qed.
End Qbry.
Module Qbrz.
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
Import QbU8 Qiq QbgI Qbry QbTN Qas QZ QT Qkq Qaw Qan QaF QaG Qah QtB QQ QaH Qba Qbu Qbc Qac Qai QJ QY QN QG QdB QbD Qab.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import Ast HostMemory.
Theorem Yh5t input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yb7 s tx ->Yfn bs tx msg fence first s ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yvr bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Yvr bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder Sys Path Hit U V Time Floor Order Fields Read Fund(Ix&e&r0&a&b&_&Lo&_& ((E&R&_) &L))Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M(Qaw.Yaa guestAst _ s0 D)U V Sys Path Hit Time Fund)as(_&_&root&stack&ev&rec&tail&l&N&X&C&Buf).
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof St as(Ev&Cur&_).
unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
rewrite Cur in R;injection R as<-.
refine(YgDr main sys s t 71 ev rec bs pl rows n bo arr tx log builder msg fence first a b(or_introl eq_refl)At Fetch Ms Fr Lo Gap(conj(conj St Ix)(conj St L))_ Call).
intros h y r Site Eq((_&Ih) &_&Lh)Run Good.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(Xh&Rh&_).
destruct(proj1(Yox bs tx msg fence first s h Eq Read)ev(proj1(proj1(proj1 Xh))))as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 Lh)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fh:Yb7 h tx).
{ apply(Yic s h tx Fields);intros spec I;unfold Yl;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). }
assert(Bh:Yad h ev)by(change(Yad(Yj h)ev);rewrite Eq;exact Buf).
destruct(Yh5s input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target D Sys Site U V Time Floor Order N Lim Ptr Tgt Fh TK(conj Bh(conj(conj Xh(conj Rh(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh)))))Run Good)as(_&Jy&Iy&aa&ak&Ly).
pose proof(proj1(proj1(proj1 Jy)))as Sy;split;[exact(conj Sy Iy)|exists aa,ak;exact(conj Sy Ly)].
Qed.
End Qbrz.
Module Qbs0.
Import Qoa QbSh QbSI Qvo QbRL Qaa Qs7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QbSg QmB QbSG Qiq QcE Qas Qkq Qgp Qhh Qb1 QdM QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QaG QbD Qah Qcj QtB Qbp QaP QQ QaH Qbu Qb7 Qac Qai Qay QoY QlP QJ Qab Qaj Q6B Qey QY QN QG Qao Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.
Lemma Yh5u {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yvr bs pl rows n bo arr tx log builder msg fence first s ->Yg9V s bs tx msg fence first.
Proof.
intros(((Tables&_) &_) &_).
exists(YS bs pl rows n bo arr tx log builder fence first).
split;[exact Tables|];split;left;left.
- right;right;right;right;right;split;reflexivity.
- right;right;right;left;left;left;split;reflexivity.
Qed.
Lemma Yh5v input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in(forall root stack ev rec tail l u,YaC(dec_clock x)ev rec tail ->reached QG.entry_call start Yz en ->nested_frames root stack((ev,rec)::tail) ->rj_inv en ev rec tail l bs tx msg fence first en ->Yad en ev ->evaluate(Yz,en)=(None,u) -> (rj_inv en ev rec tail l bs tx msg fence first u/\Yad u ev) /\ Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u/\ (tail=[] \/forall items,YbN en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->exists kept,YbN u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo kept/\ forall q,List.In q kept ->List.In q items)) ->Head y/\Yb4 start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof Live as(Rd&_&_).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first Nest eq_refl(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen&Cen&_).
assert(Buf:Yad en ev).
{ destruct Bx as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
pose proof(fun u Site=>Body root stack ev rec tail l u Cs Site Nest(conj Xen(conj Cen(fun a _=>eq_refl)))Buf)as Effects.
split.
2:{ apply(YgAu input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E&R&_).
change(YaE en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
destruct(Effects u Site Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer). }
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(Ym9(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Effects u Site Call)as(((Xu&Cu&Ob) &_) &Owned&Rows).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(Yib u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(YfR u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yeu(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfX5 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YZa start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(Yh5u u _ _ _ _ _ _ _ _ _ _ _ _ Owned)). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(YmQ y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9a u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
intros parent prev I.
destruct(Ymh _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:Yp3 en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yq in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Y54 en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I))as Back.
destruct Rows as[->|Keep];[contradiction|].
pose proof(Yg9a(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(proj2(proj2 Live)ev rec tail Cs))as Init.
destruct(YN6 en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Init parent prev I))as(items&R0&Clear).
destruct(Keep items R0)as(kept&R1&Sub).
apply(Y8k u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo kept R1).
intros r Ir b len c k' Alloc;exact(Clear r(Sub r Ir)b len c k'(Back b len Alloc)).
Qed.
Lemma Yh5w input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in(forall root stack ev rec tail l u,YaC(dec_clock x)ev rec tail ->reached QG.entry_call start Yz en ->nested_frames root stack((ev,rec)::tail) ->rj_inv en ev rec tail l bs tx msg fence first en ->Yad en ev ->evaluate(Yz,en)=(None,u) -> (rj_inv en ev rec tail l bs tx msg fence first u/\Yad u ev) /\ Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u/\ (tail=[] \/forall items,YbN en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->YbN u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items)) ->Head y/\Yb4 start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
refine(Yh5v input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Run.
destruct(Body root stack ev rec tail l u Cs Site N J Buf Run)as(Packet&Read&Rest).
split;[exact Packet|split;[exact Read|]].
destruct Rest as[Nil|Keep];[now left|right].
intros items R;exists items;split;[exact(Keep items R)|auto].
Qed.
End Qbs0.
Module Qbs1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QiD QbFs Qiq QbTV QbTN Qs6 QZ QT Qkq Qan QaF Qaa QP6 QbD Qah QrX Qf8 QaV QtB QdJ QdE QyM QQ Qba Qbu QeU Qac Qai QJ QaU Qab Qaj QY QN Qkc QbFu QG QdU Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem Yh5x input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yet en bs tx target) ->let P:=fun s=>Yad s ev/\rj_inv h ev rec tail l bs tx msg fence first s/\ Yff s bs pl rows n bo arr tx log builder msg fence first/\ Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(YfZj body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Buf&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yem x y ev(f_equal(@Yx _)F)Buf)|].
exact(conj(Ykm x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Buf&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(Ytd stmt x y ev rec fuel o Check Mx Fr(conj St Buf)Call Flow))|].
exact(conj(YuY x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(Ysa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(YtG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Buf&J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yet en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(Yddw en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split.
{ apply(YjP en z ev).
- exact(Yua en z _(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit)))Get _(or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold Yl;unfold Yn8 in I.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
refine(Y7G input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit) (proj1 L)_ Kp Key Sp _ _ U V Get(N.le_trans _ _ _ Time T)).
all:try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
- exact Buf. }
split.
+exact(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(YfZf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
Theorem Yh5y input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (forall h,reached main sys body h ->Yj h=Yj s ->w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yet en bs tx target) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yad s ev ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) -> (rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev) /\ Yvr bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
split.
2:{ exact(YgDs input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b D Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call). }
refine(YgER main sys s t root stack ev rec tail l 71 bs tx msg fence first(or_introl eq_refl)At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
assert(Bh:Yad h ev)by(change(Yad(Yj h)ev);rewrite Eq;exact Buf).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
destruct(Yh5x input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b D Sys Site U V Time Floor Order N Lim Ch Th(TK h Site Eq) (conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)))Run Good)as(By&Jy&_).
exact(conj Jy By).
Qed.
End Qbs1.
Module Qpw.
Import QbWq Qaz QbWQ QbWI QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbdz QmB Qiq Qbs0 QcE Qas QT Qan QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qah Qcj Qzs QoL Qbp QaP QQ QaH Qb7 Qac Qai Qay QlP QJ QY QN QG Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.
Import Qbs1 QfY Q3i Qeb.
Definition Yh5z(s t:state 64 HostMemory.HostMemory)j bs tx:Prop:= ~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ((w2n b=49 \/w2n b=63 \/w2n b=59) \/w2n b=60 \/ (w2n b=71/\selfbalance_ready(Ybp(YaZ s)pc)bs tx)).
Lemma Yh60 input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->YlF x ->Yh5z(dec_clock x)y j bs tx ->Head y/\Yb4 start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After KeyGap Past On Step Time Head Live Bx W(Ix0&W0&_)Meter(NC&pc&b&Pc&Fetch&Kind).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(Yh5w input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
destruct(Y35 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yfo x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
destruct Kind as[Kind|[Copy|(Code&Ready)]].
{ destruct(Ygcc input ctxt s0 k sys en u(w2n b)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Buf Fetch Call)as(A&B).
refine(conj A(conj B _)).
right;intros items Rows.
exact(YgKo input ctxt s0 k sys en u(w2n b)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak first(n2w 0)address lo items D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call). }
{ unfold w2w in Fetch;rewrite Copy in Fetch.
destruct(YgEU input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D(proj1(Ysc x en Meter eq_refl))Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call)as(A&B).
refine(conj A(conj B(or_intror _))).
intros items Rows.
exact(YgLd input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak first(n2w 0)address lo items D(proj1(Ysc x en Meter eq_refl))Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call Before KeyGap After Rows). }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
pose proof(Yh5y input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak D Sys Here U P TimeSys Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo J Ix L Buf Fetch Call)as Out.
refine(conj(proj1 Out)(conj(proj2 Out)(or_intror _))).
intros items Rows.
refine(YgKf input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak first(n2w 0)address lo items D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt _ Lo J Ix L Rows Fetch Call).
intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption].
Qed.
End Qpw.
Module Qbs2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qb56 QbTG QbTF Qpg QbSh QbSf Qas QdM Qco QaF QaG QbD QaE QtB QQ Qbu Qzh Qbc QJ Qey QN QG Qae Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Lemma Yh61 {F}(start en u:state 64 F)root stack ev rec tail l op bs tx msg fence first hp:mapped start ->reached QG.entry_call start Yz en ->160<=op<=164 ->eval en Yar=Some(ValWord(n2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yad en ev ->YZ en ->YeD en ->YgDS en ->Yn en hp ->w2n hp<=scratchStart ->evaluate(Yz,en)=(None,u) -> (rj_inv en ev rec tail l bs tx msg fence first u/\Yad u ev) /\ YgDQ en u ev rec hp(YgDN hp).
Proof.
intros M Site Range Fetch Men N X C Buf Arena Ready Scratch Ptr Hi Call.
pose proof(YgDT en ev rec tail l hp X Ptr Hi Scratch)as Storage.
destruct(Ywc en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
split.
- exact(YgDV start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Storage M Site Range Fetch Men N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
- exact(YgDR start en u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Men N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
Qed.
Lemma Yh62(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo en op:mapped start ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ en ->(forall ev,YF en ev ->Yad en ev) ->160<=op<=164 ->YeD en ->YgDS en ->YgAr start bs pl rows n bo arr tx log buf address msg fence first lo op en.
Proof.
intros M Before After Arena Buf Range Ready Scratch u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
pose proof(YVB en u _ Men Bn(YgDM op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Witness as(Pw&Rpe&Pfx&Pk).
pose proof Rpe as(hp&_&_&_&H&A&Max&_).
destruct(Yh61 start en u root stack ev rec tail l op bs tx msg fence first hp M Site Range Bn Men Nest Xen Cen(Buf ev(proj1(proj1(proj1 Xen))))Arena Ready Scratch H Max Call)as(((Xu&Cu&Ob) &_) &_&Bs&Ts&Keep&_&stop&Top&Al&Span).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
exact(YHm en u bs tx msg fence first hp stop Pw Rpe H Top Al Span Bs Ts Dom Be Keep).
- intros parent prev I Back Live.
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp stop Live H Top Al Span Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply J;cbn;tauto].
+intros a _;exact(Keep a).
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
End Qbs2.
Module QpA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSg Qpg Qbs2 Qeb QmB QbSf QcE Qkq Qaw Qb1 QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QaG Qah Qcj QaE Qbp QaP QQ QaH Qbc Qai Qcc Qay QJ QY QN QG Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Lemma Yh63 input ctxt s0 k lower head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in eval en Yar=Some(ValWord(w2w b)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->160<=w2n b<=164 ->YlF x ->YgDS en ->Head y/\Yb4 start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Before After Range Meter Scratch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Yme start x Yce lower M(Yaa guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
pose proof(proj1(Ysc x en Meter eq_refl))as Ready.
split.
- apply(YgAt start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
refine(Yh62 start bs pl rows n bo arr tx log buf address msg fence first lo en _ M Before After Arena _ Range Ready Scratch).
destruct Bx as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
intros ev Act;change(YF x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as<-;exact Buf.
- apply(YgAu input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf Fe Gap.
destruct Live as((Full&C) &_).
destruct(proj1 Full)as(ev&rec&tail&root&stack&X&N&Spill&_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first N eq_refl(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(proj1(proj1 Xa))as(E&R&_).
change(YaE en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof Ca as(owns& (hp&_&_&_&Ptr&_&Hi&_) &_).
destruct(Yh61 start en u root stack ev rec tail l(w2n b)bs tx msg fence first hp M Site Range Fetch Men N Xa Ca Buf Ba Ready Scratch Ptr Hi Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer).
Qed.
End QpA.
Module Qbs3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA Q1E QbW1 Qhr QcD Qov Qas Qag QZl QaF QQ Qac QJ Qab Qaxc QN Qau QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YPa start(Yj x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Lemma Yh64(a b:state 64 F):mapped start ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 64)) ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a ->evaluate(Yz,a)=(None,b) ->C a ->C b.
Proof.
intros Ms Site Fetch(ev&rec&ca&cb&Fr&Low&Gap&St&_)Body Cache kb Key.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
assert(K:FLOOKUP(globals a)YeE=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,a) (proj1 M)eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record& (h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&_).
assert(h=hp)by(change(Yn a h)in H;change(Yn a hp)in P;unfold Yn in H,P;rewrite H in P;injection P;auto).
subst h.
pose proof Layout as(_&_&_&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Max.
destruct(YgKF start a b ev rec(n2w 64)bs Ms Site ancestor_byte_checked Fetch Fr Low Gap St Bs ltac:(lia)Body)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yn b hp)by(unfold Yn;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(Yjd(Yj a)(Yj b)hp hp ws item R(N.le_refl _)_ D B _).
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Body).
+intros c len q Seg Fit;apply W.
*specialize(Record c len Seg);unfold YR2,YU,YD in*;lia.
*pose proof(Yl7(Yj a)hp ws item L R c len Seg)as(_&_&End).
unfold YD in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YgKG(Yj a)(Yj b)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Outside Bound;apply W;[exact Outside|lia].
Qed.
End Cache.
End Qbs3.
Module Qbs4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qio QgA QbW5 Qov Qas Qag QaF Qah Qa6 QazD Qzs Qyf Qlb QQ Qbc Qac QJ Qab QN Qau QG Qaz Qbz QgP QbEZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Local Example tload_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import ListNotations.
Theorem Yh65 input ctxt s0 k a out bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 92)) ->Ym3 bs pl rows n bo arr tx log builder msg fence first a ->evaluate(Yz,a)=(None,out) ->YPa start(Yj a)bs pl rows n bo arr tx log builder msg fence first ->YPa start(Yj out)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder D start Site Fetch(ev&rec&ca&cb&Fe&Low&Gap&St&Rp&_)Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Rp as(hp0&_&_&_&Hp0&Al&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
destruct(YM5 input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
destruct(YfTB input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap St Kb Sk KF SF Call)as(_&Keys&Wint).
refine(YgKM start bs pl rows n bo arr tx log buf msg fence first a out M Call(fun key I=>Keys key(in_or_app _ _ _(or_introl I)))_).
intros key ws item hp old fresh warm Bind Work(_&SK&KB&_)Ready Layout x End Cell.
rewrite Kb in Bind;injection Bind as<-.
pose proof Layout as(_&_&Max&_);change(w2n Yy)with scratchStart in Max.
apply Wint;[|lia].
destruct Cell as[(c&len&Seg&C)|Cell].
{ specialize(SK c len Seg);specialize(KB c len Seg).
unfold YU in KB,SK;unfold YD in C;unfold YWy;lia. }
pose proof(YKF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Below.
split;[right;lia|].
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YD in C;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply Qio.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YU in Away;lia.
Qed.
End Qbs4.
Module Qbs5.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qbc QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa3 Qap QbD Qar QgA QaG Qb1 Qkh QaF Qab QfW Qfp.
Import Ql5 BBCopy Qae Qlb.
Import Qan.
Import QbW5 QfY Qov Qp9 Qau.
Theorem Yh66 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ynd s v ->w2n YG<=w2n bs ->QYS.Y7Y s ->mapped s ->YZ s ->YaE s ev rec ->Yad s ev ->eval s Yar=Some(ValWord(n2w v)) ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->evaluate(Yz,s)=(None,t) ->YPa start(Yj s)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YPa start(Yj t)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Decl start Site Kind Sponge Kready M A X Buf Fetch(child&r&a&b&Fr&Lo&Gap&St&L)Call.
pose proof(proj1 X)as(E&R&_&Bank);pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Ptr&Align&Lim&_).
destruct(YgEV input ctxt s0 k s t v ev rec hp Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call)as(_&Keys&Interval).
refine(YgKM start bs pl rows n bo arr tx log buf msg fence first s t M Call Keys _).
intros kb world item top olds new hot _(Room&_)_ Cache Layout q End Cell.
pose proof(proj1 Layout)as P;change(Yn s top)in P.
unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
apply Interval;[|exact End].
destruct Cell as[(c&len&Seg&Cell)|Cell].
- unfold YD in Cell;destruct Seg as[(-> &_)|Seg];[lia|].
destruct Cache as(_&_&_&Before&Ready).
pose proof(YuG _ _ _ Ready _ _ Seg);lia.
- pose proof(YKF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
Qed.
End Qbs5.
Module Qbs6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qfa QiD QbFs QbIR QbNc QbWS QbWR QD4 QYN Qju QbIQ QbIM Qas Qgu QT QU Qkq QoG Qaw Qan Qaa Qc0 Qah QrX Qf8 QaV Qbo QtB QdE QQ QbF Qba Qbu Qfx Qac Qai Qct QJ QbR Qec Qab Qaj QY QN Qkc QG Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem Yh67 input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YbV h ws item kb bs pl rows n bo arr tx log builder msg fence first -> (forall en z v,ext=true ->reached main sys(YCV ext)en ->evaluate(YCV ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->YZ en ->Ya en(strlit "addr")(ev+n2w 240)%w -> (exists aa ak,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en) ->YbV en ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV z ws item kb bs pl rows n bo arr tx log builder msg fence first) ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Ya9 t ev rec/\YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Work C0 Ext Run Good Low.
assert(Move:forall x y:state 64 HostMemory.HostMemory,Yj y=Yj x ->Ya9 x ev rec/\YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ya9 y ev rec/\YbV y ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros x y Eq(St&C);exact(conj(YiU x y ev rec(f_equal(@Yx _)Eq)St) (YcV x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq C)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YgKq ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)as[(Done&Saved&_)|(u1&l1&_&S1&M1&B1&C1&_&_&_&R1&F1)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l1 t F1)].
destruct(YgKt ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&C2&_&_&A2&_&R2&F2);apply(Move l2 l1 F2).
destruct(YgKr ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ _ r C2 Ms S2 B2 R2 Good)as[(Done&Saved&_)|(u3&l3&c&S3&M3&B3&C3cache&_&_&Loc3&R3&F3)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l3 l2 F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ split;[exact(proj1(Ysa chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Lf))|].
exact(Yfvn ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf C3cache). }
pose proof(Yfvn ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I C3cache)as C4cache.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "c")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgL0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")ws item kb M4(conj N(conj I4(conj LF4(proj2 IS4))))C4cache A4 C4 E5)as C5.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&_&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxh ext)=Some([(strlit "addr",One)],(YCV ext,YRe ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(Yxh ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yip(Yxh ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Move last l3 Ft).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YCV ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
pose proof(YcV u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Cz:YbV z ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ destruct ext.
- exact(Ext en z v eq_refl Site Body ltac:(lia)Arena5 Kaddr(ex_intro _ aa(ex_intro _ ak Ben))Cen).
- assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
exact(Yfvl input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Body ltac:(lia)Work Sponge _ Kp Kb Kaddr Cen). }
assert(Post:exists a1 b1,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(YffO input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
destruct Ben as(_&_& (_&Len) &Hen).
destruct(YfZf input ctxt s0 k sys en z(ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(YaK _ _ _ N)as((_&Gap&_) &_);lia)Body)as(Hz&Lz).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1&b1&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(Ygj h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)as B6.
pose proof(proj1(proj1(proj2(proj2 B6))))as St6.
split.
- exact(proj1(proj1(proj2(proj2(YOx h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct M6 B6 Tail Lf))))).
- exact(Yfvn ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf(YcV z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)).
Qed.
End Qbs6.
Module Qbs7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qbs6 QD4 QbWg QbTN Qov QT Qag Qkq QZl Qan QaF Qah QrX QtB QdJ QdE QQ Qba Qbu Qbc QeU Qac Qai QJ QaU Qab QY Qaxc QN QJ8 QG QbWd QV9 Qap Qad Qaa.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem Yh68 input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->YPa start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->YPa start(Yj t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YDf)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
assert(K:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcV t(Yj t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(YgLM main sys s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first Byte At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YcV(Yj s)h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct Kind as[->|[->| ->]].
- exact(Yh67 input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 ltac:(intros en z v E;discriminate E)Run Good Ty).
- exact(Yh67 input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 ltac:(intros en z v E;discriminate E)Run Good Ty).
- refine(Yh67 input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 _ Run Good Ty).
intros en z v _ AtCode Body Low _ Addr(aa&ak&_&_&_& (RM&CacheCode&Idx) &_)CacheEn.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(YgLI input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys AtCode U V Low Floor Work CacheEn RM CacheCode Idx Order Addr Hi Fit Body).
Qed.
End Qbs7.
Module Qbs8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QbWe QbWf QD4 QbWg Qju QbTT QbTU Q7W Qov QT Qag Qkq QZl Qan QaF QaG QbD Qah QrX QaV QtB QdJ QdE QQ Qba Qbu Qbc QeU Qac Qai Qct Qaq QJ QaU QbR Qab Qaj QY Qaxc QN QG QdU.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem Yh69 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Ya1 start ws ->YbV h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya9 y ev rec/\YbV y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Work Cache Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgLJ input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D Sys Site Time Order Bh Live Floor U V Work Cache Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9I h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgEQ h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgLL u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r ws item kb Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiU last y ev rec(f_equal(@Yx _)Frame)St)(YcV last y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cl)).
Qed.
Theorem Yh6A input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->YPa start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->YPa start(Yj t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(K:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcV t(Yj t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(YgLM main sys s t 60 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 8)At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YcV(Yj s)h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yem s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
exact(Yh69 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Work Ch0 Run Good).
Qed.
End Qbs8.
Module Qjv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA Qhr QcD QbTY QmW Qiq Qov Qo5 Qas QT QsM Qdz Qag QKF QU QZl QaF FrameIterationWork Qa3 Qap QbS Qt4 Qbp QeR QaP QQ QAA QaH Qb7 Qac QaC Qb4 Qct Qaf QJ QbR Qab QoP Qb6C QY Qaxc QN Qau QG Qae Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YPa start(Yj x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Lemma Yh6B(a b:state 64 F)ev rec(op:word 8):mapped a ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 a ev rec ->Ye6 a op ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->C a ->C b.
Proof.
intros M Fr Low Gap St Price Fetch Body Cache kb Key.
assert(K:FLOOKUP(globals a)YeE=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,a) (proj1 M)eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record& (h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&_).
assert(h=hp)by(change(Yn a h)in H;change(Yn a hp)in P;unfold Yn in H,P;rewrite H in P;injection P;auto).
subst h.
destruct(YH0 a b ev rec hp op Price Fetch M Fr Low Gap St H Max Body)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yn b hp)by(unfold Yn;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(Yjd(Yj a)(Yj b)hp hp ws item R(N.le_refl _)_ D B _).
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Body).
+intros c len q Seg Fit;apply W.
pose proof(Yl7(Yj a)hp ws item L R c len Seg)as(_&_&End).
unfold YD in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(Ysg(Yj a)(Yj b)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Cell;apply W;exact(YuH(Yj a)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout q Cell).
Qed.
Definition Yh6C(head:state 64 F)cut(pending:state 64 F ->word 8 ->Prop):Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->cut<clock b ->Y11 head a b ->~Yev3 a -> ~Ya b(strlit "go")(n2w 0) ->C a ->C b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->Y11 head a b ->~Ye6 a op ->pending a op ->C a ->C b).
Theorem Yh6D head cut:mapped head ->(cut<clock head ->Yam Yap(Ydf head)=true ->C head) ->Yh6C head cut(fun _ _=>True) -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) ->forall x,Qbp.driver_prefix head x ->cut<clock x ->reached driver head Yce x/\(Yam Yap x=true ->C x).
Proof.
intros Mh Seed(Finish&Other)Warm x Past.
induction Past as[|u v Past IH On Iter];intro Bound.
- split;[apply Yaxn|exact(Seed Bound)].
- destruct(Yfo u On)as(w&Guard&NZ&Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At&Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
intro Again.
assert(Origin:forall a b,Yj a=Yj(dec_clock u) ->Yj b=Yj v ->clock b=clock v ->Y11 head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On).
destruct(YbN6 driver head _ v(YN _ _(proj1 Mh)_ _ Inside)Inside Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(Yfo _ Again)as(ww&Test&Pos&_).
pose proof(YcJ(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
change(C fin).
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl));[|exact Go|unfold YPa;rewrite Frame;exact Live].
intros(Kind&Clean);apply Go.
assert(Epi:forall ep,evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid).
{ destruct Clean as[Ok|(z&Snap&Count)];intro ep;[exact(YdCm mid ep(YN _ _(proj1 Mh)_ _ Site)Ok)|exact(YdD1 mid ep z(YN _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(Yeup mid fin Done Epi Kind End)as(ep&Same&Exit).
exact(YbMy ep fin Exit).
+set(a:=Ybp(YaZ(dec_clock u))pc)in*.
destruct(YVI a out Body)as(op&Fetch).
change(C out).
destruct(classic(Ye6 a op))as[Price|No].
*destruct(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock u)a eq_refl(Warm u Past On ltac:(exact(N.lt_trans _ _ _ Bound Strict))))as(ev&rec&ca&cb&Fr&Lo&Gap&Stack&_).
exact(Yh6B a out ev rec op(path_mapped _ _ _ _ Mh Site)Fr Lo Gap Stack Price Fetch Body Live).
*exact(Other a out op Site Fetch Body Bound(Origin a out eq_refl eq_refl eq_refl)No Logic.I Live).
Qed.
End Cache.
Theorem Yh6E start head cut bs pl rows n bo arr tx log buf address msg fence first lo:mapped head ->(cut<clock head ->Yam Yap(Ydf head)=true ->YPa start(Yj head)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yh6C start bs pl rows n bo arr tx log buf msg fence first head cut(fun _ _=>True) ->YgFI start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Seed Past Steps x y en u P On Run Next Time _ _ _ _.
pose proof(evaluate_clock _ _ _ _ Run)as Lt;change(clock y<=clock x-1)in Lt.
refine(proj2(Yh6D start bs pl rows n bo arr tx log buf msg fence first head cut M Seed Steps _ x P ltac:(lia))On).
intros z Q G T;destruct(Past z Q G T)as(_&_&_&Warm&_);exact Warm.
Qed.
Import Qf3 Qbs3 QbW5 Qbs4.
Import Qbs5 QfY QeD Qeb QeJ QbD Qar Qb1 Qai Qcc Qcj Qan Qmq.
Import HostMemory.
Import Qbs7 QbWg QbJ QTa Qzs Qkq QaG.
Import Qbs8 QbU9 BBCopy.
Definition Yh6F(a:state 64 HostMemory.HostMemory)bs tx(v:N) := (v=49 \/v=63 \/v=59) \/v=60/\YeD a \/v=71/\selfbalance_ready a bs tx.
Definition Yh6G a bs tx msg fence first v:=Yh6F a bs tx v \/160<=v<=164/\YgHN a bs tx msg fence first.
Definition Yh6H(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first head cut:=Yh6C start bs pl rows n bo arr tx log buf msg fence first head cut(fun a op=>List.In(w2n op)Yf2/\ w2n op<>60/\ ~Yh6G a bs tx msg fence first(w2n op)).
Theorem Yh6I input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=cut ->Yrj head(cut+1) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YbY head bs ws item ->Ya1 start ws ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yh6H start bs pl rows n bo arr tx log buf msg fence first head cut ->YgFI start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start M Base Sponge U P Le Meter Sys Path TimeSys Cache Work Past Steps.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mh.
refine(Yh6E start head cut bs pl rows n bo arr tx log buf address msg fence first lo Mh _ Past _).
2:{
destruct Steps as(Finish&Other);split;[exact Finish|].
intros a b op At Fetch Run Time Origin No _.
pose proof Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(Past pre Prefix On ltac:(lia))as(((Full&Own) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buf&_) &Index&Warm&_).
pose proof(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)a Frame Warm)as Live.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path At))as Site.
destruct(classic(Ylf op))as[Ar|Ar].
- exact(YgKN bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k a b op D M Site Ar Fetch Live Run).
- destruct(classic(w2n op=64))as[B|B].
+unfold w2w in Fetch;rewrite B in Fetch.
exact(Yh64 start bs pl rows n bo arr tx log buf msg fence first a b M Site Fetch Live Run).
+destruct(classic(w2n op=92))as[T|T].
*unfold w2w in Fetch;rewrite T in Fetch.
exact(Yh65 input ctxt s0 k a b bs pl rows n bo arr tx log buf msg fence first D Site Fetch Live Run).
*destruct(classic(Ynd a(w2n op)))as[Mem|Miss].
2:{ destruct(classic(Yh6G a bs tx msg fence first(w2n op)))as[Account|Rest].
2:{ apply(Other a b op At Fetch Run Time Origin No);split.
2:{ split;[|exact Rest]. intro Copy;apply Rest;left;right;left.
exact(conj Copy(proj1(Ysc pre a(Meter pre Prefix On ltac:(lia))Frame))). }
destruct(YgEY a _ Miss(YgBh a op Ar B T No))as[Writer|(_&Bad)];[exact Writer|].
exfalso;exact(proj2(proj2(Ysc pre a(Meter pre Prefix On ltac:(lia))Frame))_ Bad). }
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(Own ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(proj1(proj1 Xa))as(E&R&_).
destruct Account as[Account|(Range&Logs)].
2:{ pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Path)(Yck head pre Prefix))as Visit.
pose proof(Yme start pre Yce lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(A:YZ a)by(change(YZ(Yj a));rewrite Frame;exact Arena).
assert(F:Yad a ev)by(change(Yad(Yj a)ev);rewrite Frame;exact Buf).
pose proof(proj1(Ysc pre a(Meter pre Prefix On ltac:(lia))Frame))as Span.
exact(YgHP start a b root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first M Site Range Fetch N Xa F A Span Logs Run). }
destruct Live as(child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
pose proof(YNW(dec_clock pre)a _ _ _ _ _ _ _ _ _ _ _ _ Frame Index)as Ix.
unfold w2w in Fetch;destruct Account as[Kind|[(Code&Span)|(Code&Ready)]].
{ exact(Yh68 input ctxt s0 k sys a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Kind Sys(reached_trans _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
{ rewrite Code in Fetch.
assert(Buffer:Yad a ev)by(change(Yad(Yj a)ev);rewrite Frame;exact Buf).
exact(Yh6A input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Span Buffer Sys(reached_trans _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
rewrite Code in Fetch;destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
exact(YgLN input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak D Sys(reached_trans _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Path)(Yck head pre Prefix))as Visit.
pose proof(Yme start pre Yce lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Fr:Yj a=Yj pre)by exact Frame.
assert(A:YZ a)by(change(YZ(Yj a));now rewrite Fr).
assert(E:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Fr).
assert(F:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Fr).
unfold w2w in Fetch.
exact(Yh66 input ctxt s0 k a b(w2n op)ev rec bs pl rows n bo arr tx log buf msg fence first D Site Mem Sponge(YVU start a M Base Site) (path_mapped _ _ _ _ M Site)A E F Fetch Live Run).
}
intros Bound On.
destruct(Past(Ydf head) (prefix_entry head)On Bound)as(_&_&_&Warm&_).
destruct(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock(Ydf head))head eq_refl Warm)as(ev&rec&ca&cb&_&_&_&_&L).
exact(YgEj input ctxt s0 k sys driver head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item D Sys Path Cache Work(proj1 L)).
Qed.
End Qjv.
Module Qbs9.
Import QaI Qaz Qov Qpw Qo5 Qpp QaE Qpv QpA Qpg QoZ Qps QT QmF Qpr Ql2 Qpz QgZ QlL QU Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qbc QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa3 Qar Qai Qcj QY Qiq QmW QgA QaG Qkh QaF Qab QfW Qfp.
Import Ql5 BBCopy.
Import Qan QfY Qeb Qf3 QeJ Qa2 QnA QeU QoP Qb4 QmB QcE Qbp Qb7 Qcm Qao Qay QaP QbS Qam Qee Qgm.
Import ListNotations.
Import QeD Qjv Qcr QbR.
Definition Yh6J:list N:=YgF1.
Lemma Yh6K v:List.In v Yf2 ->v<>49 ->v<>59 ->v<>60 ->v<>63 ->List.In v Yh6J.
Proof.
intros W A B C D.
assert(T:forallb(fun x=>existsb(N.eqb x)(49::59::60::63::Yh6J))Yf2=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)T v W)as In;apply existsb_exists in In as(u&U&E).
apply N.eqb_eq in E;subst u;destruct U as[<-|[<-|[<-|[<-|U]]]];congruence||assumption.
Qed.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Ym3 HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>Yff x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (Yvr(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition Yh6L(head:state 64 HostMemory.HostMemory)lower:Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->clock b=lower ->Y11 head a b ->~Yev3 a -> ~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->clock b=lower ->Y11 head a b ->RH a ->~Ynd a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) -> (160<=w2n op<=164 ->~log_ready a bs tx msg fence first) -> (~Ylf op ->w2n op<>64 ->w2n op<>92 ->~Ydf7 a op ->~Ye6 a op ->List.In(w2n op)Yh6J -> (forall ev,YF a ev ->Ybw a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->~Yf6n a op ->~Ye6 a op ->List.In(w2n op)Yh6J ->W b)).
End Residual.
Section JointSteps.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Earlier:=(YAK start head bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yh6M {F}(s t:state 64 F)j bs pl rows n bo arr tx log buf address msg fence first lo:Prop:= ~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ let en:=Ybp(YaZ s)pc in eval en Yar=Some(ValWord(w2w b)) /\160<=w2n b<=164/\(YgDS en \/YgDi en bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yh6N(start head:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=lower ->YlF x ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YgEm(dec_clock x)y j ->~Yh6M(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo -> ~Yh5z(dec_clock x)y j bs tx ->Head y/\Yb4 start y).
  Lemma Yh6O cut a b:Earlier cut ->Y11 head a b ->cut<clock b ->Yvr bs pl rows n bo arr tx log builder msg fence first b.
Proof.
intros Past(pre&next&Prefix&On&Run&Active&_&Frame&Eq&_)Strict.
destruct(Past next(Qbp.prefix_next head pre next Prefix On Run)Active ltac:(lia))as(_&_&Ix&Warm&_).
exact(Y35 bs pl rows n bo arr tx log builder msg fence first(dec_clock next)b Frame(conj Ix Warm)).
Qed.
Definition Yh6P(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut+1 ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgFG(dec_clock x)y j bs tx ->YDk y base/\YGX x y credit.
  Definition Yh6Q(start head:state 64 HostMemory.HostMemory)cut bs pl rows n bo arr tx log buf msg fence first:=forall x y en u,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut+1 ->reached YR(dec_clock x)Yz en ->eval en Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YPa start(Yj x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Definition Yh6R lower:Prop:=forall cut,lower<=cut ->Earlier cut -> (Yrj head(cut+1) -> (Yh6Q start head cut bs pl rows n bo arr tx log buf msg fence first \/Yh6H start bs pl rows n bo arr tx log buf msg fence first head cut) /\ Yh6P start head cut bs tx) /\ (Yrj head cut ->Yh6N start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\ Yh6L bs pl rows n bo arr tx log builder msg fence first head cut).
Definition Yh6S lower:Prop:=YgEa start head bs pl rows n bo arr tx log buf address msg fence first lo lower \/Yh6R lower.
Theorem Yh6T lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped start ->base_addr start=n2w sourceBase ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (exists n,YBo 1 head=Some n/\n<=30000002) -> (forall ev,YF head ev ->YdU head ev) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n bs -> (exists ws item,YbY head bs ws item/\Ya1 start ws) ->Yh6R lower ->forall cut,lower<=cut ->Earlier cut ->Yrj head cut.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge(ws&item&Init&Workspaces)Steps.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose(CacheAt:=fun c=>YgFI start head c bs pl rows n bo arr tx log buf msg fence first).
assert(MeterAt:forall cut,lower<=cut ->Earlier cut ->meter_steps head(cut+1) ->CacheAt(cut+1) ->meter_steps head cut/\CacheAt cut).
{ intros cut Le EarlierAt Advances Older.
assert(Prev:Yrj head(cut+1))by exact(YgBm head(cut+1) (YgBk head Meter Aligned)Advances).
destruct(proj1(Steps cut Le EarlierAt)Prev)as(Cases&Pending).
assert(Next:YgFH start head cut bs tx).
{ intros x y Prefix On Run Active Time Bank Arena base credit Live Cap j Work Kind.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
- exact(Pending x y Prefix On Run Active Eq Bank Arena base credit Live Cap j Work Kind).
- destruct(Advances x y Prefix On Run Active ltac:(lia)base credit Live Cap)as(remaining& (Gas&Align) &Bound).
split;[exact Align|intros e _ _ _ _;exists remaining;auto]. }
assert(Cache:YgFI start head cut bs pl rows n bo arr tx log buf msg fence first).
{ destruct Cases as[Done|Rest].
- intros x y en u Prefix On Run Active Time.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+exact(Done x y en u Prefix On Run Active Eq).
+exact(Older x y en u Prefix On Run Active ltac:(lia)).
- rewrite Equal in B0,M,Root,Sys,Rest,U,P,EarlierAt,Workspaces|- *.
exact(Yh6I input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower Decl M B0 Sponge U P Le Prev Sys Path TimeSys Init Workspaces EarlierAt Rest). }
split;[|exact Cache].
assert(StepAt:YgBo start head cut).
{ assert(Block:forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YgBx x).
{ intros x Pr On Time;destruct(EarlierAt x Pr On Time)as((_&Owned&_) &_).
exact(YgCU x bs tx msg fence first Owned). }
rewrite Equal in B0,M,Root,Sys,Cache,Next,U,P,EarlierAt,Workspaces|- *.
exact(YgEp input ctxt s0 k head cut Decl M Root Block(YgEt input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo Decl M Root Sponge U P Le EarlierAt(YgF3 input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo Decl M Sys Path TimeSys Sponge U P Le EarlierAt(YgF7(set_clock k s0)head cut bs pl rows n bo arr tx log buf address msg fence first lo M Root EarlierAt(YgFE input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo Decl M B0 Sys Path TimeSys U P Journal After EarlierAt(YgFJ input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo Decl M B0 Sys Path TimeSys U P EarlierAt Cache Next)))))). }
pose proof(YgBp start head lower cut M B0 Root U P Le(fun x Pr On Time=>proj1(proj2(EarlierAt x Pr On Time)))StepAt)as Transition.
exact Transition. }
intros cut Le EarlierAt.
assert(Go:forall d c,clock head<=c+d ->cut<=c ->meter_steps head c/\CacheAt c).
{ induction d as[|d IH]using N.peano_ind;intros c Span High.
- split.
+intros x y Prefix On Run Active Time.
pose proof(Yas _ _ _ _(Yck head y(Qbp.prefix_next head x y Prefix On Run)));lia.
+intros x y en u Prefix On Run Active Time.
pose proof(Yas _ _ _ _(Yck head y(Qbp.prefix_next head x y Prefix On Run)));lia.
- destruct(IH(c+1)ltac:(lia)ltac:(lia))as(Adv&Cache).
refine(MeterAt c ltac:(lia)_ Adv Cache).
intros x Prefix On Time;exact(EarlierAt x Prefix On ltac:(lia)). }
exact(YgBm head cut(YgBk head Meter Aligned) (proj1(Go(clock head)cut ltac:(lia) (N.le_refl _)))).
Qed.
Theorem Yh6U lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped start ->base_addr start=n2w sourceBase ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (exists n,YBo 1 head=Some n/\n<=30000002) -> (forall ev,YF head ev ->YdU head ev) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n bs -> (exists ws item,YbY head bs ws item/\Ya1 start ws) ->Yh6S lower ->YgEa start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge Seed[Direct|Steps];[exact Direct|].
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
intros cut Le EarlierAt.
pose proof(Yh6T lower input ctxt s0 k sys Decl Equal M B0 Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge Seed Steps cut Le EarlierAt)as Past.
destruct(proj2(Steps cut Le EarlierAt)Past)as(Packet&Finish&Dispatch).
split;[|split].
2:{ intros a b At Done Run Time Origin Other Go Live.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
- exact(Finish a b At Done Run Eq Origin Other Go Live).
- exact(Yh6O cut a b EarlierAt Origin ltac:(lia)). }
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y(Qbp.prefix_next head x y Prefix On Eval)Active ltac:(lia))as(Sep&Buf&_);exact(conj Sep Buf). }
destruct(Yfo x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock y<=clock x-1)in T.
pose proof(Past x Prefix On ltac:(lia))as Bound.
destruct(classical_dec(Yh6M(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo))as[(NC&pc&b&Pc&Fetch&Range&Scratch)|Other].
{ rewrite Equal in U,P,Root,Head,Bank|- *.
destruct Scratch as[Scratch|Prepared].
2:{ exact(YgDj input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Range After Bound Prepared). }
exact(Yh63 input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Before After Range Bound Scratch). }
destruct(classical_dec(Yh5z(dec_clock x)y j bs tx))as[Account|Rest].
{ pose proof(proj2(proj2(EarlierAt x Prefix On ltac:(lia))))as Joint.
rewrite Equal in U,P,Sys,Head,Bank|- *.
exact(Yh60 input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Sys Path TimeSys Sponge Before After KeyGap Prefix On Eval ltac:(lia)Head Bank Work Joint Bound Account). }
refine(Packet x y j Prefix On Eval Active Eq Bound Head Bank Work _ Other Rest).
destruct Pending as[Cleanup|(No&pc&b&Pc&Fetch&NE&NS&Kind)];[now left|].
right;split;[exact No|];exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]].
destruct Kind as[Hit|(_&Bad)];[exact Hit|].
exfalso;exact(proj2(proj2(Ysc x(dec_clock x)Bound eq_refl))_ Bad).
- intros a b op At Fetch Run Time Origin Live No A D B C Self.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
2:{ destruct(Yh6O cut a b EarlierAt Origin ltac:(lia))as(Ix&Warm).
split;intros;assumption. }
pose proof Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(Ysc pre a(Past pre Prefix On ltac:(lia))Frame)as(Copy&_&Safe).
assert(Not60:w2n op<>60)by(intro H;exact(C H Copy)).
assert(Classify:YgEX a(w2n op) ->List.In(w2n op)Yh6J).
{ intros[W|(_&Bad)];[exact(Yh6K _ W A B Not60 D)|exfalso;exact(Safe _ Bad)]. }
destruct(classical_dec(160<=w2n op<=164/\log_ready a bs tx msg fence first))as[(Range&Ready)|Other].
{ destruct(YgDa start head lower cut bs pl rows n bo arr tx log buf address msg fence first lo a b op M B0 U P Root Le EarlierAt Past At Fetch Run Time Origin Live Range Ready)as(I&W).
split;intros;assumption. }
destruct(Dispatch a b op At Fetch Run Eq Origin Live No A D B Not60 Self(fun Range Ready=>Other(conj Range Ready)))as(I&W).
split;[intros Ar H J K L R;exact(I Ar H J K L(Classify R))|intros Ix Ar H J K L R;exact(W Ix Ar H J K L(Classify R))].
Qed.
End JointSteps.
End Qbs9.
Module QbsA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QE5 QD4 Qov Qas QZl Qbp Qa3 QaP QaH QJ QZ.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import QN Qab.
Local Opaque evaluate Yi guestAst.
Lemma layout_head_cache(start x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb:FLOOKUP(globals x)YeE=Some(ValWord kb) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YPa start(Yj x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Key(ws&item&L&Work&_&Placed&_&Prefix&Gap&_)k K.
change(FLOOKUP(globals x)YeE=Some(ValWord k))in K;rewrite Key in K;injection K as<-.
exists ws,item;split;[exact Work|split].
2:{ exact(YcV x(Yj x)ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl Prefix). }
intros b len[(-> & ->)|Seg].
- destruct Placed as(beg&last&Min&tab&bound&kinds&live&child&Slot&End&_).
pose proof(proj1 Prefix)as(hp&_&_&_&_&_& (_&Ptr) &_&Below&_).
unfold Yl in Ptr;rewrite Slot in Ptr;injection Ptr as ->;left;lia.
- destruct(Gap bs 80 b len(or_introl(conj eq_refl eq_refl))Seg);[now right|now left].
Qed.
End QbsA.
Module QbsB.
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
Import QZ QT Qag QU QTf QgH QK5 Qcu QaF QbQ Qap QaG QaV QQ Qbc Qay Qbr Qct QJ Qab Qgz QN QJ8 QbFv Qao Qa2 Qge Qc9 QfP.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
  Lemma Yh6V {F}(x z:state 64 F)ev rec err rv:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->empty_word x ->Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur(empty&Empty)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycr _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yl x ev 64)as[reg]eqn:R;destruct(Yl x ev 192)as[spill]eqn:S;destruct(Yl x ev 184)as[spent]eqn:P.
pose proof(Yfl x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Yfl x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybw;rewrite R,S.
exact(YayP x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.
Lemma Yh6W {F} (op:N) (Kind:List.In op YfZl)main(start a out:state 64 F)ev rec:Ya9 a ev rec ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->let Q:=fun y:state 64 F=>spendable y ev<=spendable a ev/\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in(forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj a ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->spendable y ev<=spendable a ev) ->evaluate(Yz,a)=(None,out) ->YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\spendable out ev<=spendable a ev.
Proof.
intros Live Site Fetch M Fe Gap Q Body Call.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[unfold spendable,Ybw,Yl;now rewrite(f_equal(@memory 64 _)SF:memory y=memory x)|].
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj a ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Ywi op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Ywi op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&Cz&_);exact(conj Ez(conj Cz Wz)).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
split;[unfold YF;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ez|].
split;[rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Cz|].
change(spendable(Yj out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _(Yh6V entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec)Qz).
Qed.
End QbsB.
Module QbsC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import QbSw QlL Qeb QZ Qgp Qhh Qee Qc8 Qaa Qap QbJ QaG Qbu Qo2 QN QjK Qa2 Qge Qih.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
  Theorem launch_credit {F}(s t:state 64 F)ev rec tail origin stack base n child fresh kind msg:nested_frames origin stack((ev,rec)::tail) ->YaC s ev rec tail ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->YH child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->kind<>n2w 0 ->Yju t fresh ev rec kind msg ->YdU t ev ->YdU t child ->Yeu s t ev rec ->YgL s ev rec=1 ->spendable t ev+spendable t child+2<=spendable s ev ->YEA s base n ->YDk t base/\exists next,Yfx t next/\next<=n.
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
exists(Yhk t((child,fresh)::(ev,rec)::tail));split.
+exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
+rewrite N.
change(spendable t child+1+YgL t child fresh+ (spendable t ev+1+YgL t ev rec+Yhk t tail)<=spendable s ev+1+YgL s ev rec+Yhk s tail).
assert(Bit:forall f q,YgL t f q<=1)by(intros;unfold YgL;destruct(_&&_)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
Qed.
End QbsC.
Module QbsD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSw QlL QbsC Qeb QbT4 QcE Qgp Qb1 Qee Qc8 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QbJ QaG QbD QaP QQ QbF Qbu Qb7 Qbc Qac Qay QlP QJ Qab QWw QN QG Qao Qge Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Definition YmV {F}(s t:state 64 F)ev rec:Prop:=Yeu s t ev rec/\YdU t ev/\ ((YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ spendable t ev<=spendable s ev) \/exists child fresh kind msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\ YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\ kind<>n2w 0/\Yju t fresh ev rec kind msg/\YdU t child/\ spendable t ev+spendable t child+2<=spendable s ev).
Lemma Yh6X {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yce s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yb4 start s ->YZ s ->YEA s base credit ->credit<=30000002 ->source_work YA YR(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->eval(dec_clock s)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock s))pc)Yar=Some(ValWord(w2w b)) -> (forall en u root stack ev rec tail,reached QG.entry_call start Yz en ->reached YR(dec_clock s)Yz en ->Yad s ev ->Yj en=Yj s ->clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaC s ev rec tail ->YaE s ev rec ->YdU s ev ->eval en Yar=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->YmV en u ev rec) ->YDk t base/\YGX s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfo s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yk6 _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ym9(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdU s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybp(YaZ(dec_clock s))pc)in*.
pose proof(Yk6 _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
assert(Result:YmV s t ev rec).
{ change(YmV en(Yj t)ev rec);rewrite End.
exact(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call). }
destruct(YEO(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&msg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
- split.
+exact(YgC2 s t base credit ev rec Meter E R Gap Obs Et Rt(or_intror Len)).
+intros _ _ _ _ _;exact(YgCd s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)Pay(proj1 Meter)).
- destruct(launch_credit s t ev rec tail root stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Meter)as(Align&Next).
split;[exact Align|intros _ _ _ _ _;exact Next].
Qed.
End QbsD.
Module QbsE.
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
Import Q6z QbsB QbsD QT QU Qea QgH Qgp Qvj Qee QaF Qaa QbQ Qap QaG Qft QQ Qbc Qay QJ Qab Qa9C Qgz QN QJ8 Qao Qge QfP.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma Y9l op:List.In op[240;241;242;244;245;250] ->exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf(Y05 op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;reflexivity. Qed.
Definition Ysx {F}(a z:state 64 F)ev rec:Prop:=YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ empty_word z/\Yeu a z ev rec/\YdU z ev/\spendable z ev<=spendable a ev.
Theorem Yh6Y {F} op main(start a out:state 64 F)ev rec:List.In op[240;241;242;244;245;250] ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached main start(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->YmV a y ev rec) -> (forall h y exn,reached main start(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Ysx a y ev rec) ->evaluate(Yz,a)=(None,out) ->YmV a out ev rec.
Proof.
intros Kind Site Fetch M Fe Gap Success Failed Call.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbN7 op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNy op Valid))as Fn.
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YBO main start en z op _ _ rv(Y9l op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(YmV a(Yj z)ev rec);rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(YBN main start en z op _ _ exn(Y9l op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Bad:Ysx a z ev rec)by(change(Ysx a(Yj z)ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval)).
destruct Bad as(Ez&Cz&Bz&Obs&Len&Pay).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(YmV a(Yj out)ev rec);rewrite End.
pose proof(proj1(proj2 Fe))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split.
+intros p Hit;rewrite<- (Obs p Hit);apply Words;split;[|exact(proj2 Hit)].
intros i I;apply YWr;[exact(YdzQ ev rec p Gap(proj1 Hit))|lia|cbn[List.In]in I;lia].
+split.
*refine(Yty z u ev Len _);apply Words.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
*left;change(YF u ev/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\spendable u ev<=spendable a ev).
unfold YF;rewrite !Keys by(cbn;auto).
exact(conj Ez(conj Cz(N.le_trans _ _ _(Yh6V entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec)Pay))).
Qed.
End QbsE.
Module QbsF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlL QbsE QbsD Qeb QcE QT Qb1 Qee QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ Qft QbD QaP QQ QbF Qbu Qbc Qac Qay QJ Qab QN QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Theorem Yh6Z {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yce s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yb4 start s ->YZ s ->YEA s base credit ->credit<=30000002 ->source_work YA YR(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->eval(dec_clock s)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock s))pc)Yar=Some(ValWord(w2w b)) ->List.In(w2n b)[240;241;242;244;245;250] -> (forall en u root stack ev rec tail,reached QG.entry_call start Yz en ->reached YR(dec_clock s)Yz en ->Yad s ev ->Yj en=Yj s ->clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaC s ev rec tail ->YaE s ev rec ->YdU s ev ->eval en Yar=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->forall h y r,reached Yz en(Yh(Yax(w2n b)))h ->Yj h=Yj en ->evaluate(Yh(Yax(w2n b)),h)=(r,y) ->clock t<=clock y ->match r with|Some(panSem.Return _) =>YmV en y ev rec|Some(Exception tag _) =>tag=strlit "EvmErr" ->Ysx en y ev rec|_=>True end) ->YDk t base/\YGX s t credit.
Proof.
intros M At On Run Bank Arena Meter Limit Work NC Pc Fetch Kind Rule.
refine(Yh6X start s t base credit j pc b M At On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
specialize(Rule en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call).
refine(Yh6Y(w2n b)Yz en en u ev rec Kind(reached_root _ _)Fe(path_mapped _ _ _ _ M Caller)Fr Gap _ _ Call).
- intros h y r Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Reach Call Eval))).
- intros h y exn Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Reach Call Eval))eq_refl).
Qed.
End QbsF.
Module QbsG.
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
Import Qtq QLt Qzk Qas QU QoG Qee QbF Qbc Qjr QVo Qlu Q7y QfZ QEb QbhQ QmG Qbgi QZ QT Qkq Qan Qaa Qah QrX Qf8 QaV QtB QdJ QdE QQ Qwm Qba Qbu Qac Qai QJ QY QN Qkc QG QMy QdB Qab.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem Yh6a input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_selfbalance)h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yb7 h tx ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev aa ak ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->rj_inv h ev rec tail l bs tx msg fence first h ->YeN h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (Ycv bs target \/Yci h bs tx msg fence first target) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->YdU h ev ->rj_inv h ev rec tail l bs tx msg fence first t/\YiG h t ev rec.
Proof.
intros D start main Sys AtH Time Order Fields Linked N Lim Ptr Target Live IS Sponge U P TK Run Good Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys AtH)as Root.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Live0:Yiq h ev rec)by exact(conj(proj1(proj1 Live))Al).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YrS,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;split;[apply(YuY h mid h root stack ev rec tail l bs tx msg fence first YrS 2 _ eq_refl Ms N Live Fee)|apply(YFH YrS h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee)];destruct o;exact Good||contradiction. }
pose proof(YuY h mid h root stack ev rec tail l bs tx msg fence first YrS 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(YFH YrS h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee Logic.I)as Credit.
pose proof(Ysa YrS h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:Yl mid ev 112=Word cm).
{ unfold Yl;rewrite(YfZh h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid cm 32=Word target).
{ unfold Yl;rewrite(YfZh h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YF3]balance_tail)in*.
assert(At:reached(Yh guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YF3])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZi mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YF3](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(YkO mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(Ykm mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Ka:Ya en(strlit "addr")target)by(unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya7 _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
assert(LL:Ydk en bs pl rows n bo arr tx log builder msg fence first ev aa ak).
{ exact(proj2(YgQ mid en ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl(YtG YrS h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Ms Fr(conj(proj1 IS)Linked)Fee Logic.I))). }
assert(Get:rj_inv h ev rec tail l bs tx msg fence first z/\ forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q).
{ destruct TK as[Sep|TK].
{ assert(Mode:Yet en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1(proj2 ISe))))Mode)as(Kp&Kb).
split.
- exact(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Root GetAt)U P Body ltac:(lia)N Ien(proj1 LL)Sponge target Kp Kb Ka Spen SpLo SpRec).
- intros addr0 QLo QHi;exact(Y7G input ctxt s0 k en z v addr0 sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root GetAt)(proj1 LL)target Kp Ka Spen QHi QLo U P Body ltac:(lia)). }
pose proof(proj2 IS)as Ix0.
assert(Eq:Yj en=Yj mid)by reflexivity.
assert(FieldsE:Yb7 en tx).
{ apply(Yic h en tx Fields).
intros spec I;pose proof(YDh spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yt0 YrS h mid ev rec 2%nat None eq_refl Ms Fr(proj1(proj1(proj1 Live)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:Yfz h en bs tx msg fence first).
{ apply(YvD h mid en _ _ _ _ _ Eq).
apply(YgMa YrS h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr(proj1 IS)Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(proj2 ISe)as Ix.
pose proof(YTV h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YlJ en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(YgjU input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys(reached_trans _ _ _ _ _ _ AtH GetAt)U P Time Sponge Order Ix Ka Kp Kb FieldsE Fr LL Spen ltac:(lia)Body)as(Iz&LinkedZ&_&Protected&Pass&Marks&Words).
pose proof(Ygm2 en z h root stack ev rec tail l bs tx msg fence first sp N Ien Spen SpLo SpRec Protected Pass Words)as Jz.
exact(conj Jz(proj1(Protected sp Spen))). }
destruct Get as(Lz&High).
assert(Z:YiG h z ev rec).
{ apply(Yrh h en z ev rec(Yoc h mid en ev rec eq_refl Credit) (proj1(proj1 Lz))).
intros i I;unfold Yl.
assert(O:w2n(ev+n2w i)%w=w2n ev+i).
{ apply Yq;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
change(dimword 64)with 18446744073709551616;destruct I as[->|[->| ->]];lia. }
apply High;rewrite O;lia. }
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as<- <-.
split.
{ eapply(Ykm fin _ h root stack ev rec tail l bs tx msg fence first N);[reflexivity|].
apply(YuY last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 _ eq_refl(YI _ _ _ _ Body Mm)N(Ykm z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction. }
refine(Yoc h fin _ ev rec eq_refl _).
pose proof(Yoc h z last ev rec eq_refl Z)as Last.
apply(YIx h last fin ev rec Last).
apply(YFH balance_tail last fin ev rec 3 o selfbalance_tail_checked(YI _ _ _ _ Body Mm)Fr Gap(proj1 Last)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yip(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QbsG.
Module QbsH.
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
Import QAx QfY QLt QYG Qas QT Qkq QmM Qan Qee QaF QrX QbTX QaV Qx8 QtB QQ QbF Qbu Qbc Qac Qai QJ QY QN QG Qge.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QxI QbsG QfZ QmG Q7y QdB Qba QdJ QdE QZ Qab.
Theorem Yh6b input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yb7 s tx ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (Ycv bs target \/Yci s bs tx msg fence first target) ->rj_inv s ev rec tail l bs tx msg fence first s ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YdU s ev ->YdX s t ev rec/\YdU t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start main M Sys SiteS TimeSys Order Fields Links N Lim Ptr Tgt Key Live IS Sponge U P Fetch Run Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys SiteS)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Fn:FLOOKUP Yi YgEd=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(YQK _ _ s t _ _ _ QbTX.Yahw Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 71))))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(n2w 71))=(r,z) ->Yah r ->YdX s z ev rec/\YiG s z ev rec).
{ intros z r Step Good.
refine(YAT(Ya2 s(n2w 71))z _ _ _(fun x=>YdX s x ev rec/\YiG s x ev rec)r QbTX.Yahw QbTX.balance_lookup eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(YsT s x y ev rec Eq B)(Yoc s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N eq_refl Live)as(Xh&Ch&_).
assert(J:rj_inv h ev rec tail l bs tx msg fence first h)by exact(conj Xh(conj Ch(fun _ _=>eq_refl))).
assert(Ix:YeN h ev rec bs pl rows n bo arr tx log builder msg fence first)by exact(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl IS).
assert(K:Ycv bs target \/Yci h bs tx msg fence first target).
{ destruct Key as[A|A];[now left|right].
refine(YTV s h bs tx msg fence first target _ A).
apply(YvD s s h _ _ _ _ _ eq_refl);intros owns H;exists owns;auto. }
assert(F:Yb7 h tx).
{ apply(Yic s h tx Fields);intros;reflexivity. }
pose proof(proj2(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl(conj(proj1 IS)Links)))as L.
destruct(Yh6a input ctxt s0 k sys h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak D Sys(reached_trans _ _ _ _ _ _ SiteS Hit)TimeSys Order F L N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time Al)as((X&_&Obs) &Meter).
exact(conj(conj(proj1 X)Obs)Meter). }
split;[exact(Y7D s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
End QbsH.
Module QbsI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlL QmW QfY Qeb QcE Qas QZ Qkq Qgp Qan Qee QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qcj Qbp QaP QQ QbF QaH Qbu Qb7 Qbc Qai Qay QJ Qab QY QN QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import QT.
Import QmF QbsH Qo5 Qbs9 QfZ Q7y QmG Qzs QoL QdB.
Section Boundary.
Context(start head:state 64 HostMemory.HostMemory) (cut:N) (bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Definition Yh6c(x:state 64 HostMemory.HostMemory):Prop:=Yb7 x tx/\ forall ev,YF x ev ->exists cm target,Yl x ev 112=panSem.Word cm/\Yl x cm 32=panSem.Word target/\ (Ycv bs target \/Yci x bs tx msg fence first target) /\ (cm=msg \/w2n ev+280<=w2n(cm+n2w 32)%w).
Definition Yh6d:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut+1 ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgFG(dec_clock x)y j bs tx -> (forall pc,eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar<>Some(ValWord(n2w 71))) \/YbS(dec_clock x)y j ->YDk y base/\YGX x y credit.
Theorem Yh6e input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut+1<clock x ->Yh6c x) ->Yh6d ->Yh6P start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W&Bad)];[apply Other;now right|].
destruct(classical_dec(eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w 71))))as[F71|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as<-;exact No. }
rewrite Fetch in F71;rename F71 into Code.
pose proof(Yck head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Path Loop)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full&C) &_) &_&Joint).
destruct(Targets x Prefix On ltac:(lia))as(Fields&TargetsX).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(YpY bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame Joint)as(Ix& (child&r&aa&ak&Fr&Small&Gap&St&L) &_).
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(TargetsX ev(proj1(proj1 Live)))as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:Ycv bs target \/Yci en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YTV x en bs tx msg fence first target _ A).
apply(YvD x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
assert(F:Yb7 en tx).
{ apply(Yic x en tx Fields);intros;unfold Yl;now rewrite Mem. }
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
rewrite Equal in Caller,M,Sys,U,P.
pose proof(YfT input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
pose proof(eq_trans Fe Code)as Fee.
exact(Yh6b input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold Yl;rewrite Mem;exact Ptr)ltac:(unfold Yl;rewrite Mem;exact Tgt)Key(conj Xa(conj Ca(fun _ _=>eq_refl))) (conj St Ix)Sponge U P Fee Call ltac:(lia)ltac:(change(YdU(Yj en)ev);rewrite Frame;exact Aligned)).
Qed.
End Boundary.
End QbsI.
Module QbsJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmW QfY Qas Qgp Qan Qee FrameIterationWork Qa3 Qbp QaP QQ QbF QaH Qbu Qb7 Qbc Qai QJ Qab QN QG.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import QT.
Import Qbs9.
Import QbsI QeD Qov.
Section Funding.
Context(start head:state 64 HostMemory.HostMemory) (bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=YAK start head bs pl rows n bo arr tx log buf address msg fence first lo.
Definition Yh6f(Extra:state 64 HostMemory.HostMemory->Prop)cut:Prop:=forall z,Qbp.driver_prefix head z ->Yam Yap z=true ->cut<clock z ->Extra z/\Yh6c bs tx msg fence first z/\ YPa start(Yj z)bs pl rows n bo arr tx log builder msg fence first.
Definition Yh6g(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->Earlier cut ->Yrj head cut ->Yh6f Extra cut/\ (Yh6f Extra cut -> (forall prev,cut=prev+1 ->lower<=prev ->Yh6d start head prev bs tx) /\ Yh6N start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\ Yh6L bs pl rows n bo arr tx log builder msg fence first head cut).
Theorem Yh6h Extra lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yh6g Extra lower ->Yh6R start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Steps cut Le Before.
split.
- intro Meter.
assert(Older:Earlier(cut+1)).
{ intros z Pr On High;exact(Before z Pr On ltac:(lia)). }
destruct(Steps(cut+1)ltac:(lia)Older Meter)as(Heads&Next).
split.
+left;intros x y en u Pr On Run Active Time Site Fetch Call Later.
destruct(Yfo x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
exact(proj2(proj2(Heads x Pr On ltac:(lia)))).
+exact(Yh6e start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge U P Le Before(fun z Pr On High=>proj1(proj2(Heads z Pr On High))) (proj1(Next Heads)cut eq_refl Le)).
- intro Meter;destruct(Steps cut Le Before Meter)as(Heads&Next).
exact(proj2(Next Heads)).
Qed.
End Funding.
End QbsJ.
Module QbsK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QlL Qeb Qee QaG Qap QpM QEg Qvj Qgp QZ.
Open Scope N_scope.
Import QbSw Qc8.
Theorem Yh6i {F}(s t:state 64 F)base credit ev rec parent prev kind msg:YEA s base credit ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yju s rec parent prev kind msg ->kind<>n2w 0 ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yeu s t parent prev ->Yl t parent 32=Yl s parent 32 ->YDk t base.
Proof.
intros(_&e&r&A&C&Al&Ch&Kind)E R(Parent&Prev&Tag&_)Nonzero At Rt Keep Same.
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
destruct Ch as[|rec ev p v _ _ _ Gap _ P V L Tail].
- rewrite Kind in Tag;injection Tag as Eq;exfalso;apply Nonzero;symmetry;exact Eq.
- rewrite P0 in P;injection P as<-;rewrite Prev in V;injection V as<-.
exists parent,prev;split;[exact At|split;[exact Rt|split]].
+exact(Yty s t parent L Same).
+exact(YgC1 s t base parent prev Gap Tail Kind Keep).
Qed.
End QbsK.
Module QbsL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgp Qhh Qaa QbJ QaG Qbu Qo2 QN QjK Qa2 Qge Qih.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import QbsK QlL Qeb QZ Qc8 QuE.
  Theorem Yh6j {F}(s t:state 64 F)child top ev rec tail origin stack base n:nested_frames origin stack((ev,rec)::tail) ->YaC s child top((ev,rec)::tail) ->YEA s base n ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yeu s t ev rec ->Yl t ev 32=Yl s ev 32 ->spendable t ev<=spendable s ev+spendable s child ->YDk t base/\YGX s t n.
Proof.
intros Nest(Es&Rs&Stack)Meter Et Rt Obs Len Drop.
assert(Links:exists kind msg,Yju s top ev rec kind msg/\kind<>n2w 0/\ spill_chain s ev rec((ev,rec)::tail)).
{ inversion Stack;subst.
match goal with H:spill_chain s ?p ?r((ev,rec)::tail) |- _=>destruct(QuE.spill_head s p r _ H)as(rest&E);injection E as A B C;subst end.
do 2 eexists;split;[eassumption|split;assumption]. }
destruct Links as(kind&msg&Link&Nonzero&Spill).
split;[exact(Yh6i s t base n child top ev rec kind msg Meter Es Rs Link Nonzero Et Rt Obs Len)|].
intros _ _ _ _ _.
destruct(YaK _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YYy tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaK _ _ _ Old)as(G&_);exact(YbUa parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yhk t tail=Yhk s tail).
{ apply(Y83 s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YqU s t ev rec _ _ Spill(proj1(Yra _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yhk s((child,top)::(ev,rec)::tail)).
{ apply(YHY s);[exact(proj1 Meter)|exists child,top,((child,top)::(ev,rec)::tail);auto 8]. }
assert(P:Yfx t(Yhk t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
exists(Yhk t((ev,rec)::tail));split;[exact P|].
rewrite N.
change(spendable t ev+1+YgL t ev rec+Yhk t tail<=spendable s child+1+YgL s child top+(spendable s ev+1+YgL s ev rec+Yhk s tail)).
assert(Bit:YgL t ev rec<=1)by(unfold YgL;destruct(_&&_)%bool;lia).
lia.
Qed.
End QbsL.
Module QbsM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgp Qaa QbJ QaG Qbu QN Qa2 Qge.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import QlL Qeb QZ.
Import QbsL Qup QcE Qap Qad Qvj.
Lemma Yh6k {F}(start s en t:state 64 F)child top ev rec tail base n:Yb4 start s ->YaC s child top((ev,rec)::tail) ->YEA s base n ->Yk4 s en ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yeu en t ev rec ->Yl t ev 32=Yl en ev 32 ->spendable t ev<=spendable en ev+spendable en child ->YDk t base/\YGX s t n.
Proof.
intros(c&r&frames&root&stack&Live&Nest&Ch&_)Current Meter(High&_)Et Rt Watch Len Paid.
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(YmQ s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(proj1(YaK _ _ _ Nest)))as Child.
pose proof(proj1 Child)as Start.
inversion Nest;subst.
match goal with Old:nested_frames _ _((ev,rec)::tail) |- _=>pose proof Old as Parents end.
destruct(YaK _ _ _ Parents)as((Parent&Gap&_) &_).
pose proof(proj1 Parent)as Lo;pose proof(proj1(proj2 Parent))as Hi.
change scratchEnd with 2965299200 in Hi.
change(w2n Yy)with scratchStart in High.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:forall p,YH p ->forall i,i<=192 ->Yl en p i=Yl s p i).
{ intros p(A&B&_)i I;change scratchEnd with 2965299200 in B.
unfold Yl;apply High;rewrite Yq by lia;lia. }
assert(Spend:forall p,YH p ->spendable en p=spendable s p).
{ intros p Fp;unfold spendable,Ybw;rewrite(Cells p Fp 64 ltac:(lia)),(Cells p Fp 192 ltac:(lia));reflexivity. }
refine(Yh6j s t _ _ _ _ _ _ _ base n Parents Current Meter Et Rt _ _ _).
- intros a(Obs&Diff);rewrite(Watch a(conj Obs Diff));apply High.
destruct Obs as[(i&I& ->)|Above];[rewrite Yq by lia|];lia.
- rewrite Len;apply Cells;[exact Parent|lia].
- rewrite(Spend ev Parent),(Spend _ Child)in Paid;exact Paid.
Qed.
End QbsM.
Module QbsN.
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
Import Qbgx QbcC Qb5 QZ Qgl Qag QgH Qh6 Qgp Qvj Qaa QbQ QaG QQ Qb4 Qct Qab QN QfP QaA Qap Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbgz Qa2 Qge Qbr QK5 Qc9 QU QT.
Lemma Yh6l {F}(x z:state 64 F)ev rec err rv:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->empty_word x ->Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur(empty&Empty)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycr _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yl x ev 64)as[reg]eqn:R;destruct(Yl x ev 192)as[spill]eqn:S;destruct(Yl x ev 184)as[spent]eqn:P.
pose proof(Yfl x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Yfl x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybw;rewrite R,S.
exact(YayP x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.
Lemma Yh6m(s t:S)p r:mapped s ->Ya9 t p r ->YH p ->w2n r+104<=w2n p ->evaluate(Yyh,s)=(None,t) ->Yl t p 32=Yl s p 32/\spendable t p<=spendable s p.
Proof.
intros Ms(Ev&Cur& (ew&Empty) &_)Fr Gap Run.
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(YnY,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en p)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
split.
- destruct(Ypr en u p r err rv[]eq_refl Ms E A C Fr Gap eq_refl Body)as(_&High).
unfold Yl;apply High;split.
+intros i I Eq;apply YdI in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in*;lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Yh6l en u p r err rv Ms Fr Gap A C E eq_refl Body).
Qed.
Import QbsM Qup QcE Qeb QlL QbJ.
Theorem Yh6n(start s en z t:S)child top p r tail base n bs tx msg fence first:Yb4 start s ->YaC s child top((p,r)::tail) ->YEA s base n ->Yk4 s en ->w2n msg+176<=scratchStart ->mapped z ->Ycs t -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj t=Yj u) ->YKO en z p r bs tx msg fence first ->Yl z p 32=Yl en p 32 ->spendable z p<=spendable en p+spendable en child ->YDk t base/\YGX s t n.
Proof.
intros Bank Current Meter Protection Low M St End Exit Len Paid.
destruct(YgkT en z t p r bs tx msg fence first Low M St End Exit)as((Live&Obs&_) &_).
pose proof Live as(A&C&_).
assert(Tail:Yl t p 32=Yl z p 32/\spendable t p<=spendable z p).
{ change(Yl(Yj t)p 32=Yl(Yj z)p 32/\ spendable(Yj t)p<=spendable(Yj z)p).
destruct End as[Eq|(h&u&H&Run&U)];[rewrite Eq;split;reflexivity|].
destruct St as(v&b&Fr&_&Gap&V&B&_);unfold YF in V,A.
rewrite A in V;injection V as<-;rewrite C in B;injection B as<-.
assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(L:Ya9 u p r)by(change(Ya9(Yj u)p r);now rewrite<-U).
rewrite U,<-H;exact(Yh6m h u p r Mh L Fr Gap Run). }
exact(Yh6k start s en t child top p r tail base n Bank Current Meter Protection A C Obs(eq_trans(proj1 Tail)Len)(N.le_trans _ _ _(proj2 Tail)Paid)).
Qed.
End QbsN.
Module QbsO.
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
Import QlL QbsN QbYQ Qno Qeb QA1 Qup Qbgz QXj QcE QZ Qgl QeY Qcs Qlx Qcm FrameIterationWork Qa3 QaE QaP QQ Qbu Qb4 QJ Qab QN Qge.
Import QfD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem Yh6o(x y:S)base credit j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yb4 start x ->Yb4 start y ->YEA x base credit ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->mapped en ->G en ->Yk4 x en ->Ytb x en child rec p r kind m tail ->evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YKO en z p r bs tx msg fence first/\Yl z p 32=Yl en p 32/\ spendable z p<=spendable en p+spendable en child) ->YDk y base/\YGX x y credit.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Next Meter Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YpL x mid en(Ynq x mid Eq) (YpL mid ep en Prot(Ynq ep en Same)))as Protection.
destruct(Y0N start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(St:Ycs y).
{ destruct Next as(c&d&rest&rt&st&V&Nest&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
exists c,d;exact(conj Fr(conj(YcS y c d V)(conj Gap(proj1 V)))). }
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_introl(ex_intro _ rv eq_refl)))as(Exit&Len&Pay).
exact(Yh6n start x en z y child rec p r tail base credit bs tx msg fence first Bank(proj1 Parent)Meter Protection Small(YI _ _ _ _ Call Me)St(or_introl(eq_trans End Back))Exit Len Pay).
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_intror(ex_intro _ exn eq_refl)))as(Exit&Len&Pay).
refine(Yh6n start x en z y child rec p r tail base credit bs tx msg fence first Bank(proj1 Parent)Meter Protection Small(YI _ _ _ _ Call Me)St _ Exit Len Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QbsO.
Module QbsP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSw QlL Qeb QbT4 QcE Qas Qgp Qb1 Qee QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QaG Qbp QaP QQ QbF QaH Qbu Qb7 Qbc Qac Qay QlP QJ Qab QWw QN QG Qao Qge Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import QbD Qba2 QdX Qaa Qvj Qap.
Lemma Yh6p {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yce s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yb4 start s ->YZ s ->YEA s base credit ->credit<=30000002 ->source_work YA YR(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->eval(dec_clock s)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock s))pc)Yar=Some(ValWord(w2w b)) -> (forall en u root stack ev rec tail,reached QG.entry_call start Yz en ->reached YR(dec_clock s)Yz en ->Yad s ev ->Yj en=Yj s ->clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaC s ev rec tail ->YaE s ev rec ->YdU s ev ->eval en Yar=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->en=Ybp(YaZ(dec_clock s))pc -> (YF u ev/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\ spendable u ev<=spendable en ev) /\ (forall watch,YNw ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Yfq ev rec watch ->memory u watch=memory en watch)) ->YDk t base/\YGX s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfo s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yk6 _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ym9(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdU s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybp(YaZ(dec_clock s))pc)in*.
pose proof(Yk6 _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call eq_refl)as((Eu&Ru&Pay) &Watch).
assert(Et:YF t ev)by(unfold YF;now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Live))as(e&r&V&K&_&Low&_).
rewrite R in K;injection K as<-;exact Low. }
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:Yeu s t ev rec).
{ intros a(A&D);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
assert(Band:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct A as[(i&I& ->)|Hi];[rewrite Yq by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;rewrite Yq in Band by lia;lia. }
split.
- refine(YgC2 s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(Yty s t ev Aligned);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yq;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]];intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite !Yq in Eq by lia;lia.
- intros _ _ _ _ _.
destruct(YEO(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgCd s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yj t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End QbsP.
Module QbsQ.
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
Import Q6z QbNd QT QU QaF Qap QaV QQ Qbc Qay Qct QJ Qab Qaj Qgz QN QJ8 Qao Qat QgH Qfp QfP QaG QZ QK5 Qbr Qa2 Qge Qc9.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Lemma sstore_route:exists n,Ygr(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yh6q {F}(x z:state 64 F)ev rec err rv:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ya9 x ev rec ->Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap(Ev&Cur& (empty&Empty) &_)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycr _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yl x ev 64)as[reg]eqn:R;destruct(Yl x ev 192)as[spill]eqn:S;destruct(Yl x ev 184)as[spent]eqn:P.
pose proof(Yfl x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Yfl x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybw;rewrite R,S.
exact(YayP x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.
Lemma Yh6r {F} main(start a out:state 64 F)ev rec:reached main start Yz a ->eval a Yar=Some(ValWord(n2w 85)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached main start(Yh guestFn_op_sstore)h ->Yj h=Yj a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r ->Ya9 y ev rec/\spendable y ev<=spendable h ev) ->evaluate(Yz,a)=(None,out) ->YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\ spendable out ev<=spendable a ev.
Proof.
intros Site Fetch M Fe Gap Body Call.
set(en_d:=Ya2 a(n2w 85)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yj y=Yj x ->Ya9 x ev rec/\spendable x ev<=spendable a ev ->Ya9 y ev rec/\spendable y ev<=spendable a ev).
{ intros x y SF(St&Mem);split;[exact(YiU x y ev rec(f_equal(@Yx _)SF)St)|].
unfold spendable,Ybw,Yl;now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->Ya9 z ev rec/\spendable z ev<=spendable a ev).
2:{ destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as((V&R&_) &B);exact(conj V(conj R B)).
- destruct(Transfer z _ Run eq_refl)as(Stack&Az).
pose proof(YI _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Stack as(Ev&Cur&Empty&_).
destruct(Ypr entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Act)as(Keys&_).
split;[unfold YF;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ev|].
split;[rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Cur|].
change(spendable(Yj out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _(Yh6q entry u ev rec err v Mz Fe Gap Stack Arg Act)Az). }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);change(Ya9 y ev rec/\spendable y ev<=spendable(Yj en_d)ev);rewrite<-Eq;exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);change(Ya9 y ev rec/\spendable y ev<=spendable(Yj en_d)ev);rewrite<-Eq;exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End QbsQ.
Module QbsR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QD2 Qap Qcf QgJ QaV QV1 QQ QJ QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qzk QU Qa2 Qee Q3Z QKO Qa9N Qge QZ QaG QbX QdF Qf2 QbF Qzo Qab.
Import SourceSemantics.
Import list.
Lemma Yh6s {F}(s:state 64 F)f xs p ls rt:code s=Yi ->(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->QJ.entry_call s f xs p ls rt ->exists amount,Ya(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names(vs&Args&L&Tick).
assert(Fn:exists b,FLOOKUP Yi f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(Yh guestFn_credit_state_gas_refund)|exists(Yh guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:K in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in K as(_&K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst end.
match goal with H:_=shape_of ?arg|- _=>destruct(YfI arg(eq_sym H))as[w ->];exists w;reflexivity end.
Qed.
Lemma Yh6t {F}(x z:state 64 F)ev f args p ls rt r:mapped x ->YH ev ->YF x ev -> (f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Kind En Run Flow.
pose proof(proj1 M)as C.
destruct(Yh6s x f args p ls rt C Kind En)as(w&A).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yl en ev 64)as[reg]eqn:R;destruct(Yl en ev 72)as[bank]eqn:B;destruct(Yl en ev 192)as[spill]eqn:S.
pose proof(YaMY en ev M Fr)as Dom.
destruct Kind as[->| ->].
+assert(Q:YeU(strlit "credit_state_gas_refund")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Q En Run Flow)as(v& ->).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YfYI)as ->.
exact(Yayb en z ev reg bank spill w v C Ev A Dom(conj R(conj B S))Run).
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En QV1.charge_lookup)as ->.
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
*exact(YbOZ en z ev reg bank spill w ret C Ev A Dom(conj R(conj B S))Run).
*change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(YbOl en z _ C Run)as Eq.
unfold spendable,Ybw,Yl;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
Qed.
Import Qct QbIW Qaq SiteTracker.
Lemma Yh6u {F}(x z:state 64 F)ev rec site f args p ls rt r:mapped x ->YH ev ->Ya9 x ev rec ->Ydz(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->YJ site f args ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Stack Name Here En Run Flow.
assert(Cases:(YAS f=true \/f=strlit "charge_gas") \/ (f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas")).
{ apply Ync in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left;left|left;right|left;left|right;left|right;right];reflexivity. }
destruct Cases as[[T| ->]|T].
- pose proof(proj2(YfKK site x ev rec(spendable x ev)M Fr site f args T Here x p ls rt r z(reached_root _ _) (conj Stack eq_refl)En Run Flow))as Eq;now rewrite Eq.
- exact(Yffl x z ev args p ls rt r M Fr(proj1 Stack)En Run Flow).
- exact(Yh6t x z ev f args p ls rt r M Fr(proj1 Stack)T En Run Flow).
Qed.
End QbsR.
Module QbsS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbVH QbVJ QbVm QbVn Qh0 QT Qap QaK Qcf QaV Qbo QpI QQ QbF Qac QdF Qct Qaq QJ Qab Qaj Qfz QN SiteTracker.
Import QbVI Qbai QD5 Qaa QbsR QbIW Qa2 Qge QZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma Yh6v {F}(h x z:state 64 F)ev q r watch:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YFq q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaX r ->watch<>(ev+n2w 96)%w ->memory z watch=memory x watch.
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
Theorem Yh6w {F}(h t:state 64 F)ev rec r lower sp:Ym8 sp(globals h) ->mapped h ->YH ev -> (forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f YX3 ->lreach opcode h site x ->YJ site f args ->Ya9 x ev rec ->Ym8 sp(globals x) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya9 z ev rec/\memory z watch=memory x watch) ->Ya9 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Ya9 t ev rec/\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Write Init Run Good Time.
set(P:=fun x:state 64 F=>Ym8 sp(globals x) /\Ya9 x ev rec/\spendable x ev<=spendable h ev).
enough(P t)by exact(proj2 H).
refine(YEx opcode h P YFq YgJ9 M _ _ _ YgJA r t(conj Ptr(conj Init(N.le_refl _)))Run _).
- intros x y Mx Eq D B(Sx&St&Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(YiU x y ev rec Eq St)|unfold spendable,Ybw,Yl;now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L(Sx&Px&Old)Body Flow.
split;[rewrite(proj1(YgJB h x z ev q o(proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(YgJu h x z ev rec q o(proj1 M)(proj1 Px)Fr Check L Body Flow Px)|].
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply(Yh6v h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yq in E by lia;lia. }
rewrite(YP9 x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L(Sx&Px&Old)En Body Flow.
unfold P.
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgJ9 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(YiU x z ev rec Eq Px)|unfold spendable,Ybw,Yl;now rewrite(f_equal fst Eq:memory z=memory x)].
+split;[rewrite(proj1(YU0 x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow));exact Sx|].
split;[|exact(N.le_trans _ _ _(Yh6u x z ev rec site f args body ls rt o Mx Fr Px Gas Here En Body Flow)Old)].
exact(YgJt x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgJC f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(YgUn x z sp f args body ls rt v Mx W Sx En Body)|].
assert(Keep:forall i,i=64 \/i=192 ->Ya9 z ev rec/\Yl z ev i=Yl x ev i).
{ intros i I;destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(Write(ev+n2w i)%w ltac:(lia)ltac:(lia)site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)). }
destruct(Keep 64 ltac:(auto))as(Stack&Reg);split;[exact Stack|].
rewrite(YP9 x z ev Reg(proj2(Keep 192 ltac:(auto))));exact Old.
- destruct r;exact Good||contradiction.
Qed.
End QbsS.
Module QbsT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbVm QbVo QbsS Qa2 Qge QbIn QZ QT QwW Qaa Qap QgJ QaV QQ Qbe Qct Qaq QJ QN SiteTracker Qaz Qbz.
Import QD5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yh6x {F}(h t:state 64 F)ev rec r lower kb bs sp:Ym8 sp(globals h) ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart -> (forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) -> (forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f YgJw ->lreach opcode h site x ->YJ site f args ->Ya9 x ev rec ->Ym8 sp(globals x) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya9 z ev rec/\memory z watch=memory x watch) ->Ya9 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Ya9 t ev rec/\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Key Fit Room Sk Write Init Run Good Time.
refine(Yh6w h t ev rec r lower sp Ptr M Fr _ Init Run Good Time).
intros watch High Level site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(YE bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x/\ (Yeh x z(w2n kb)32 \/Yeh x z(w2n(YE bs))52) \/Ya9 z ev rec/\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(Yxe guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G&Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(Ydb _ _ _ _(proj1 M)L)as C.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C(Sk site x L)NoWrap Body)as(G&_&_&_&Frame&_).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write watch High Level site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(YgJs x z ev rec G _ Px);intros j J.
destruct Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yl;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End QbsT.
Module QbsU.
Import QbA0 QnM.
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
Import QbVK QD4 Qju QI5 QbNn QfZ Qbi6 Qbhz Qhe QbaA Qzk QbNm QyT QbUN QA1 Q8D Qbho Qbhv Qbhp QbZ Qup QbOf QbUv QbUw QbaP QbVf QbV3 QbOO QFa QbOK QbFj QqS QbUO Qh0 Qas QZ QT Qag QZl FirstDirectRows QRA QwW QazB QazA Qan Qvo QaF Qap QaG Qzs QgJ QaE Qaxd QdJ QQ Qac Qai Qaf Qc4 QJ QaU QbR Qec Qab Qaj QY Qaxc QN SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QaG QbsQ QbsT Qge Qbi7.
Theorem Yh6y input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YgC s tx ->Yb0 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Yst ev cm kb ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Yci s bs tx msg fence first target ->Ya1 start ws ->w2n pl+64<=w2n ws ->Ycm s ws bs ->YlC pl bs msg cache ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb0)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(Yh6r main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:YbG h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(YjX input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yca s h bs tx msg fence first target(Ya0 s h bs tx msg fence first Eq)Position)as Created.
destruct(proj2(YlJ h bs tx msg fence first target Created(Yek s h bs tx Eq Reads)))as(hq&item&Pq&Sq&Rq&Wq&Q).
assert(BlockKey:Yhw h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q)))))).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
refine(Yh6x h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Y8 _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(Ygn8 h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(YfxY x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))Fr Px Tables(Sk _ _(Y8 _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx Rx' (proj1 Px)Fr Links(Sk _ _(Y8 _ _ _ _ At))Order Call watch High).
- destruct(Ygn9 h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YZy h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(Ygn5 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(YrO x c ev rec eq_refl Px) (Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yiy x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(Ygn7 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yiy x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- assert(Ix:Yb0 x bs tx).
{ destruct(YOl h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgJE h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Yqv u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Ch Gh Rh(Yek s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(Yek end0 x bs tx Close).
exact(proj2(YgnN input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target Yqv read_args op ol ort value D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(Ygnn input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Ypg s h ws bs Eq Placed)Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
- destruct(YgnV input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep Created PW(Ypg s h ws bs Eq Placed)Loc(proj2(YgX s h tx msg Eq)Marks)Gh Rh(Yek s h bs tx Eq Reads)Eval End At Here)as((Gx&Rx&Ix&_) &Pre).
destruct(YRS h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(Yc2 x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(Yca h c bs tx msg fence first target(Yfr h x c bs tx msg fence first(Pre(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)) (Ya0 x c bs tx msg fence first eq_refl))Created)as Kc.
exact(Ygnj input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YCQ c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Kc(Yek x c bs tx eq_refl Ix)Addr KeyArg Call Bound(YgHn x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)Fr(YrO x c ev rec eq_refl Px)Sx BelowSp High).
Qed.
End QbsU.
Module QbsV.
Import QbA0 QnM Qc1 Qd4.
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
Import QbVK QD4 Qju QI5 Qhe QbaQ QbaA QbaR Qzk QbNm QyT QbUN Qba7 QA1 Qup QbaW Qbah QbOf QbUv QbUw QbaP QbV2 QbVf QbUf QbV3 QbOO Qbal QFa QbOK QbFj QqS QbUO Qh0 Qas QZ QT Qag QZl FirstDirectRows QRA QwW QazB QazA Qan Qvo QaF Qap QaG Qzs QgJ QaE Qaxd QdJ QQ QtJ Qnz QbA4 Qac Qai Qaf Qc4 QJ QaU QbR Qec Qab Qaj QY Qaxc QN SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaG QbsQ QbsT Qge.
Theorem Yh6z input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YgC s tx ->Yb0 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Yst ev cm kb ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->Ya1 start ws ->w2n pl+64<=w2n ws ->Ycm s ws bs ->YlC pl bs msg cache ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb0)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(Yh6r main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:YbG h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(YjX input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(ArgsKeys:forall x,Yj x=Yj s ->YbG h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yb0 x bs tx ->account_key_phase true x tx target/\Yfv x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YgUk x bs pl rows n bo arr tx log builder msg fence first target(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx) (proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(Yek s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
refine(Yh6x h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Y8 _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgIs h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(YfxY x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))Fr Px Tables(Sk _ _(Y8 _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx Rx' (proj1 Px)Fr Links(Sk _ _(Y8 _ _ _ _ At))Order Call watch High).
- destruct(YgIt h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YZy h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgHm input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(YrO x c ev rec eq_refl Px) (Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yi7 x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgTx input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yi7 x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- assert(Ix:Yb0 x bs tx).
{ destruct(YOl h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgJE h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Yqv u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Ch Gh Rh(Yek s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(Yek end0 x bs tx Close).
exact(proj2(YgUJ input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target Yqv read_args op ol ort value D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YgUK input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Ypg s h ws bs Eq Placed)Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
- destruct(YgUr input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep Position PW(Ypg s h ws bs Eq Placed)Loc(proj2(YgX s h tx msg Eq)Marks)Gh Rh(Yek s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix&_).
destruct(YRS h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(Yc2 x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target/\Yfv c bs target).
{ pose proof(Yek x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YgUk c bs pl rows n bo arr tx log builder msg fence first target(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc) (proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase&Block).
destruct(YgUL input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YCQ c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgIF h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
destruct(YgUS en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(destruct Position;[left;lia|now right])A K T(WidthLookup(WidthQuery(YgHn x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)))Fr(YrO mid en ev rec Frame(KeepQuery ev rec Fr(YrO x c ev rec eq_refl Px)))Update)as(St&Words).
split;[exact(YrO fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End QbsV.
Module QbsW.
Import QnM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlL QmW QfY Qeb QcE Qas QZ Qgp Qan Qee QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qcj Qbp QaP QQ QbF QaH Qbu Qb7 Qbc Qai Qay QJ Qab QY QN QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import QT.
Import Qo5 Qbs9 QfZ Q7y QmG QoL.
Import QbsI QbsP QE5 QbWs QA1 Qup QqS QI5 QbaA QbsU Qbi7 QbsV Qbam QZl Qaa Qap Qzk QdZ Qaz QaE Qaw.
Section Boundary.
Context(start head:state 64 HostMemory.HostMemory) (cut:N) (bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Definition Yh70(x:state 64 HostMemory.HostMemory):Prop:=YgC x tx/\ (exists cell dir floor packet stop,YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ w2n log<=floor) /\ exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)YeE=Some(ValWord kb) /\ storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb.
Definition Yh71:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut+1 ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgFG(dec_clock x)y j bs tx -> (forall pc,eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar<>Some(ValWord(n2w 71))) \/YbS(dec_clock x)y j -> ( (forall pc,eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar<>Some(ValWord(n2w 85))) \/YbS(dec_clock x)y j) ->YDk y base/\YGX x y credit.
Theorem Yh72 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo(cut+1) -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut+1<clock x ->Yh6c bs tx msg fence first x/\Yh70 x) ->Yh71 ->Yh6d start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W&Bad)];[apply Other;now right|].
destruct(classical_dec(eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w 85))))as[F85|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as<-;exact No. }
rewrite Fetch in F85;rename F85 into Code.
pose proof(Yck head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Path Loop)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_&_&Joint).
destruct(Targets x Prefix On ltac:(lia))as((_&TargetsX) &Marks& (cell&dir&floor&packet&stop&Gx&Low) &kb&Kpl&KeyX&Layout).
refine(Yh6p start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call _.
destruct(YpY bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame Joint)as(Ix& (child&r&aa&ak&Fr&Small&Gap&St&L) &_).
pose proof(proj1 Live)as(E&R&_).
unfold YF in E.
pose proof St as(E' &R' &_).
rewrite<-(f_equal(@globals 64 _)Frame:globals en=globals x)in E,R;unfold YF in E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(TargetsX ev(proj1(proj1 Live)))as(cm&target&Ptr&Tgt&TK&Place).
assert(Safe:Yst ev cm kb).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;change(w2n hp<=scratchStart)in Hi.
destruct Place as[->|High];unfold Yst;[rewrite Yq by(pose proof(w2n_lt hp);lia)|];lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:Ycv bs target \/Yci en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YTV x en bs tx msg fence first target _ A).
apply(YvD x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Frame Gx)as Ge.
pose proof(proj2(YgX x en tx msg Frame)Marks)as Me.
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(Yj6 start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Frame Layout)as(ws&cache&items&Work0&PW&Placed&Location&Init&Sep&Rows).
assert(Align:Yiq en ev rec).
{ change(Yiq(Yj en)ev rec);rewrite Frame;exact(conj Live Aligned). }
rewrite<-(f_equal(@globals 64 _)Frame:globals en=globals x)in KeyX.
unfold Yl in Ptr,Tgt;rewrite<-Mem in Ptr,Tgt.
pose proof(Qaw.Yaa guestAst _ s0 D)as Base.
pose proof(eq_trans Fe Code)as Fee.
rewrite Equal in M,Sys,U,P,Nib,Work0.
pose proof(YjX input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct Key as[Position|Position];split.
- exact(Yh6z input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(YgUt input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
- exact(Yh6y input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(Ygno input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
Qed.
End Boundary.
End QbsW.
Module QbsX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmW QfY Qas Qgp Qan Qee FrameIterationWork Qa3 Qbp QaP QQ QbF QaH Qbu Qbc Qai QJ Qab QN QG.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import QT.
Import Qbs9.
Import QbsI QeD QbsW QbsJ QdZ Qaz QaE.
Section Funding.
Context(start head:state 64 HostMemory.HostMemory) (bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=YAK start head bs pl rows n bo arr tx log buf address msg fence first lo.
Definition Yh73(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->Earlier cut ->Yrj head cut ->Yh6f start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\ (Yh6f start head bs pl rows n bo arr tx log buf msg fence first Extra cut -> (forall prev,cut=prev+1 ->lower<=prev ->Yh71 start head prev bs tx) /\ Yh6N start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\ Yh6L bs pl rows n bo arr tx log builder msg fence first head cut).
Theorem Yh74(Extra:state 64 HostMemory.HostMemory->Prop)lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall z,Extra z ->Yh70 start head bs pl rows n bo arr tx log buf address msg fence first lo z) ->Yh73 Extra lower ->Yh6R start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Extract Steps.
refine(Yh6h start head bs pl rows n bo arr tx log buf address msg fence first lo Extra lower input ctxt s0 k sys D Equal M Sys Path TimeSys ltac:(lia)U P _).
intros cut Le Prev Past.
destruct(Steps cut Le Prev Past)as(Heads&Next).
split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter&Rest);split;[|exact Rest].
intros prev Eq Bound;subst cut.
refine(Yh72 start head prev bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Bound Prev _(Meter prev eq_refl Bound)).
intros x Pr On Time;destruct(Heads x Pr On Time)as(X&T&_).
exact(conj T(Extract x X)).
Qed.
End Funding.
End QbsX.
Module QbsY.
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
Import QlL QbsN Qno Qeb QA1 Qup Qbgz QXj QcE QZ Qgl Qcs Qlx Qcm FrameIterationWork Qa3 QaE QaP QQ Qbu Qb4 QJ Qab QN Qge.
Import QfD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbsO QbsW Qbs9 QmB QbWw QmW Qbp Qb7 Qao Qay QbS Qam QaF Qar Qb4 Qf4.
Import ListNotations.
Import QbsX QbsJ QeD Qas.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition Yh75(x:S):Prop:= (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->mapped en ->G en ->Yk4 x en ->Ytb x en child rec p r kind m tail ->evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YKO en z p r bs tx msg fence first/\Yl z p 32=Yl en p 32/\ spendable z p<=spendable en p+spendable en child).
Definition Yh76:list N:=[240;241;242;244;245;250;255].
Definition Yh77 cut:Prop:= (forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut+1 ->YlF x ->YbS(dec_clock x)y j ->Yh75 x) /\ (forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut+1 ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> ~Ytg(dec_clock x)b ->~Ys1(dec_clock x)b ->List.In(w2n b)Yh76 ->YDk y base/\YGX x y credit).
Theorem Yh78 cut:w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YAK start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (cut+1) ->Yh6N start head(cut+1)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut+1<clock x ->mapped x/\G x/\Yge x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) -> (forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut+1 ->YlF x ->YbS(dec_clock x)y j ->Yh75 x) -> (forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut+1 ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> ~Ytg(dec_clock x)b ->~Ys1(dec_clock x)b ->List.In(w2n b)Yh76 ->YDk y base/\YGX x y credit) ->Yh71 start head cut bs tx.
Proof.
intros Fit Small Before After Low Addr Earlier Pack Heads Finish Writers x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf NoStore.
destruct Pending as[Clean|(NC&pc&b&Pc&Fetch&NE&NS&Bytes&_)].
- destruct(Yfo x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Earlier x Pr On ltac:(lia))as(Sep&_).
assert(Paid:YlF x)by(exists base,credit;auto).
pose proof(proj2(Pack x y j Pr On Run Next Time Paid(YZs start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x Sep)Bank Work(or_introl Clean)(fun H=>proj1 H Clean)(fun H=>proj1 H Clean)))as By.
destruct(Heads x Pr On ltac:(lia))as(M&Gx& (_&Active) &_).
assert(L:Live x).
{ destruct Bank as(ev&rec&tail&root&stack& ((E&_) &_) &_).
destruct(Active ev E)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
exact(Yh6o start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y base credit j M Gx L Fit Small Before After Low Addr Bank By Meter Run Next Clean(Finish x y j Pr On Run Next Time Paid Clean)).
- refine(Writers x y j Pr On Run Next Time Bank Arena base credit Meter Cap Work NC pc b Pc Fetch NE NS _).
destruct NoSelf as[Self|C];[|contradiction].
destruct NoStore as[Store|C];[|contradiction].
destruct Bytes as[A|[A|Rest]];[exfalso;apply(Self pc Pc)|exfalso;apply(Store pc Pc)|exact Rest];rewrite Fetch;unfold w2w;now rewrite<-A.
Qed.
Definition Yh79(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yrj head cut ->Yh6f start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\ (Yh6f start head bs pl rows n bo arr tx log buf msg fence first Extra cut -> (forall prev,cut=prev+1 ->lower<=prev ->Yh77 prev) /\ Yh6N start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yh6L bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).
Theorem Yh7A(Extra:S->Prop)lower:w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address -> (forall x,Qbp.driver_prefix head x ->Extra x ->mapped x/\G x/\Yge x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) ->Yh79 Extra lower ->Yh73 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Extra lower.
Proof.
intros Fit Small Before After Low Addr Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter&Pack&Read);split;[|exact(conj Pack Read)].
intros prev Eq Bound;subst cut.
destruct(Meter prev eq_refl Bound)as(Finish&Writers).
refine(Yh78 prev Fit Small Before After Low Addr Earlier Pack _ Finish Writers).
intros x Pr On Time;exact(Extract x Pr(proj1(Heads x Pr On Time))).
Qed.
End Cleanup.
End QbsY.
Module QbsZ.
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
Import Qbf Qg0 QAC QbIW QbsR Qh0 QZ QT Qcu QD2 Qaa Qap QaK Qcf QaG QgJ QaV QCv Qbo Qzp QpI QQ QbF Qf2 Qac Qmy QdF Qaq QJ Qab Qaj Qmx Qfz QN SiteTracker Qa2 Qge Qfh Qak.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Yh7B {F}(h x z:state 64 F)ev q r watch:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YI8 q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaX r ->watch<>(ev+n2w 104)%w ->memory z watch=memory x watch.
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
Lemma frame_credit {F}(x z:state 64 F)ev f args body ls rt o:mapped x ->YH ev ->YF x ev ->Ydz(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(o,z) ->Yah o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Name En Run Flow.
pose proof(proj1 M)as C.
apply Ync in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En QD2.YeW4)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+destruct(YEV en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YGT en z ev sp rv Ev Sp Run)as(_&_&Words).
unfold spendable,Ybw,Yl;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
+pose proof(YR8 en z tag exn C Run)as Eq.
unfold spendable,Ybw,Yl;now rewrite(f_equal fst Eq:memory z=memory en).
- exact(Yffl x z ev args body ls rt o M Fr Ev En Run Flow).
- assert(D:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
assert(Q:YeU(strlit "pc_add")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Q En Run Flow)as(v& ->).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(spendable z ev<=spendable en ev).
unfold spendable,Ybw,Yl;rewrite !(fun i I J=>proj1(YaSt en z ev v i I J Ev Run))by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
- exact(Yh6t x z ev _ args body ls rt o M Fr Ev(or_introl eq_refl)En Run Flow).
- exact(Yh6t x z ev _ args body ls rt o M Fr Ev(or_intror eq_refl)En Run Flow).
Qed.
Theorem Yh7C {F}(h t:state 64 F)ev r lower:mapped h ->YF h ev ->YH ev -> (forall site f args x body ls rt v z,List.In f YOK ->lreach opcode h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i) ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->spendable t ev<=spendable h ev.
Proof.
intros M Ev Fr Write Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvw L))Ev). }
refine(YEx opcode h(fun u=>spendable u ev<=spendable h ev)YI8 Yzv M _ _ _ destruct_checked r t(N.le_refl _)Run _).
- intros x y _ Eq _ _;unfold spendable,Ybw,Yl;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply(Yh7B h x z ev q o _ C Active Fr Check L Body Flow).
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
- destruct r;exact Good||contradiction.
Qed.
End QbsZ.
Module Qbsa.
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
Import Qjr QiD QbZU QAC QbsZ QbYq QbiT Qzv QbiM QbYh Qba5 QbZQ QbZu QbYi Qb8m QEb QbiZ QbiV QbiU QbiX Qdl QbZt QbZ QI8 Qbia QE5 QqS Qh0 Qas QZ QT QU Qqi Qaw Qan QaF Qaa QfB QaG Qah QmG Qf8 QaV QQ QbF Qba Qbu Qnz Qac Qai Qaq QJ Qab QY QN Qc5 SiteTracker QG Qge Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Yh7D input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached main start Yz o ->Yj h=Yj o ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->lower<=clock(snd(evaluate(main,start))) ->forall p,w2n ev<=w2n p ->scratchStart<=w2n p/\w2n ev<=w2n p/\ forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->YWj q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D) (Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya7 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(Yvk boot o lower M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
destruct Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct(YaK _ _ _ N)as(((Pf&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YgQT input ctxt initial k h p lower D U P(reached_trans _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
Theorem Yh7E input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yar=Some(ValWord(n2w 255)) ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcA bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yaj bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p) ->forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f YOK ->lreach opcode h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last.
destruct(YaK _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(Yh7D input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygj o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Y8 _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgTa y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygj o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YVA h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:Ycv bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yet y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(Yp0 y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Ygo y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgTc y z v addr _ bs pl rows n bo arr tx log builder msg fence first Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgoA input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(YiX x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(YgoQ input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)Mx Tc key(YgB x c bs tx msg fence first key(Ya0 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
- destruct(YgoP input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
Theorem Yh7F input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysm msg tx s ->YgC s tx ->Ykl s bs tx msg fence first ev ->forall h t r,reached main start opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->spendable t ev<=spendable h ev/\Yl t ev 32=Yl h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(Yfyu base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOK ->lreach opcode h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh7E input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YKM input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTu input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(YgoY input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y15 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSv s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(Ygoe h t ev r lower(ev+n2w 32)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w 32)%w ltac:(lia)). }
refine(Yh7C h t ev r lower(path_mapped _ _ _ _ M Hit)Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbsa.
Module Qbsb.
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
Import QiD Qbsa QbsB QbYR Qb8m QbiZ Qbif Qdl QI8 QE5 QqS Qas QZ QT Qgp Qan QaF Qaa QaG QQ Qba Qbu Qac Qai QJ QaU Qab QN QG Qge.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem Yh7G input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysm msg tx s ->YgC s tx ->Ykl s bs tx msg fence first ev ->evaluate(Yz,s)=(None,t) -> (YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\ Yl t ev 32=Yl s ev 32/\Yeu s t ev rec.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
pose proof(Yh7F input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log)as Pay.
pose proof(proj1(proj1(proj1(proj1(proj2 B)))))as St.
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- refine(Yh6W 255(or_intror(or_introl eq_refl))main start s t ev rec St Site Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(Yj s)ev);rewrite<-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+refine(proj2(YgPm 255(or_intror(or_introl eq_refl))main start s t ev rec(ev+n2w 32)%w St Site Fetch Ms Fr Gap _ _ Run)).
*pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
*intros h y r Hit Eq Eval Good.
change(reached main start(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
change(Yl y ev 32=Yl(Yj s)ev 32);rewrite<-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+destruct(Ygop input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_&_&_&Saved).
destruct(Ygob input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_&_&_&High).
intros p([(i&I& ->)|Hi] &Diff).
*apply Saved;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
*exact(High p Hi).
Qed.
End Qbsb.
Module Q5O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSw QlL Qeb QbT4 QcE QZ Qgp Qb1 Qee QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QaG QbD QaP QQ QbF Qbu Qb7 Qbc Qac Qay QlP QJ Qab QWw QN QG Qao Qge Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Lemma Yh7H {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yce s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yb4 start s ->YZ s ->YEA s base credit ->credit<=30000002 ->source_work YA YR(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->eval(dec_clock s)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock s))pc)Yar=Some(ValWord(w2w b)) -> (forall en u root stack ev rec tail,reached QG.entry_call start Yz en ->reached YR(dec_clock s)Yz en ->Yad s ev ->Yj en=Yj s ->clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaC s ev rec tail ->YaE s ev rec ->YdU s ev ->eval en Yar=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) -> (YF u ev/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\ spendable u ev<=spendable en ev) /\ Yl u ev 32=Yl en ev 32/\Yeu en u ev rec) ->YDk t base/\YGX s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfo s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yk6 _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ym9(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdU s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybp(YaZ(dec_clock s))pc)in*.
pose proof(Yk6 _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call)as((Eu&Ru&Pay) &Len&Watch).
assert(Et:YF t ev)by(unfold YF;now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Obs:Yeu s t ev rec).
{ intros a H;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Watch a H). }
split.
- refine(YgC2 s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(Yty s t ev Aligned);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
exact Len.
- intros _ _ _ _ _.
destruct(YEO(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgCd s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yj t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End Q5O.
Module Qbsc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qup QcE QbJ QaG Qbu Qo2 Qbr QN QjK Qa2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Lemma Yh7I {F}(start s en:state 64 F)child top tail:Yb4 start s ->YaC s child top tail ->scratchStart<=w2n top ->Yk4 s en ->YaC en child top tail/\Ykn child top tail.
Proof.
intros(c&r&frames&root&stack&Live&Nest&Ch&_)Current Lo(High&Keys&_).
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(YmQ s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(YaK _ _ _ Nest))as Geo.
split;[|exact Geo].
destruct Current as(Act&Cur&Old).
split;[rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|]].
change(w2n Yy)with scratchStart in High.
refine(Yay4 s en _ _ _ _ Old _ High).
intros f I;exact(proj2(YbUa _ _ _ _ Geo Lo f I)).
Qed.
End Qbsc.
Module Qbsd.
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
Import QJn QZ QT QU Qaa Qap QaG QQ QvD QN Qa2 Qge QKO Qa7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Lemma Yh7J {F}(s t:state 64 F)ev:mapped s ->YH ev ->YF s ev ->evaluate(YqQ,s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn[YqQ evaluate_body]in Run.
destruct(eval s _)as[[[w]|v|k i]|];try discriminate Run.
destruct(negb _)eqn:B in Run.
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;reflexivity. }
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(panLang.Const(n2w 183600)) (n2w 183600)_ Fn eq_refl Run)as(r&z&Body& ->).
set(en:=unary_entry s(strlit "amount")(n2w 183600))in*.
destruct(Yl en ev 64)as[reg]eqn:R;destruct(Yl en ev 72)as[bank]eqn:K;destruct(Yl en ev 192)as[spill]eqn:S.
exact(Yayb en z ev reg bank spill(n2w 183600)r(proj1 M)Ev eq_refl(YaMY en ev M Fr)(conj R(conj K S))Body).
Qed.
Lemma Yh7K {F}(s t u:state 64 F)parent child:mapped s ->YH parent ->YF s parent ->Ya s(strlit "child")child ->w2n child+280<=w2n parent ->evaluate(YVq,s)=(None,t) ->evaluate(YqQ,t)=(None,u) ->spendable u parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Ev Kid Gap E Refund.
pose proof(YI _ _ _ _ E M)as Mt.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLB parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fn:FLOOKUP(code s)(strlit "incorporate_child_on_error")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_error,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(Var Local(strlit "child"))child _ Fn Kid E)as(r&z&B& ->).
set(en:=unary_entry s(strlit "child")child)in*.
assert(K:Ya en(strlit "child")child)by reflexivity.
destruct(YaLC en z parent child r Ev K Sep B)as(Gl&Add&Keep).
assert(Ez:YF z parent)by(unfold YF;rewrite Gl;exact Ev).
refine(N.le_trans _ _ _(Yh7J(set_locals(locals s)z)u parent Mt Fr Ez Refund)_).
change(spendable z parent<=spendable en parent+spendable en child).
destruct(Add 64(or_introl eq_refl))as(p&c&P&C&T).
assert(S:Ybw z parent 192=Ybw en parent 192).
{ unfold Ybw,Yl;rewrite Keep;[reflexivity|intros i I];intro Eq;apply(proj1(Qa7.YdI parent 192 i ltac:(vm_compute;reflexivity)ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)))in Eq;destruct I as[<-|[<-|[<-|[]]]];discriminate Eq. }
unfold spendable;rewrite S.
assert(L:Ybw z parent 64<=Ybw en parent 64+Ybw en child 64)by(unfold Ybw;rewrite T,P,C;apply YayJ).
lia.
Qed.
End Qbsd.
Module Qbse.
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
Import Qfa Q9a QbjE Qas Qhi QZ QT QCd QDD QzB Qaa Qap QaG QrX QaV QaY QQ QXw QAJ QdT Qes QvD Qct QJ QCG QbEX Qnw QN Qa2 Qge QSt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yh7L(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->Yhs s ev ->w2n rec+104<=w2n ev ->YmA s ev rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall i,i=32 \/i=64 \/i=192 ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest)Bound(Fit&Side)Width Run Flow i Small.
specialize(Side base cap B Cap);unfold Yjb,Ybw in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold Yl;apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
unfold Ymy;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Yh7M(s t:S)args ev rec r:mapped s ->YH ev ->Ya9 s ev rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall i,i=32 \/i=64 \/i=192 ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bound Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YFr s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(Yh7L en z ev rec _ M Fr Ev Stack Bound Bank Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(Yh7L en z ev rec _ M Fr Ev Stack Bound Bank Width Body eq_refl).
Qed.
Section Result.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Theorem Yh7N(s t:S)p ev rec r: (p=YAM \/p=YuE) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yl t ev 32=Yl s ev 32/\spendable t ev=spendable s ev.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YfS7 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:YmA u ev rec).
{ apply(YBq s u ev rec);[|exact Bank].
intros i I;unfold Yl;apply Scratch.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yl t ev i=Yl s ev i).
{ intros i Small;transitivity(Yl u ev i).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[Y1K 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[Y1K 1],u)=(r,t))in Push];eapply(Yh7M u t _ ev rec r Mu Fr(proj1 Iu)Gap Bu);eassumption.
- unfold Yl;apply Scratch.
+rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|].
unfold spendable,Ybw;rewrite !Keep by auto;reflexivity.
Qed.
End Result.
End Qbse.
Module Qbsf.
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
Import Qbsd Qbse Qbgz QbjG Q9a QbjE Qas Qb2 QJn QZ QT QCd QV7 QU QDD Qaa Qap QaG QbD QrX QoL QQ QvD Qay QN Qao Qa2 Qge QPS QVK QSt.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Theorem Yh7O(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YmA u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjW,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->w2n child+280<=w2n parent ->YKO u t parent previous bs tx msg fence first/\ Yl t parent 32=Yl u parent 32/\spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above.
split.
{ exact(Ygq1 s u t child parent previous r bs pl rows n bo arr tx log buf msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow). }
assert(Valid:YAa u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqn YiJ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(Yaz YA YiJ u)as(k&W).
destruct(Yf6u s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqn YVq _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqn YqQ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YdfL a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf6c a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yl c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNQ a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Word:forall q,scratchStart<=w2n q ->YC9 parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YNQ a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bc:YmA c parent previous).
{ apply(YBq u c parent previous);[|exact Bank].
intros i J;unfold Yl;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
destruct(Yh7N bs pl rows n bo arr tx log builder msg fence first c t YAM parent previous r(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow)as(Len&Pay).
rewrite Len,Pay;split.
{ unfold Yl;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa u a _ _(Var Local(strlit "child"))child _ Fn Name Roll)as(ret&last&Body& ->);exact Name. }
assert(Keep:forall p,YH p ->spendable a p=spendable u p).
{ intros p(Lo&Hi&_);change(w2n p+280<=2965299200)in Hi.
unfold spendable,Ybw,Yl;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(Yh7K a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite(Keep parent Fr),(Keep child Fc)in H.
Qed.
End Qbsf.
Module Qbsg.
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
Import QZ QCd Qag QU Qcu QtL QzB Qmt Qaa Qap Qcf QbI QaG QL2 QQ QAJ QvD QJ QN QCo QSh QcI QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64).
Context(Gap:w2n prev+104<=w2n parent).
Context(Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yl t parent i=Yl s parent i) ->Good s ->Good t).
Lemma Yh7P(s t:S):YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->Yyr s scratchStart(w2n prev) ->evaluate(YtP,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(YdeT s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
apply(KeepGood s t);[|exact Gi].
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
intros i I;unfold Yl;apply K;right;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh7Q(s t:S)r:mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->evaluate(Yj3,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:YfJ Yj3 s a).
{ destruct Yaxb as(Calls&Glob&Body).
apply(YDT _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yh0 Yj3 s a(proj1 M)Safe(Yj3,s)(reached_root _ _)release_writes_checked r t Run). }
apply(KeepGood s t);[|exact Gi].
intros i I;unfold Yl;apply HK;destruct I as[<-|[<-|[<-|[]]]];rewrite Off by lia;lia.
Qed.
Lemma Yh7R root(start s t:S)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ s ->YH parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=YjW \/p=YlG) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yyr u scratchStart(w2n prev))) ->evaluate(Yj4,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yj4 in Run;apply(YaxS _ _ _ _ _ _ G)in Run.
pose proof(YbOA _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->Yyr u scratchStart(w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms YjW u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlG u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(Yh7P u t Fr(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(YnA YtP ltac:(unfold Ynh;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem Yh7S root(start s t:S)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ s ->YH parent ->YF s parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=YjW \/p=YlG) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yyr u scratchStart(w2n prev))) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>Yh7R root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq Yj4 Yj3,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yj4,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh7Q u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qbsg.
Module Qbsh.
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
Import Qbsg QZ Que Qag QU QXI Qcu QtL QzB Qap QaG QL2 QQ QvD Qab QN QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yl t parent i=Yl s parent i) ->Good s ->Good t).
Local Lemma good_frame(s t:S):Yj t=Yj s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.
Lemma failed_creation_choice(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160<>panSem.Word(n2w 0) -> (forall x u,Yj x=Yj s ->Ya x(strlit "child")child ->evaluate(YjW,x)=(o,u) ->Good u) ->evaluate(Yj4,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YWV=Some(ValWord(n2w 1)))by(unfold YWV;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[Yj4 YeJ]iota beta zeta in(match Yj4 with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YWV YbOP other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbOP,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbOQ,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlN 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlN 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlN 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(YlY _ _ _ _(QU.Ybj x _ _(n2w 160)Cx)E)as Cell.
assert(NZ:err<>n2w 0)by(intro Z;subst err;exact(Flag Cell)).
assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn[eval];rewrite E;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite T in Choice.
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Choice)].
Qed.
Theorem Yh7T(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160<>panSem.Word(n2w 0) ->YH parent ->YF s parent -> (forall x u o,Yj x=Yj s ->Ya x(strlit "child")child ->evaluate(YjW,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(Yj4,s)=(o,u) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(failed_creation_choice s u child empty o K Ch Empty Flag(fun x z E C R=>Arms x z o E C R F)B F). }
change(evaluate(Seq Yj4 Yj3,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yj4,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh7Q parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qbsh.
Module Qbsi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import QQ Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qbr Qap QbJ.
Import lemmas.
Import QF7.
Import ProtectedGlobal Qa3C QbJ.
Import QJn Q9u.
Lemma Yh7U {F} state_fee op args(s t:state 64 F)r:evaluate(Y85(YbOm state_fee)(Panop op args),s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists amount,eval s(Panop op args)=Some(ValWord amount).
Proof.
intros E Good;set(arg:=Panop op args:exp 64).
assert(A:exists v,eval s arg=Some v).
{ unfold Y85 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;fold arg in E.
destruct(eval s arg)as[v|]eqn:R;[eauto|injection E as<- <-;destruct Good as[Bad|[x Bad]];discriminate Bad]. }
destruct A as(v&R);assert(Word:exists w,v=ValWord w).
{ unfold arg in R;cbn[eval]in R;destruct(extra.OPT_MMAP _ _)in R;[|discriminate R];destruct(EVERY _ _)in R;[|discriminate R].
destruct(pan_op _ _)in R;[injection R as<-;eauto|discriminate R]. }
destruct Word as[w ->];exists w;exact R.
Qed.
Theorem Yh7V {F}(s t:state 64 F)fee op args ev rec tail r:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->evaluate(Y85(YbOm fee)(Panop op args),s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)<=Yhk s((ev,rec)::tail).
Proof.
intros M Ch G Run End;destruct(Yh7U fee op args s t r Run End)as(amount&A).
destruct(YbOp s t fee _ amount ev rec tail r M Ch G A Run End)as(C&W);split;[exact C|lia].
Qed.
End Qbsi.
Module Qbsj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu Qaj.
Import list.
Import QQ Qcs QtL QVW QF7 Qa3 Qaj Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qbr Qap QbJ.
Import lemmas.
Import QF7 Qym.
Import ProtectedGlobal Qa3C QbJ.
Import QJn Qbsi Q9u Qb9I Q8M Qaj Qdb Qab.
Definition Yh7W {F} ev rec tail(p:prog 64):=forall(s t:state 64 F)x,mapped s ->YaC s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")x),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)<=Yhk s((ev,rec)::tail).
Lemma Yh7X {F}(s t:state 64 F)ev rec tail:Yx t=Yx s ->YaC s ev rec tail ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)<=Yhk s((ev,rec)::tail).
Proof. intros Same Ch;destruct(YtL s t ev rec tail Same Ch);split;auto;lia. Qed.
Lemma Yh7Y {F} ev rec tail k sh e q:@Yh7W F ev rec tail q ->@Yh7W F ev rec tail(Dec k sh e q).
Proof.
intros H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:B in E;injection E as -> <-.
destruct(YtL s(set_var k v s)ev rec tail eq_refl Ch)as(Ce&W).
destruct(H(set_var k v s)u x M Ce B)as(Cu&Less).
lazymatch goal with|-YaC ?last _ _ _/\_=>destruct(YtL u last ev rec tail eq_refl Cu)as(Ct&Wt)end;split;[exact Ct|lia].
Qed.
Lemma Yh7Z {F} ev rec tail p q:YmY no_reads p=true ->@Yh7W F ev rec tail q ->@Yh7W F ev rec tail(Seq p q).
Proof.
intros Check H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:P.
- injection E as -> ->;exact(Yh7X s t ev rec tail(YgH _ Yh3 p Check _ _ _(proj1 M)P)Ch).
- destruct(YtL s u ev rec tail(YgH _ Yh3 p Check _ _ _(proj1 M)P)Ch)as(Cu&Wu).
destruct(H _ _ _(YI _ _ _ _ P M)Cu E)as(Ct&Less);split;[exact Ct|lia].
Qed.
Lemma Yh7a {F} ev rec tail name key sh args q: @Y58 F name ->@Yh7W F ev rec tail q ->@Yh7W F ev rec tail(DecCall key sh name args q).
Proof.
intros Pure H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite(proj1 M)in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[o|]z]eqn:B;[destruct o as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[r u]eqn:Q in E;injection E as -> <-.
lazymatch type of Q with evaluate(_,?st)=_=>destruct(YtL s st ev rec tail(Pure _ _ _ _ L(set_locals ls(dec_clock s))_ _(proj1 M)B)Ch)as(Ce&We);destruct(H st u x(YI _ _ _ _ B M)Ce Q)as(Cu&Less)end.
lazymatch goal with|-YaC ?last _ _ _/\_=>destruct(YtL u last ev rec tail eq_refl Cu)as(Ct&Wt)end;split;[exact Ct|lia].
- injection E as -> -> <-;eapply Yh7X;[|exact Ch];exact(Pure _ _ _ _ L(set_locals ls(dec_clock s))_ _(proj1 M)B).
Qed.
Lemma Yh7b {F} ev rec tail fee op args q:Ykn ev rec tail ->@Yh7W F ev rec tail q -> @Yh7W F ev rec tail(Seq(Y85(YbOm fee)(Panop op args))q).
Proof.
intros Geo H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Y85(YbOm fee)(Panop op args),s))as[[r|]u]eqn:P.
- injection E as -> ->;exact(Yh7V s t fee op args ev rec tail _ M Ch Geo P(or_intror(ex_intro _ x eq_refl))).
- destruct(Yh7V s u fee op args ev rec tail _ M Ch Geo P(or_introl eq_refl))as(Cu&Wu).
destruct(H _ _ _(YI _ _ _ _ P M)Cu E)as(Ct&Less);split;[exact Ct|lia].
Qed.
Theorem Yh7c {F} ev rec tail:Ykn ev rec tail ->@Yh7W F ev rec tail(Yh guestFn_create_finish).
Proof.
intro Geo;apply Yh7Y,Yh7Y,Yh7Z;[reflexivity|].
apply Yh7Z;[reflexivity|].
apply Yh7a;[exact(YbTT(strlit "words_of")eq_refl)|].
apply(Yh7b _ _ _ false);[exact Geo|].
apply(Yh7b _ _ _ true);[exact Geo|].
intros s t x M Ch E;exact(False_rect _(Yf25 s t x(proj1 M)E)).
Qed.
End Qbsj.
Module Qbsk.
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
Import Qwa QZ QT Qbsj Qea QbJ QQ Qbr QN QjK Qa2 Qge.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yh7d {F}(en z:state 64 F)child rec tail err:mapped en ->YaC en child rec tail ->Ykn child rec tail ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->spendable z child<=spendable en child.
Proof.
intros M Ch Geo Run.
pose proof(proj2(Yh7c child rec tail Geo en z err M Ch Run))as Bound.
destruct(Ygkg en child z err M(proj1 Ch)Run)as(_&_&_&Keep).
pose proof(proj1(Yaz6 _ _ _ Geo))as Roof.
destruct Geo as(Fr&Gap&Old).
assert(Same:Yhk z tail=Yhk en tail).
{ apply(Y83 en z tail _ Old).
intros a(Sep&_);apply Keep;intros i I;apply YWr;[exact Sep|exact Roof|cbn in I;lia]. }
assert(Bit:YgL z child rec=YgL en child rec).
{ unfold YgL,Ybw,Yl.
rewrite !Keep;[reflexivity| |].
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !YxH in Eq by lia;lia. }
change(spendable z child+1+YgL z child rec+Yhk z tail<=spendable en child+1+YgL en child rec+Yhk en tail)in Bound.
lia.
Qed.
End Qbsk.
Module Qbsl.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q2k QJn QZ QT QU Q5Z Qqe QK5 QWF Qap QaO QaK Qam QaG Qtb QQ Qbr QN Qa2 Qge QKO Qc9 QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst Yi evaluate.
Theorem Yh7e {F}(s t:state 64 F)child:mapped s ->YH child ->YF s child ->evaluate(Ygki,s)=(None,t) ->spendable t child<=spendable s child.
Proof.
intros M Fr Ev Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yl en child 64)as[reg]eqn:R;destruct(Yl en child 192)as[spill]eqn:S.
pose proof(Yfl en child 64 reg Ev(Ycr en child 64 M Fr ltac:(lia)eq_refl)R)as G.
pose proof(Yfl en child 192 spill Ev(Ycr en child 192 M Fr ltac:(lia)eq_refl)S)as D.
change(spendable z child<=spendable en child).
rewrite(Yaya en child reg spill R S);exact(YayK en z child reg spill rv Ev G D Body).
Qed.
Theorem Yh7f {F}(s t:state 64 F)child err:mapped s ->YH child ->YF s child ->Ya s(strlit "err")err ->evaluate(Ygkj,s)=(None,t) ->spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Run.
assert(Fn:FLOOKUP(code s)(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(Var Local(strlit "err"))err _ Fn Err Run)as(rv&z&Body& ->).
set(en:=unary_entry s(strlit "err")err)in*.
destruct(Yl en child 64)as[reg]eqn:R;destruct(Yl en child 184)as[spent]eqn:S.
pose proof(Yfl en child 64 reg Ev(Ycr en child 64 M Fr ltac:(lia)eq_refl)R)as G.
pose proof(Yfl en child 184 spent Ev(Ycr en child 184 M Fr ltac:(lia)eq_refl)S)as D.
change(spendable z child<=spendable en child).
destruct(Yahf en z child spent reg err rv Ev eq_refl D G Body)as(Zero&_).
pose proof(YayL en z child spent reg err rv Ev eq_refl D G Body)as Spill.
unfold spendable,Ybw;change(memory z(child+n2w 64)%w)with(Yl z child 64)in Zero;rewrite Zero,Spill,R;cbn;lia.
Qed.
Theorem Yh7g {F}(s t:state 64 F)child err empty:mapped s ->YH child ->YF s child ->Ya s(strlit "err")err ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ygko,s)=(None,t) ->spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Empty Run.
destruct(YNv _ _ _ _ Run)as(v&Refill&End).
destruct(YNv _ _ _ _ End)as(w&Halt&Clear).
destruct(Ygkm s v child M Fr Ev Refill)as(Gv&Wv).
assert(Ev':YF v child)by(unfold YF;now rewrite Gv).
assert(Errv:Ya v(strlit "err")err).
{ unfold Ya;rewrite(Yl4 _ Ygki eq_refl _ _ _ Refill Logic.I);exact Err. }
destruct(Ygkn v w child err(YI _ _ _ _ Refill M)Fr Ev' Errv Halt)as(Gw&Flag&Ww).
assert(Ew:YF w child)by(unfold YF;now rewrite Gw,Gv).
assert(EmptyW:FLOOKUP(globals w)(strlit "evm_empty")=Some(ValWord empty))by(now rewrite Gw,Gv).
destruct(YNv _ _ _ _ Clear)as(z&A&B).
destruct(Ybr _ _ _ _ A)as(_&G).
destruct(Ybr _ _ _ _ B)as(_&J).
assert(Ez:YF z child)by(unfold YF;rewrite G;exact Ew).
destruct(YbT _ _ _ _ _ _(YdQ _ _ _ 120 Ew) (EmptyW:eval w(Var Global(strlit "evm_empty"))=_)A)as(_&_&X).
destruct(YbT _ _ _ _ _ _(YdQ _ _ _ 128 Ez) (eq_refl:eval z(panLang.Const(n2w 0))=_)B)as(_&_&Y).
pose proof(Yh7e s v child M Fr Ev Refill)as A1.
pose proof(Yh7f v w child err(YI _ _ _ _ Refill M)Fr Ev' Errv Halt)as A2.
assert(Keep:spendable t child=spendable w child).
{ unfold spendable,Ybw,Yl;rewrite !Y,!X by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity. }
lia.
Qed.
End Qbsl.
Module Qbsm.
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
Import Qbh3 QbXg Qno QA1 Qbsk Qbsl Qas QZ QT QU QPO Q5Z QD7 QWF Qaa Qap Qym QbJ QaG Qtb QaE QQ Qbr Qab Qaj QN Qa2 Qge.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem Yh7h(s en z h last t:state 64 F)child err empty rec tail:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf27,h)=(None,last) ->Yj t=Yj last ->YaC s child rec tail ->Ykn child rec tail ->spendable t child<=spendable s child.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Chain Geo.
destruct(Ygkr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(Ygkt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Ygku head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YNv _ _ _ _ Handler)as(u&Restore&Tail).
destruct(Ygks h u Mh Restore)as(e&w&E&W&T).
destruct(YgNW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Yl4 _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
pose proof(Yh7g u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
assert(U:spendable u child=spendable h child).
{ unfold spendable,Ybw,Yl;destruct Fr as(L&Roof&_).
change(w2n child+280<=2965299200)in Roof.
pose proof(proj1 High)as Hhi;change(forall a,scratchStart<=w2n a ->memory u a=memory h a)in Hhi;rewrite !Hhi by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Pre;exact M).
assert(Eq:Yx en=Yx s)by(change(Yx(Yj en)=Yx(Yj s));now rewrite Pre).
pose proof(proj1(YtL s en child rec tail Eq Chain))as Ce.
pose proof(Yh7d en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(Yj t)child<=spendable(Yj s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(Yj h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.
End Handler.
End Qbsm.
Module Qbsn.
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
Import Qbsm QbXh Q8L Qbh4 Qno QA1 Qas QZ QU QjO Qcs Qaa Qap QbJ QaG QaE QQ Qbr QJ QN Qa2 Qge.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem Yh7i(s en mid:state 64 F)child message empty rec tail:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcH en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcH,en)=(None,mid) ->YaC en child rec tail ->Ykn child rec tail ->returned_deposit s en mid child message \/spendable mid child<=spendable en child.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Chain Geo.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgNZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)as((Gm&Pres) & (High&Keys&_) &Replay&Records&Pass).
pose proof High as Hhi.
change(forall a,scratchStart<=w2n a ->memory mid a=memory en a)in Hhi.
destruct Fr as(L&Roof&_);change(w2n child+280<=2965299200)in Roof.
unfold spendable,Ybw,Yl;rewrite !Hhi by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(Ygl0 _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(Yh7h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en d done h last mid child err empty rec tail Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Chain Geo).
Qed.
End Prefix.
End Qbsn.
Module Qbso.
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
Import QI5 Qbh1 Qbh5 Qbsn Qbh4 Qno QA1 Qbh0 QbRJ Q3q Q5D QbZ Qup Qbgz Qbgx QXj Qas QZ QU QjO Qcs QtL Qaa Qym QbJ QaG QaE QQ QPW Qbr QJ Qab Qaj Qbv QN Qge.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition Yh7j(s z:S)child rec parent prev message result:Prop:=exists en mid,reached finish_body s YcH en/\Yj en=Yj s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")message/\ evaluate(YcH,en)=(None,mid) /\Live en/\G en/\ (~YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->spendable mid child<=spendable s child/\G mid/\Ygkw en mid child/\Ygc en mid tx msg/\Yl mid child 160<>panSem.Word(n2w 0) /\ Ycb en mid bs tx msg fence first/\Yr0 en mid bs tx msg/\ exists u last,reached finish_body s YeJ u/\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")message/\ Yj u=Yj(YfY mid parent prev) /\ evaluate(YeJ,u)=(Some result,last) /\ Yj last=Yj z/\ Ya u(strlit "child_mark")(load_table(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\ YKO s u parent prev bs tx msg fence first).
Theorem Yh7k(before s z:S)child rec parent prev message result rest:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->evaluate(finish_body,s)=(Some result,z) ->YaC s child rec((parent,prev)::rest) ->Ykn child rec((parent,prev)::rest) ->Yh7j s z child rec parent prev message result.
Proof.
intros M Gs Ls Fit Before After Low Ord(J&ev&r&p&pr&k&m& (_&_& (empty&Empty) &_) &_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Flow Run Chain Geo.
destruct(creation_cut s z child rec parent prev message result(proj1 M)Flow Cur A Link Run)as(en&mid&Path&Frame&K&Ch&Ms&Pre&Next).
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge _)))))))).
intro Fail.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
assert(Ae:YF en child)by(change(YF(Yj en)child);rewrite Frame;exact A).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal(@globals _ _)Frame:globals en=globals s);exact Empty).
assert(Eq:Yx en=Yx s)by(change(Yx(Yj en)=Yx(Yj s));now rewrite Frame).
pose proof(proj1(YtL s en child rec _ Eq Chain))as Ce.
split.
{ destruct(Yh7i head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en mid child message empty rec _(proj1 M)Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre Ce Geo)as[Normal|Pay].
- exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))).
- change(spendable mid child<=spendable(Yj s)child);rewrite<-Frame;exact Pay. }
destruct(Ygl2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en mid child message empty(proj1 M)Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre)as[Normal|(Gm&High&Records&Flag&Pres&Replay)].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
refine(conj Gm(conj High(conj Records(conj Flag(conj Pres(conj Replay _)))))).
assert(Hi:forall a,scratchStart<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite<-Mem;exact(proj1 High a H(YOe child a Fc L)). }
destruct Fp as(Lp&Roof&_).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yl mid rec 8=panSem.Word prev).
{ rewrite<-(proj1(proj2 Link));unfold Yl;apply Hi;rewrite Yq by lia;lia. }
destruct(Next R8)as(u&last&At&Ev&Rc&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer).
exists u,last;refine(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _))))))))).
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|HighA] &_);rewrite Mu0;apply Hi;try rewrite Yq by lia;lia.
- refine(Yfr s en u _ _ _ _ _(Ya0 _ _ _ _ _ _ _ Frame)_).
refine(Yfr en mid u _ _ _ _ _ Pres _).
exact(Yfr _ _ _ _ _ _ _ _(proj1(YgkL mid parent prev bs tx msg fence first)) (Ya0 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yl;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
pose proof(YRL s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
exact(proj2(Replay(proj1(YAX s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yl;rewrite Mu0;apply Hi;rewrite Yq by lia;lia.
Qed.
End Switch.
End Qbso.
Module Qbsp.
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
Import QbjH Qbh5 Qbsf Qbsh Qbso Qbh0 QbRJ Q5D Qup Qbgz Q9a QbjE QXj Qas QZ Qaa QaG QbD QrX QoL QQ QL9 QPW Qct Qab QaR QN Qa2 Qge QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh7l(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest:mapped s ->YmA s parent prev ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YKO s z parent prev bs tx msg fence first/\ Yl z parent 32=Yl s parent 32/\ spendable z parent<=spendable s parent+spendable s child.
Proof.
intros M0 B0 E0 R0 F0 T0 N0;split.
{ refine(proj1(Ygq2 before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest M0 B0 E0 R0 F0 _ N0)).
destruct T0 as(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed).
exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(fun H=>proj2(Failed H)))))))))). }
revert M0 B0 E0 R0 F0 T0 N0.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(Ygl3 s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YOe child a Fc(or_intror L)))).
assert(St:Ya9 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygl5 s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YBX s en mid bs tx msg(YAX s en bs tx msg Frame)Replay(YRL s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YfD bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(YpV mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg6H mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygl6 s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygl6 s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yj en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YX7 mid parent).
{ apply(YdfF s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YTf mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Flag. }
set(Credit:=fun y:S=>Yl y parent 32=Yl s parent 32/\spendable y parent<=spendable s parent+spendable s child).
change(Credit(Yj z));rewrite<-End;change(Credit last).
refine(Yh7T parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,Ybw;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:YeN x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(YjP mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:YmA x parent prev).
{ apply(YBq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Yh7O mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above)as(_&Len&Pay).
unfold Credit;split.
- rewrite Len;unfold Yl;rewrite MemX;apply Slot;lia.
- assert(P:spendable x parent=spendable s parent).
{ unfold spendable,Ybw;rewrite<-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold Yl;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,Ybw,Yl;now rewrite MemX).
lia.
Qed.
End Qbsp.
Module Qbsq.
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
Import QkZ QbOt QKh QZ QT QbAr QbAo QU QD6 QE1 Q8e Qmt Qaa Qap QfB QaG QrX QUO QQ Q3S QRk QCn QwM Qac Qgb Qay QY5 Qbr Q8g QJ Qbv Q3y Qey QY QN QCo QbRq Qao Qa2 Qge QPS Qae Qbb Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition Yh7m(parent a:word 64):Prop:=a=(parent+n2w 88)%w \/a=(parent+n2w 64)%w \/a=(parent+n2w 192)%w.
Theorem Yh7n {F}(s t:state 64 F)parent child hp:let P:=Yh7m parent in mapped s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->a<>(parent+n2w 96)%w) ->YjJ s parent P ->Yws s P ->evaluate(Ydt,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros P M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(YbOB Ydt s s t child None(proj1 M)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(Yaz YA Ydt s)as(k&W).
destruct(YCb _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(en:=YaxT s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof Ev as Evc;change(YF en parent)in Evc.
assert(Ch0:Ya en(strlit "child")child)by reflexivity.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLB parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YbO5 en z parent child rv(proj1 Me)Evc Ch0 Sep)as(u&last&Cut&Back&Cu&Credit&At&Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycr en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yf7F en u parent P Fr Prefix Own)as Owned.
pose proof(Yg7v s u last parent hp rv P M Fr Ev Hp Hi Band Pub Away Union(reached_trans _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
assert(Same:spendable z parent=spendable u parent).
{ unfold spendable,Ybw,Yl;rewrite Back,(Keep _(or_intror(or_introl eq_refl))),(Keep _(or_intror(or_intror eq_refl)));reflexivity. }
change(spendable z parent<=spendable en parent+spendable en child);rewrite Same;exact Credit.
Qed.
Theorem Yh7o {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcG u parent previous ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->evaluate(Ydt,u)=(None,t) ->spendable t parent<=spendable u parent+spendable u child.
Proof.
intros C In Pk Low Gap Mu Fr Above Ch I Logs Floor Run.
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(P:=Yh7m parent).
assert(Where:forall a,P a ->w2n parent<=w2n a/\w2n a<>w2n parent+96).
{ intros a[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:forall a,P a ->scratchStart<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->a<>(parent+n2w 96)%w).
{ intros a A Eq;specialize(Where a A);subst a;rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Pk as(tab&kk&nn&oo&cc&sz&st&Htab&Ready&Order0&OwnLog&Bound&Later&Clear).
pose proof Order0 as(_&O0&N0&K0&Tb).
assert(Log:YjJ u parent P).
{ destruct OwnLog as(l&data&count&cap&Slot&Vec&Ll&Top&Pos&Fit&Span&Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A[(j&J& ->)|Cell];specialize(Where _ A).
- cbn in J;rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:Yws u P).
{ pose proof(Yf8m u parent previous(YfC u parent previous Pk))as Own0.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold Yl in Htab;now rewrite Htab).
assert(D0:QbAr.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf8e u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yf8f u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfR4 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A.
exact(YfHI u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(Yf8V u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite<-Etab;unfold load_table;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf8R u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:YnX en tab kk nn oo cc sz st).
{ refine(YWM u en tab kk nn oo cc sz st Ready(YbH _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros a A;specialize(Where _ A).
split;[change(w2n Yy)with scratchStart;lia|unfold YGl,Yuk;lia]. }
exact(Yh7n u t parent child hp Mu Fr Above(proj1(proj1 I))Ch Ptr Limit(fun a A=>or_intror(High a A)) (or_introl eq_refl)Away Log Union Run).
Qed.
End Qbsq.
Module Qbsr.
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
Import QA1 Qbsq Qbse Qbgz Q9a QbjE QbjL QbOs QbOt Qas QZ QCd QU QDD QzB Qmt Qap QfB QrX QQ QAJ QY5 Qey QN Qge Q74.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7p(head u v:state 64 HostMemory.HostMemory)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YmA u parent previous ->Yl u parent 216=Word(n2w 0) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcG u parent previous ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->evaluate(YlG,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YKO u v parent previous bs tx msg fence first/\ Yl v parent 32=Yl u parent 32/\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
split.
{ exact(Ygq8 head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok). }
unfold YlG in Arm.
destruct(Yqn Ydt YuE _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yl c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YB3;cbn;tauto);exact Zero).
assert(Bc:YmA c parent previous).
{ apply(YBq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YB3;cbn in Hit|- *;tauto. }
destruct(Yh7N bs pl rows n bo arr tx log builder msg fence first c v YuE parent previous o(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Low Gap Bc Ic ZeroC Tail Ok)as(Len&Pay).
rewrite Len,Pay;split;[apply Fields;unfold YB3;cbn;tauto|].
exact(Yh7o u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ).
Qed.
End Qbsr.
Module Qbss.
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
Import Qbsf Qbsg QA1 Qbh0 QbZ Qbsr Qbgz QbjI Qbgx Q9a QbjF QbjE Qbh6 QXj QbOt Qb5 Qas QZ Qcs QfB QaG QbD QrX QQ QL9 QbS4 QPW QAJ QvD QY5 QJ Qab QtD Qey QN QSh Qdu Qa2 Qge QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh7q(head before s t:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop child rec parent previous kind message rest result:Ytb before s child rec parent previous kind message rest ->kind<>n2w 2 ->YmA s parent previous ->mapped s ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YEE bs pl rows n bo arr tx log buf msg fence first s -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(finish_body,s)=(Some result,t) ->YKO s t parent previous bs tx msg fence first/\ Yl t parent 32=Yl s parent 32/\ spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Pl Bo Gs Ready Flow Run.
pose proof Head as(C&L&_&_&_&_&Ahead&_&_&A&R&EnLink).
set(builder:=BuilderKeyBuffer buf)in*.
set(G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
destruct Ready as(Joint&e&r&p0&prev&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&Floor&Rlog).
pose proof Stack as(Ev0&Cur0&_);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&P16&P40).
pose proof EnLink as(L0&L8&L16&L40).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
rewrite L16 in P16;injection P16 as<-;rewrite L40 in P40;injection P40 as<-.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8z s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)EnLink Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YwU;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:YeN u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YjP s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfHL;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcG u parent previous).
{ apply(YoF s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Ywe u parent fence)by(unfold Ywe,Yl;rewrite Mem;exact Floor).
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(BankU:YmA u parent previous).
{ apply(YBq s u parent previous);[intros;unfold Yl;now rewrite Mem|exact Bank]. }
assert(Initial:YKO s u parent previous bs tx msg fence first).
{ refine(conj Ev(conj Cur(conj _(conj _(conj _ _))))).
- intros a H;now rewrite Mem.
- exact(Yfr s(YfY s parent previous)u _ _ _ _ _(proj1(YgkL s parent previous bs tx msg fence first)) (Ya0 _ _ _ _ _ _ _ Frame)).
- intros;unfold Yl;now rewrite Mem.
- intros;unfold Yl;now rewrite Mem. }
set(Credit:=fun z:S=>Yl z parent 32=Yl s parent 32/\ spendable z parent<=spendable s parent+spendable s child).
assert(Arms:forall p v o,(p=YjW \/p=YlG) ->reached finish_body s p u ->evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) -> (YKO s v parent previous bs tx msg fence first/\ Credit v) /\(o=None ->Yyr v scratchStart(w2n previous))).
{ intros p v o Which LocalSite Arm Ok;split.
2:{ intro Eq;subst o;exact(Ygq3 head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
assert(H:YKO u v parent previous bs tx msg fence first/\ Yl v parent 32=Yl u parent 32/\ spendable v parent<=spendable u parent+spendable u child).
{ destruct Which as[->| ->].
- exact(Yh7O s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu BankU Zero View Arm Ok Above).
- exact(Yh7p head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu BankU Zero Pl Bo Gu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Ok).
}
destruct H as(Out&Len&Pay);split;[exact(Ygpz s u v _ _ _ _ _ _ _ Initial Out)|].
unfold Credit;unfold spendable,Ybw,Yl in Len,Pay|- *;rewrite Mem in Len,Pay;auto. }
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- refine(YgkS s last t _ _ _ _ _ _ _(eq_sym End)_).
refine(YglE s bs tx msg fence first parent previous Low Gap Limit finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
intros p v o W J E F;destruct(Arms p v o W J E F)as((H&_) &D);auto.
- change(Credit(Yj t));rewrite<-End.
change(Credit last).
refine(Yh7S parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
+intros x y Same;unfold Credit,spendable,Ybw;rewrite !Same by(cbn;tauto);auto.
+intros p v o W J E F;destruct(Arms p v o W J E F)as((_&H) &D);auto.
Qed.
End Qbss.
Module Qbst.
Import asm.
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
Import QbcW QA1 Qbsq Qbse Q9a QbjE QbOs QbOt Qas QZ QCd QU QDD QXI Qmt Qaa Qap QfB QaG QrX QQ QY5 Qct Qey QN Qa2 Qge Q74 QbcV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_result_slots(s t:S)ev rec r:mapped s ->YH ev ->Ya9 s ev rec ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->evaluate(YJJ,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall i,List.In i[32;64;192] ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr(Act&Cur& (empty&Emp) &Stack)Low Gap Bank Run Flow.
destruct(YgYc s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(YBq s x ev rec Slots Bank)as Bk.
assert(Sx:Ya9 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
intros i I;unfold Yl;rewrite(f_equal(@memory _ _)End:memory t=memory z).
fold(Yl z ev i);rewrite(Yh7M x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Gap Bk Push Flow i ltac:(cbn in I;lia)).
apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem Yh7r(head u v:state 64 HostMemory.HostMemory)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YmA u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcG u parent previous ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->evaluate(YxR,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Yl v parent 32=Yl u parent 32/\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqn Ydt YJJ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:YmA c parent previous).
{ apply(YBq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YB3;cbn in Hit|- *;tauto. }
pose proof(creation_result_slots c v parent previous o(YI _ _ _ _ Succ Mu)Fr(proj1 Ic)Low Gap Bc Tail Ok)as Slots.
split;[rewrite Slots by(cbn;tauto);apply Fields;unfold YB3;cbn;tauto|].
pose proof(Yh7o u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
unfold spendable,Ybw in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End Qbst.
Module Qbsu.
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
Import Qbsg QZ Que Qag QU QXI Qcu QtL QzB Qap QaG QL2 QQ Qab QN QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yl t parent i=Yl s parent i) ->Good s ->Good t).
Local Lemma good_frame(s t:S):Yj t=Yj s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.
Lemma normal_creation_choice(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160=panSem.Word(n2w 0) -> (forall x u,Yj x=Yj s ->Ya x(strlit "child")child ->Ya x(strlit "empty")empty ->evaluate(YxR,x)=(o,u) ->Good u) ->evaluate(Yj4,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YWV=Some(ValWord(n2w 1)))by(unfold YWV;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[Yj4 YeJ]iota beta zeta in(match Yj4 with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YWV YbOP other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbOP,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbOQ,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlN 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlN 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlN 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(YlY _ _ _ _(QU.Ybj x _ _(n2w 160)Cx)E)as Cell.
change(Yl s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as<-.
assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(YxR,x)=(r,v))in Choice.
assert(Ex:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Ex Choice)].
Qed.
Theorem Yh7s(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160=panSem.Word(n2w 0) ->YH parent ->YF s parent -> (forall x u o,Yj x=Yj s ->Ya x(strlit "child")child ->Ya x(strlit "empty")empty ->evaluate(YxR,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(Yj4,s)=(o,u) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_creation_choice s u child empty o K Ch Empty Flag(fun x z E C Emp R=>Arms x z o E C Emp R F)B F). }
change(evaluate(Seq Yj4 Yj3,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yj4,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh7Q parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qbsu.
Module Qbsv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8M Qwa QYF QJn QZ QT QU QAH QbRU Qap Q9u Qbk QaG Qtb QQ Qac QQr Qbsi QJ QB3 Qaj Q3Z QN Qa2 Qge QaA.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import extra.
Local Opaque evaluate Yi.
Lemma Yh7t {F} fee op args(s t:state 64 F)ev:mapped s ->YH ev ->YF s ev ->evaluate(Y85(YbOm fee)(Panop op args),s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
destruct(Yh7U fee op args s t None Run(or_introl eq_refl))as(amount&A).
pose proof(gas_fee_lookup fee)as Fn;rewrite<-(proj1 M)in Fn.
destruct(YYa s t _ _ _ _ _ Fn A Run)as(ret&z&Call& ->).
set(en:=unary_entry s(strlit "amount")amount)in*.
change(spendable z ev<=spendable en ev).
assert(Amt:Ya en(strlit "amount")amount)by reflexivity.
destruct fee.
- destruct(Yl en ev 64)as[reg]eqn:R;destruct(Yl en ev 72)as[bank]eqn:B;destruct(Yl en ev 192)as[spill]eqn:S.
exact(YbOZ en z ev reg bank spill amount ret(proj1 M)Ev Amt(YaMY en ev M Fr)(conj R(conj B S))Call).
- pose proof(YfKI en z ev amount ret M Fr Ev Amt Call);lia.
Qed.
Theorem Yh7u {F}(s t:state 64 F)child message ret:YH child ->mapped s ->YF s child ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->evaluate(body,s)=(Some(panSem.Return ret),t) ->exists n c last,reached body s YEq c/\Ya c(strlit "n")n/\w2n n<=65536/\ Yl s child 128=panSem.Word n/\Ya c(strlit "msg")message/\YF c child/\ spendable c child<=spendable s child/\YNI s c child/\evaluate(YEq,c)=(Some(panSem.Return ret),last) /\ Yx last=Yx t.
Proof.
intros Fr M A Kid Msg Run.
destruct(Yg6u s t child ret Kid Run)as(n&x&u&Length&Message&Size&Nx&Cx&Dx&Same&End&Site&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:YNI s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0100.Qwa.Move s child s x M Same Dx(Qbk.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YcRm in Tail;cbn[Yh guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&p&ls&rt&val&z&last&Args&Look&_&Words&At&Fees& ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbTT(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:YNI s a child)by(exact(ProofBatch0100.Qwa.Move s child x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest a _ _(YnG q eq_refl)Fees)as(b&Reg&Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest b _ _(YnG q eq_refl)Fees')as(c&Bank&Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0100.Qwa.fee_fields s child q eq_refl a None b Ma(conj Pa Aa)Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0100.Qwa.fee_fields s child q eq_refl b None c(YI _ _ _ _ Reg Ma)Pb Bank I)as Pc end.
assert(Visit:reached body s YEq c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Yl4(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Yl4(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Yl4(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Yl4(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
pose proof(Yh7t false _ _ a b child Ma Fr Aa Reg)as Pay1.
pose proof(Yh7t true _ _ b c child(YI _ _ _ _ Reg Ma)Fr(proj2 Pb)Bank)as Pay2.
assert(Eq:spendable a child=spendable s child).
{ change(spendable z child=spendable s child);unfold spendable,Ybw,Yl.
rewrite(f_equal fst Read:memory z=memory x),(f_equal fst Same:memory x=memory s);reflexivity. }
assert(Pay:spendable c child<=spendable s child)by lia.
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj(proj2 Pc)(conj Pay(conj(proj1 Pc)(conj Install End))))))))).
unfold Ya;rewrite McSlot;exact Msg.
Qed.
End Qbsv.
Module Qbsw.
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
Import QI5 Qwa Qbh4 Qbsv QbjV QbjX Qno QA1 Q3q QbZ Qup QbjZ Qas QZ QT QU Qcs Qaa Qap Qbk QaG QaE QQ Qac QJ Qab Qaj QY QaR QN Qa2 Qge Qae Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.
  Theorem Yh7v {F}(s en mid:state 64 F)child message hp:YH child ->mapped en ->YF en child ->Yn en hp ->w2n hp<=w2n Yy ->returned_deposit s en mid child message ->exists c x y rv n key,reached finish_body s(Yh guestFn_set_code)x/\ spendable x child<=spendable en child/\mapped c/\mapped x/\YNI en c child/\ Yl en child 128=panSem.Word n/\w2n n<=65536/\ Ya x(strlit "code")hp/\Ya x(strlit "code_len")n/\Ya x(strlit "addr")key/\ Yl x message 32=panSem.Word key/\ w2n hp+w2n n<=w2n Yy/\ table_heap_frame c x hp(Yac hp(n+n2w 8)%w) /\ globals x=globals c|+ (strlit "heap_ptr",ValWord(Yac hp(n+n2w 8)%w)) /\ (forall a,scratchStart<=w2n a ->memory x a=memory c a) /\ evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\ Yx mid=Yx y/\memaddrs mid=memaddrs y/\be mid=be y.
Proof.
intros Fr M A H Cap(_&d&done&ret&At&Ch&Ms&Pre&Run&End).
assert(Md:mapped d)by(change(mapped(Yj d));rewrite Pre;exact M).
assert(Ad:YF d child)by(change(YF(Yj d)child);rewrite Pre;exact A).
destruct(Yh7u d done child message ret Fr Md Ad Ch Ms Run)as(n&c&last&Visit&Narg&Small&Size&Msg&Active&Pay&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ Md Visit)as Mc.
assert(C:YNI en c child)by(change(YNI(Yj d)c child)in Fee;rewrite Pre in Fee;exact Fee).
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 C);exact H).
destruct(YgqM c last hp n ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Heap&Globals&Body&Close& (m&key&LocalMsg&Addr&Cell) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Enter.
exists c,x,y,rv,n,key.
assert(Deb:spendable x child<=spendable en child).
{ change(spendable c child<=spendable(Yj d)child)in Pay;rewrite Pre in Pay.
assert(Same:spendable x child=spendable c child).
{ destruct Fr as(Lo&Roof&_);change(w2n child+280<=2965299200)in Roof.
unfold spendable,Ybw,Yl;rewrite !High by(change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
now rewrite Same. }
split;[exact(reached_trans _ _ _ _ _ _ At Enter)|split;[exact Deb|]].
refine((conj Mc(conj(path_mapped _ _ _ _ Md Enter) (conj C(conj _(conj Small(conj Code(conj Len(conj Addr(conj Cell(conj Limit(conj Heap(conj Globals(conj High(conj Body _))))))))))))))).
- change(Yl(Yj d)child 128=panSem.Word n)in Size;rewrite Pre in Size;exact Size.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
rewrite(f_equal(@Yx _)End:Yx mid=Yx done),<-Back, (f_equal(@Yx _)Close:Yx last=Yx y).
split;[reflexivity|split].
+rewrite(f_equal(@memaddrs _ _)End:memaddrs mid=memaddrs done),D, <-(f_equal(@memaddrs _ _)Close:memaddrs last=memaddrs y),Di,(proj2 Mc),(proj2 Md);reflexivity.
+rewrite(f_equal(@be _ _)End:be mid=be done),B, <-(f_equal(@be _ _)Close:be last=be y),Bi,(reached_byte_order _ _ _ _ Visit);reflexivity.
Qed.
Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem Yh7w(s en mid:state 64 F)child message:mapped en ->YF en child ->YH child ->G en ->Live en ->returned_deposit s en mid child message ->exists x y rv hp len key,reached finish_body s(Yh guestFn_set_code)x/\ spendable x child<=spendable en child/\table_heap_frame en x hp(Yac hp(len+n2w 8)%w) /\mapped x/\G x/\Live x/\YF x child/\ Yn x(Yac hp(len+n2w 8)%w) /\ Ya x(strlit "code")hp/\Ya x(strlit "code_len")len/\Ya x(strlit "addr")key/\ Yl x message 32=panSem.Word key/\w2n len<=65536/\w2n hp+w2n len<=w2n Yy/\ Ycb en x bs tx msg fence first/\Ygc en x tx msg/\Yr0 en x bs tx msg/\ Ygkw en x child/\Yl x child 160=panSem.Word(n2w 0) /\ evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\ Yx mid=Yx y/\memaddrs mid=memaddrs y/\be mid=be y.
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp&os&fs&ws&H&Al&Cap&_).
destruct(Yh7v s en mid child message hp Fr M A H Cap Ret)as(c&x&y&rv&len&key&At&Pay&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YW6 en c x child _ _ Fr Fee Heap)as Step.
destruct(YgqO head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step(eq_trans Gl(f_equal(fun g=>g|+ (strlit "heap_ptr",ValWord(Yac hp(len+n2w 8)%w))) (proj1 Fee))))as(Gx&Lx).
destruct(YgqI en x bs pl rows n bo arr tx log builder msg fence first _ _ Step(YpV en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P&C&R).
destruct(YgqJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yl x child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Pay|split;[exact Step|]]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step) (conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Back)))))))))))))))))).
Qed.
End Install.
End Qbsw.
Module Qbsx.
Import Qc1 Qd4.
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
Import Qbjb QfZ Qbsw Qbh4 Qno QA1 Qdl Q5D QbjR Qbk8 Qbja Qbk9 QZ QT Qcs Qan Qaa Qap QaE QQ Qba Qai QJ QY QN QG Qa2 Qge QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7x input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped en ->G en ->Live en ->YDC en child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->YcA bs tx msg fence first en child ->Yl en child 112=panSem.Word message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->returned_deposit s en mid child message ->spendable mid child<=spendable en child.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Fr Rlo Gap Sp Low Ret.
destruct Child as((A&Cur& (ew&Empty) &Stack) &Buf&Links&Reads).
destruct(Yh7w head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)as(x&y&rv&hp&len&key&At&Pay&Heap&Mx&Gx&Lx&Ax&H&Code&Len&Addr&Cell&_&_&Res&Calls&R&Safe&Zero&Body&Back&Dom&Byte).
assert(Sep:Ycp bs tx msg fence first x key).
{ destruct Loc as(pm&addr&Ptr&Field&Held&Where).
rewrite Msg in Ptr;injection Ptr as<-.
assert(E:Yl x message 32=Yl en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yl;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YOe _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as<-.
destruct Held as[K|K];[now left|right;exact(Yca en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(YgrI start x y rv Map Base(reached_trans _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx&Cells).
assert(Cx:YDC x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(Ygl5 en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Ygl6 en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
pose proof(YgrH input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key YcZ YcY YG rv D Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body)as(Effect&Wxy).
pose proof Effect as(Gy&Ly&_).
pose proof(YgqV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)y mid(YI _ _ _ _ Body Mx)Gy Ly Back Dom Byte)as End.
destruct(YgqQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y mid Effect End)as(Gm&Lm&Prot&Pr&Ca&Rep).
pose proof(YgqD x mid child rec bs tx msg Fr Prot Rep Cx)as Cm.
destruct(Prot sp ltac:(rewrite(proj2 Safe)by(cbn;tauto);exact Sp))as(W&K&Dt&Grow).
assert(Same:spendable mid child=spendable x child).
{ unfold spendable,Ybw,Yl.
destruct Fr as(_&Roof&_);assert(B:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite !W by(rewrite Yq by lia;lia);reflexivity. }
now rewrite Same.
Qed.
End Qbsx.
Module Qbsy.
Import Qc1 Qd4.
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
Import HostMemory.
Import asm.
Import extra.
Import QuV QI5 Qbh5 QbkB Qbsx Qbh4 Q2k Qno QA1 Qbh0 QbRJ Qdl Q5D QbZ Qup Qbgz Qbgx QXj QbjR Qbgg Qbgh Qas QZ QT QU QjO Qcs QtL Qan Qaa QaG QaE QQ QPW Qba Qac Qai QJ Qab QaS Qbv QY QN QG Qge QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7y input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->YcA bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yv8 s child rec ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->exists mid u last,spendable mid child<=spendable s child/\(exists sn,reached finish_body s YcH sn/\Yj sn=Yj s/\ Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\ evaluate(YcH,sn)=(None,mid) /\returned_deposit s sn mid child message) /\ YFR s mid bs tx msg fence first/\ memaddrs mid=memaddrs s/\(forall low,YaJ low(globals s) ->YaJ low(globals mid)) /\ G mid/\Live mid/\YDC mid child rec bs tx msg/\Yl mid child 160=panSem.Word(n2w 0) /\ mapped mid/\Ygc s mid tx msg/\Yr0 s mid bs tx msg/\ (forall a,w2n rec<=w2n a ->Ygkk child a ->memory mid a=memory s a) /\ (forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\ reached finish_body s YeJ u/\ Ya u(strlit "child")child/\Ya u(strlit "kind")(n2w 2) /\Ya u(strlit "msg")message/\ Yj u=Yj(YfY mid parent prev) /\ evaluate(YeJ,u)=(Some result,last) /\Yj last=Yj z/\ Ya u(strlit "child_mark")(load_table(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\ YKO s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg(_&_&sp&_&_&Sp&Low&_) (J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link) (en&mid&Site&Frame&Kind&Ch&Ms&Pre&Le&Ge&Ret&Next).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YRL s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YDC s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(YgqD s en child rec bs tx msg Fc(YHs s en(Ynq s en Frame)) (YAX s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcA bs tx msg fence first en child)by exact(Yfh bs tx msg fence first s en child Frame Loc).
pose proof(Yh7x input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as Pay.
destruct(YgrK input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as(Kept&Dm&Grow&Gm&Lm&Cm&Zero&Pres&Records&Replay&High&Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite<-Mem;exact(High a H(YOe child a Fc L)). }
destruct Fp as(Lp&Roof&_).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yl mid rec 8=panSem.Word prev).
{ rewrite<-(proj1(proj2 Link));unfold Yl;apply Hi;rewrite Yq by lia;lia. }
destruct(Next R8)as(u&last&At&Ev&Rc&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer).
exists mid,u,last.
split;[change(spendable mid child<=spendable(Yj s)child);rewrite<-Frame;exact Pay|].
split. { exists en;do 6(split;[assumption|]);exact Ret. }
split.
{ refine(YgjS s en mid bs tx msg fence first(Ya0 _ _ _ _ _ _ _ Frame)_ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal(@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj(YI _ _ _ _ Pre Me) (conj(YhC s en mid tx msg(YgX s en tx msg Frame)Records) (conj(YBX s en mid bs tx msg(YAX s en bs tx msg Frame)Replay) (conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|HighA] &_);rewrite Mu0;apply Hi;try rewrite Yq by lia;lia.
- refine(Yfr s en u _ _ _ _ _(Ya0 _ _ _ _ _ _ _ Frame)_).
refine(Yfr en mid u _ _ _ _ _ Pres _).
exact(Yfr _ _ _ _ _ _ _ _(proj1(YgkL mid parent prev bs tx msg fence first)) (Ya0 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yl;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(YAX s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yl;rewrite Mu0;apply Hi;rewrite Yq by lia;lia.
Qed.
End Qbsy.
Module Qbsz.
Import Qc1 Qd4.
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
Import HostMemory.
Import asm.
Import extra.
Import QuV Qbst QbjO Qbh5 Qno Qbsu QbkD Qbsy QA1 Qbh0 QbRJ Qdl Q5D QI8 Qbgz Q9a QbjE QXj Qb5 Qas QZ QT Qcs Qan Qaa QaG QrX QaE QQ QL9 QPW Qba Qai QJ Qab QaS QtD QaR QN Qdu QG Qa2 Qge QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7z input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->YcA bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yv8 s child rec ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YmA s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YKO s z parent prev bs tx msg fence first/\ Yl z parent 32=Yl s parent 32/\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow.
split.
{ exact(proj1(normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow)). }
destruct(Yh7y input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YOe child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(YpV mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg6H mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YX7 mid parent).
{ apply(YdfF s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YTf mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Zero. }
set(Credit:=fun y:state 64 HostMemory.HostMemory=>Yl y parent 32=Yl s parent 32/\spendable y parent<=spendable s parent+spendable s child).
change(Credit(Yj z));rewrite<-End;change(Credit last).
refine(Yh7s parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,Ybw;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name _ Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:YeN x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YmA x parent prev).
{ apply(YBq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjt) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply YwU;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(YgkS s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgqA s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(YfzT x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
destruct(Yh7r head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok)as(Len&Pay).
unfold Credit;split.
- rewrite Len;unfold Yl;rewrite MemX;apply Slot;lia.
- assert(EqParent:spendable x parent=spendable s parent).
{ unfold spendable,Ybw;rewrite<-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold Yl;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,Ybw,Yl;now rewrite MemX).
lia.
Qed.
End Qbsz.
Module Qbt0.
Import Qc1 Qd4.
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
Import HostMemory.
Import asm.
Import extra.
Import QI5 Qbh5 Qno Qbsz QA1 Qbh0 Qdl QbZ Qup Qbgz Q9a QXj QcE QZ QT Qcs Qan Qaa QaG QaE QQ Qba Qai QJ QN QG Qge QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh80 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->Yb4 start before ->Yk4 before s ->Ygc before s tx msg ->Ycb before s bs tx msg fence first ->YcA bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YmA s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YKO s z parent prev bs tx msg fence first/\ Yl z parent 32=Yl s parent 32/\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yl s child i=Yl before child i).
{ intros i Small;unfold Yl;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:YcA bs tx msg fence first s child).
{ refine(Yghw bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(Yh7z input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qbt0.
Module Qbt1.
Import Qc1 Qd4.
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
Import HostMemory.
Import asm.
Import extra.
Import QI5 Qbh5 Qbsc Qbsp Qno Qbss Qbso Qbt0 QA1 Qbh0 Qdl QbZ Qup Qbgz Q9a QXj QcE QZ QT Qcs Qan QaE QQ Qba Qai QJ QN QG Qge QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh81 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->Yb4 start before ->Yk4 before s ->Ygc before s tx msg ->Ycb before s bs tx msg fence first -> (kind=n2w 2 ->YcA bs tx msg fence first before child/\Yl before child 112=panSem.Word message) ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->YmA s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YKO s z parent prev bs tx msg fence first/\ Yl z parent 32=Yl s parent 32/\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ exact(Yh7q head before s z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop child rec parent prev kind message rest result Return Other Room M Pl Bo Gs Parked Flow Run). }
destruct(classic(YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(Yh80 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh7I start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(Yh7l before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(Yh7k head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qbt1.
Module Qbt2.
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
Import QkN Qbh5 Qb55 Qb9S Qno Qp2 QbSK QmB QbRN QA1 QbS0 Qbh0 QbZ Qup Qbc7 Q9a QXj Qb91 QcE Qas Qb2 QZ QfD Qlx Qaa FrameIterationWork QaI QaE QoL QQ Qac QJ Qab QCG QaR QN Qa2 QuB Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64).
Theorem Yh82(start head pre x ep en:S)cell dir floor packet stop child0 rec0 p0 prev0 k0 msg0 tail:mapped(dec_clock pre) ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre) ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->Yb4 start pre ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) -> (forall rec p,Yzf pre rec p ->YgWp pre bs tx msg fence first p rec) ->reached YR(dec_clock pre)Ybo x ->Yj x=Yj pre ->evaluate(epilogue_call,x)=(None,ep) ->Yj en=Yj ep ->eval ep Yl5=Some(ValWord(n2w 0)) ->Ytb pre en child0 rec0 p0 prev0 k0 msg0 tail ->YmA en p0 prev0/\YEE bs pl rows n bo arr tx log buf msg fence first en/\ Ycb pre en bs tx msg fence first/\ Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Old Site X Epi Same Test HeadParent.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre)x X Gp)as Gx.
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre x X Lp)as Lx.
assert(Cut:clock x<=clock pre)by(pose proof(Yas _ _ _ _ Site)as P;change(clock x<=clock pre-1)in P;lia).
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi M)).
pose proof(YpL x ep en High(Ynq ep en Same))as Hentry.
pose proof(YtZ start pre x X Cut Buffer)as Bank.
pose proof HeadParent as(Chain&Link0&_&Fc&_&_&Above&Fp&Gap&Child&Cont&EnLink).
pose proof(proj1(proj2 Chain))as Cur0.
split.
{ pose proof(YfEi start pre child0 rec0 p0 prev0 tail(proj1(proj1(proj1 Sep)))Chain)as Bk.
destruct(proj1(YcOH pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))as((base&sp&cap&B&_&K&_&_&Side) &Room).
assert(Slot:forall i,i<=232 ->Yl en p0 i=Yl pre p0 i).
{ intros i Small;unfold Yl;rewrite(proj1 Hentry).
- now rewrite(f_equal(@memory _ _)X:memory x=memory pre).
- destruct Fp as(LowP&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold Yjb,Ybw;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as<-.
rewrite Slot,K in Ac by lia;injection Ac as<-;exact Side. }
assert(Reservations0:Ycb pre en bs tx msg fence first).
{ exact(Yfr _ x _ _ _ _ _ _(Ya0 _ _ _ _ _ _ _ X) (Yfr x ep en _ _ _ _ _ Pres(Ya0 _ _ _ _ _ _ _ Same))). }
split.
2:{ split;[exact Reservations0|exact(Ygl7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep en M Lx Before After Low Addr Epi Same)]. }
pose proof(Old rec0 p0(ex_intro _ child0(ex_intro _ rec0(ex_intro _((p0,prev0)::tail) (conj Chain(or_introl eq_refl))))))as Ready.
destruct(YB0 start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
assert(Saved:YgkU bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Current Link.
pose proof(proj1(proj2 Current))as Rc.
pose proof(f_equal(@memory _ _)X:memory x=memory pre)as Mem.
rewrite(f_equal(@globals _ _)X:globals x=globals pre),Cur0 in Rc;injection Rc as<-.
pose proof(proj1 Link)as P;rewrite Mem,(proj1 Link0)in P;injection P as<-.
destruct Ready as(L&O&R).
split;[exact(YoC _ _ _ _ Mem L)|split;[now rewrite Mem|]].
split;[exact(Yta _ _ _ _ _ _ _ _ X R)|].
intros b len Seg;left;exact(packet_journal x p0 bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len(All child rec0 _ Current p0 prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(YBX x ep en bs tx msg Replay(YAX ep en bs tx msg Same))as Ext.
pose proof(YpV en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(Yfr x ep en bs tx msg fence first Pres(Ya0 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf1H x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg8p bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf2c x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
exact(YgkV bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt(proj1(proj1(proj2 Gen)))ReservedWords(YesH x ep en log Same Pass)Seed Saved).
Qed.
End Pop.
End Qbt2.
Module Qbt3.
Import Qc1 Qd4.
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
Import HostMemory.
Import asm.
Import extra.
Import QI5 QbmR QbsY QbcD QbkG Qbt1 Qbt2 Qno QA1 QbgI Qup QT Qan FrameIterationWork QaE QQ Qba Qac Qai QJ QY QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh83 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Yfn bs tx msg fence first pre ->Yh75 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp(Sep&Bank&Joint)Ready mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
destruct(Yh82 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YgrO bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YhC pre mid en tx msg(YgX pre mid tx msg X) (YhC mid ep en tx msg Restore(YgX ep en tx msg Same)))as Calls.
refine(Yh81 input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow).
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgXW pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qbt3.
Module Qbt4.
Import QnM.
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
Import QlL QbsY QmW QbsJ Qbt3 Qbs9 Qno QbWw QeD Qeb QA1 QbgI QcE Qas QT Qaw Qan QaF Qcm FrameIterationWork Qa3 QbS Qam Qcj QaE Qbp QaP QQ QaH Qba Qb7 Qai Qay Qb4 QJ QY QN Qf4 QG Qao QdZ Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition Yh84 cut:Prop:= (forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut+1 ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> ~Ytg(dec_clock x)b ->~Ys1(dec_clock x)b ->List.In(w2n b)Yh76 ->YDk y base/\YGX x y credit).
Definition Yh85(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yrj head cut ->Yh6f start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\ (Yh6f start head bs pl rows n bo arr tx log buf msg fence first Extra cut -> (forall prev,cut=prev+1 ->lower<=prev ->Yh84 prev) /\ Yh6N start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yh6L bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).
Theorem Yh86(Extra:S->Prop)lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> (forall x,Extra x ->G x/\Yfn bs tx msg fence first x/\ Yge x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) ->Yh85 Extra lower ->Yh79 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address Extra lower.
Proof.
intros D Equal main M Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble Order Fit Low Addr Pl Bo Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers&Rest);split;[|exact Rest].
intros prev Eq Bound;split;[|exact(Writers prev Eq Bound)].
intros x y j Pr On Run Again TimeY Meter Clean.
destruct(Yfo x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
pose proof(Earlier x Pr On Above)as Boundary.
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx&Read& (_&Active) &_).
assert(L:Live x).
{ destruct Boundary as(_& (ev&rec&tail&root&stack& ((E&_) &_) &_) &_).
destruct(Active ev E)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
rewrite Equal in M,Sys,Unp,P,Nibble,Boundary.
exact(Yh83 input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D M(Qaw.Yaa guestAst _ s0 D)Sys Iter Unp P Time PL Before After Output Array Floor Sponge Nibble(YjX input ctxt s0 k sys driver head D Sys Path)Order Fit Low Addr Pl Bo Gx L Boundary Read).
Qed.
End Cleanup.
End Qbt4.
Module Qbt5.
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
Import QiD QlL QbsY QmW QbsJ Qbsb Q5O Qbs9 Qb8m Qno QbWx QbWw QeD Qeb QA1 QbgI QE5 QbWs Qbt4 QcE Qas QT Qan QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qcj QaE QoL Qbp QaP QQ QaH Qba Qb7 Qac Qai Qay Qb4 QJ QY QN Qf4 QG Qao Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition Yh87 cut:Prop:= (forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut+1 ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> ~Ytg(dec_clock x)b ->~Ys1(dec_clock x)b ->List.In(w2n b)[240;241;242;244;245;250] ->YDk y base/\YGX x y credit).
Definition Yh88(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yrj head cut ->Yh6f start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\ (Yh6f start head bs pl rows n bo arr tx log buf msg fence first Extra cut -> (forall prev,cut=prev+1 ->lower<=prev ->Yh87 prev) /\ Yh6N start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yh6L bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).
Theorem Yh89(Extra:S->Prop)lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Yaj bs tx -> (forall x,Extra x ->G x/\Yfn bs tx msg fence first x/\ Yge x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb) ->Yh88 Extra lower ->Yh85 start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers&Rest);split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(N.eq_dec(w2n b)255)as[Kind|Other].
2:{ refine(Writers prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS _).
unfold Yh76 in Bytes;cbn[List.In]in Bytes|-*;intuition congruence. }
destruct(Yfo x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as((((_&X) &CR) &_) &_&Joint).
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx&Read&Old&kb&Layout).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
refine(Yh7H start x y base credit j pc b M(reached_trans _ _ _ _ _ _ Sys Visit)On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)x eq_refl Joint)as(Ix& (child&r&aa&ak&Fr&Small&Gap&St&L) &_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(E' &R' &_).
change(YF x child)in E';change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r))in R'.
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Bal:Yco en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en).
{ apply(Ygj en x en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Frame).
refine(conj Nest(conj(conj Xs(conj(CR ev rec tail Cs)_))(conj(conj(proj1(proj1 Xs))L)Ix))).
intros p _;now rewrite(f_equal(@memory 64 _)Frame:memory en=memory x). }
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x en Frame Old)as Good.
destruct(Yox bs tx msg fence first x en Frame Read)as(Loc&Marks&_).
pose proof(proj1(proj1(proj1(proj1(proj1(proj2 Bal))))))as Act.
unfold w2w in Fe;rewrite Kind in Fe.
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
rewrite Equal in Sys,U,P.
exact(Yh7G input ctxt s0 k main sys en u start address(w2n packet+96)kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Sys U P Ms(reached_trans _ _ _ _ _ _ Iter Inside)Fe Bal(Loc ev Act)Order ltac:(lia)Time(Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout) (Y8f msg tx x en(f_equal(@memory 64 _)Frame) (proj1(proj2 Gx)))Marks(proj1(proj1 Good)ev Act)Call).
Qed.
End Cleanup.
End Qbt5.
Module Qbt6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QT Qli QeY Qb1 Qan Qah QyM QQ Qba QeU Qac Qai Qaq QJ QlI QY QN QbHO QG Qak.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yh8A input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS x ev rec St)as Low.
intros a Bound.
exact(YfdT input ctxt s0 k sys sys en z target v a top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End Qbt6.
Module Qbt7.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbl QaM Qa5t QJ Qab QN.
Open Scope N_scope.
  Section Relation.
Context {F:Type} (rel:state 64 F->state 64 F->Prop).
Definition Yh8B(s t:state 64 F):=rel(Yj s)(Yj t).
Hypothesis path_refl:forall s,Yh8B s s.
Hypothesis path_trans:forall s u t,Yh8B s u->Yh8B u t->Yh8B s t.
Definition Yh8C root(start:state 64 F)f:=forall s args p ls rt t v,entry_call s f args p ls rt ->reached root start p(set_locals ls(dec_clock s)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->Yh8B s t.
Local Opaque evaluate Yi.
Lemma Yh8D root(start:state 64 F)allow(env:forall f,allow f=true ->Yh8C root start f)p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->Yh8B s t.
Proof.
induction p;cbn[straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as<-;apply path_refl.
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run;[discriminate|].
eapply path_trans;[eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run]|eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E]].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0)eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(negb _)eqn:Shape;[discriminate|];injection E as<-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
eapply(env m H s l body ls rt u _ Enter);[eapply reached_child;[exact R|eapply called_run;exact Enter]|exact Run].
Qed.
Lemma Yh8E root(start:state 64 F)allow(env:forall f,allow f=true ->Yh8C root start f)mark target u p s:caller_path mark target u p s ->prefix_gas mark allow p=true ->reached root start(before_mark mark p)s ->Yh8B s u.
Proof.
induction 1;intros Checked R;[apply path_refl| | |].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as[A B].
eapply path_trans;[eapply Yh8D;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0]|eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]]].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as[A B].
pose proof(env _ A _ _ _ _ _ _ _ H0(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ H0))H1)as Step.
assert(Rest:Yh8B(set_var k v(set_locals(locals s)mid))u)by(eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]]).
exact(path_trans s mid u Step Rest).
Qed.
End Relation.
End Qbt7.
Module Qbt8.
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
Import QkZ QpT QU QsU QC7 Qap Qam Qly Qay QJ Qab QN Qa1 Qao Qlk Qm9 QaA.
Open Scope N_scope.
Theorem Yh8F {F}(s t:state 64 F)ev empty flag gas:Ya s(strlit "gas")gas ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\exists u last,Ya u(strlit "gas")gas/\reached Ybn s YTn u/\ evaluate(YTn,u)=(Some(panSem.Return flag),last) /\Yj t=Yj last/\globals u=globals s/\ (forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run Nonone.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YE0(Dec(strlit "msg")One(Ybc(strlit "ev")112)Yap2)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YdO _ _ _ _ _(YnG YE0 eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNm x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(Qly.YTk _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybc(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YVy(snd YxW),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YVy,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(Yap5 _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(YapV _ _ _ Guard)|].
unfold YVy in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YxW)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
assert(Loc:locals y=locals x).
{ destruct(Yaz YA YE0 x)as(k&W).
destruct(YCb x y _ _ k Clear W)as(vs&p&ls&sh&rv&post&j&Args&Lookup&Call&_& -> &_).
reflexivity. }
exists u,last;split.
{ unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YxW))YTn panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qbt8.
Module Qbt9.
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
Import QkZ Qfa QaB Qbsd Qbt8 QZ QU QsU QC7 QmM Qb1 Qap QaO Qam QaG Q7k QbEF QaY Qql QQ QvD Qac Qay QbDJ Qct QJ Qab QN Qao Qa2 Qge Qlk Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Yh8G {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->Ya9 s ev rec ->evaluate(YLr,s)=(Some(panSem.Return rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return rv),t))in Run.
destruct(YaG(discard "stack_push" args)_ _ _ _ eq_refl Run)as(u&Push&Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
destruct(Yaz YA(discard "stack_push" args)s)as(k&W).
destruct(YCb s _ _ _ k Push W)as(vs&p&ls&sh&value&z&j&Args&Lookup&Body&_& -> &_).
assert(Clock:clock s<>0).
{ intro Zero;unfold discard in Push;rewrite evaluate_eqn in Push;cbn[evaluate_body]in Push;rewrite Args,Lookup,Zero in Push;discriminate. }
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;auto).
destruct(YFr s args p ls sh(proj1 M)Enter)as(-> &Width).
exact(YfKH(set_locals ls(dec_clock s))z ev _ M Fr Ev Stack Width Body Logic.I).
Qed.
Lemma Yh8H {F}(s t:state 64 F)ev rec rv gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ya s(strlit "gas")gas ->evaluate(YTn,s)=(Some(panSem.Return rv),t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:YdX s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YaG(Ywf 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG(Ywf 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaG YqQ _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(Yfxa s u s ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfxa u v s ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfxb v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(Yh8G w t ev rec rv(YI _ _ _ _ Cond Mv)Fr(proj1(proj1 Iw))Push).
refine(N.le_trans _ _ _(Yh7J v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond)_).
destruct(Yap6 _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yap6 _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybr _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Ya in Gas,Amt;rewrite Gas in Amt;injection Amt as<-.
unfold spendable,Ybw,Yl in*.
rewrite Other,Other,(Keep(ev+n2w 192)%w)by(intro E;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia).
rewrite Total,Reg;pose proof(YayJ reg gas);lia.
Qed.
Theorem Yh8I {F}(s t:state 64 F)ev rec flag gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ya s(strlit "gas")gas ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Sx Gas Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(Yh8F s t ev empty flag gas Gas(proj1 M)Ev Empty Run Reject)as(_&u&last&Amount&At&Branch&End&Gl&Mem).
assert(Iu:YdX s u ev rec).
{ apply(YfxZ s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->Yl u ev i=Yl s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
change(spendable(Yj t)ev<=spendable s ev+w2n gas);rewrite End.
refine(N.le_trans _ _ _(Yh8H u last ev rec flag gas(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Amount Branch)_).
unfold spendable,Ybw;rewrite !Keep by auto;lia.
Qed.
End Qbt9.
Module QbtA.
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
Import Qfa QaB QbsD QbIU Qbt9 QO8 Qgu QJn QZ QT QU QsU QC7 Qgp QmM Qb1 Qee Qco Qap QaO Qam QaG QGj Q7k QbEF Qbo Qql QQ Qzo Qfx QvD Qac Qbr Qaq QJ QbK Qab Qaj Qa5z QbEC QN Qge Qlk Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Yh8J {F}(s t:state 64 F)ev:mapped s ->YH ev ->YF s ev ->evaluate(YqQ,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn[YqQ evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycr s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(YayZ entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybx entry ev 64)(Ybx entry ev 72)(Ybx entry ev 192)Call)as(_&_&_&Other).
unfold Yl;apply Other;intro E;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma Yh8K {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(YTn,s)=(Some(panSem.Return rv),t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:YdX s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YaG(Ywf 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG(Ywf 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaG YqQ _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(Yfxa s u s ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfxa u v s ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfxb v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(YffU YLr w t ev rec 2 _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr Gap(proj1 Iw)Push Logic.I).
rewrite(Yh8J v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond).
destruct(Yap6 _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yap6 _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybr _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yl;rewrite Other,Keep by(intro E;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.
Theorem Yh8L {F}(a s t:state 64 F)ev rec flag gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ya s(strlit "gas")gas ->Yeu a s ev rec ->YdU s ev ->spendable s ev+w2n gas<=spendable a ev ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->YmV a t ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject.
destruct(Yfxe s t ev rec flag M Fr Gap Sx Run Reject)as(_& ((Et&Rt&_) &_) &Keep).
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split.
- apply(Yty s t ev Len).
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfRH s t ev empty flag(proj1 M)Ev Empty Run Reject)as(_&u&last&At&Branch&End&Gl&Mem).
assert(Iu:YdX s u ev rec).
{ apply(YfxZ s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in In|-*;tauto. }
rewrite(f_equal(@memory 64 _)End:memory t=memory last).
transitivity(Yl u ev 32).
+exact(Yh8K u last ev rec flag(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Branch).
+apply Mem;intros i I E;cbn[List.In]in I;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia.
- left;exact(conj Et(conj Rt(N.le_trans _ _ _(Yh8I s t ev rec flag gas M Fr Gap Sx Gas Run Reject)Budget))).
Qed.
Lemma Yh8M {F}(s t o:state 64 F)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdX o s ev rec ->evaluate(QGj.after_started,s)=(r,t) ->YaX r ->YdX o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>YdX o x ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _ B;exact(YsT o x y ev rec E B)).
assert(Calls:forall site f args,YcN f=true ->YJ site f args ->YcR QGj.after_started s Q site f args)by(intros site f args Se Here;exact(Yli QGj.after_started s o ev rec site f args M Fr Gap Se Here)).
exact(YvW QGj.after_started s Q Transfer _(Yqm QGj.after_started s Q Transfer YcN Calls M 1)M QGj.after_started started_tail_checked s r t(reached_root _ _)Qs Run Flow).
Qed.
Theorem Yh8N {F}(a s t post fin y:state 64 F)ev rec flag gas value:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ya s(strlit "gas")gas ->Yeu a s ev rec ->YdU s ev ->spendable s ev+w2n gas<=spendable a ev ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->Yj post=Yj t ->mapped post ->evaluate(QGj.after_started,post)=(Some(panSem.Return value),fin) ->Yj y=Yj fin ->YmV a y ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject Fp Mp Tail Fy.
destruct(Yh8L a s t ev rec flag gas M Fr Gap Sx Gas Obs Len Budget Run Reject)as(Watch&Al&_).
pose proof(proj1(proj2(Yfxe s t ev rec flag M Fr Gap Sx Run Reject)))as St.
assert(B:YdX a post ev rec)by(change(YdX a(Yj post)ev rec);rewrite Fp;exact(conj St Watch)).
destruct(Yh8M post fin a ev rec _ Mp Fr Gap B Tail Logic.I)as(((E&R&_) &_) &W).
change(YmV a(Yj y)ev rec);rewrite Fy.
split;[exact W|split].
- refine(Yty post fin ev _(YffU _ _ _ _ _ _ _ started_tail_checked Mp Fr Gap(proj1 B)Tail Logic.I)).
change(YdU(Yj post)ev);rewrite Fp;exact Al.
- left;refine(conj E(conj R _)).
assert(Static:Yeo(effect_function YAS 1)QGj.after_started=true)by reflexivity.
pose proof(proj2(YfKL _ _ _ ev rec _ _ Static Mp Fr(proj1(proj1 B))Tail Logic.I))as Same.
change(spendable fin ev<=spendable a ev);rewrite Same.
change(spendable(Yj post)ev<=spendable a ev);rewrite Fp.
exact(N.le_trans _ _ _(Yh8I s t ev rec flag gas M Fr Gap Sx Gas Run Reject)Budget).
Qed.
End QbtA.
Module QbtB.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbsD QbtA QcA QeS QAQ Qji QT QU Qgp Qb1 Qee Qap QEt Qft QGj QaM QQ QjM Qax Qac Qay Qq8 QJ Qab Qaj QlI Qa5 QN Qge Qlk.
Open Scope N_scope.
Import ListNotations.
Import finite_map.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Definition YJO:exp 64:=RField 1(Var Local(strlit "mcg")).
Lemma Yh8O {F}(s:state 64 F)args vs p ls rt:List.nth_error args 0=Some YJO ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->exists gas,eval s YJO=Some(ValWord gas) /\FLOOKUP ls(strlit "gas")=Some(ValWord gas).
Proof.
intros First Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdEG in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as<- <- <-.
destruct v0 as[[gas]| |];try discriminate ty0.
destruct(QeS.mmap_nth _ _ _ _ _ Eval First)as(rv& [= <-] &Arg).
exists gas;split;[exact Arg|reflexivity].
Qed.
Theorem Yh8P {F} op(a h t:state 64 F)ev rec ret:let p:=Yh(Yax op)in(op=244 \/op=250) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->evaluate(p,h)=(Some(panSem.Return ret),t) -> (forall site pre gas,caller_path YgI(Y8U p)site p h ->evaluate(Ydu p,h)=(None,pre) ->Yx pre=Yx site ->eval site YJO=Some(ValWord gas) ->YaE site ev rec/\Yeu a site ev rec/\YdU site ev/\ spendable site ev+w2n gas+2<=spendable a ev) -> (forall en mid gas,reached p h Ybn en ->Ymc en ->Ya en(strlit "gas")gas ->YaE en ev rec ->Yeu a en ev rec ->YdU en ev ->spendable en ev+w2n gas+2<=spendable a ev ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->YmV a mid ev rec) ->YmV a t ev rec.
Proof.
intros p Kind M Fr Gap Run Prefix Launched.
assert(Actual:fst(Yls p)=fst(Yls(YpE op)))by(unfold p;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target YgI[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls p))QGj.after_started))by(unfold p;destruct Kind as[->| ->];reflexivity).
destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root p h)Run)as(site&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Ymc(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(YlT _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdEI op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a0&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply Yap8 in Fn;subst b.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(End:Yj t=Yj fin).
{ destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
assert(First:List.nth_error(fst(Yls p))0=Some YJO)by(unfold p;destruct Kind as[->| ->];reflexivity).
rewrite(YlT _ _ _ _ Site),(proj1 M)in Look.
destruct(Yh8O site _ _ _ _ _ First Args Look)as(gas&Arg&Gas).
assert(Path0:caller_path YgI(Y8U p)site p h).
{ unfold Y8U,Yls;rewrite Cut;exact Path. }
destruct(Prefix site pre gas Path0 Exec Data Arg)as(Live&Obs&Len&Pay).
set(en:=set_locals ls(dec_clock site))in*.
assert(Stack:YaE en ev rec)by exact(YeG site en ev rec eq_refl Live).
destruct(classical_dec(flag=ValWord(n2w 1)))as[->|Reject].
- assert(Same:fin=empty_locals post)by(apply(started_skip _ _ ret);[unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]).
change(YmV a(Yj t)ev rec);rewrite End,Same.
exact(Launched en mid gas R Q Gas Stack Obs Len Pay Body).
- exact(Yh8N a en mid post fin t ev rec flag gas ret(path_mapped _ _ _ _ M R)Fr Gap Stack Gas Obs Len(N.le_trans _ _ _(N.le_add_r _ 2)Pay)Body Reject eq_refl Mp Tail End).
Qed.
End QbtB.
Module QCN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qae QN QT QU QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QP4 QbY Qbb QnG QaX QaP QII.
Open Scope N_scope.
Import QnE QbN Qax Qae QZu QVc QEY Qagm Qdy QWA Qa69 QaW Qbd QnG QaXV Qa5 Qkx Qbw Qbg QY.
Import extra.
Example ordinal_transaction_origin:forallb(cut_entry Yw7 YRa(fun _=>true))(functions guestAst)=true/\ YfA Yw7 YRa(fun _=>true)QG.entry_call=true/\ YfA Yw7 YRa(fun _=>true)YcT=false/\ Ye1 Yw7 QG.entry_call=[Yae].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yh8Q {F} high(start callsite ret u:state 64 F)out:mapped start ->code ret=Yi ->reached QG.entry_call start YcT callsite ->reached Yb9(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret)) (Store(YTl high)(YZd high))u ->exists pub a arr n j,reached QG.entry_call start Yj8 a/\child_run YuL pub Yj8 a/\reached Yj8 a YcT callsite/\ Ya a(strlit "rcs")arr/\Yn a(Yac arr(YI0 n)) /\ (w2n arr<=w2n Yy ->w2n arr+w2n(YI0 n)<=w2n(Yac arr(YI0 n))<=w2n Yy) /\ reached QG.entry_call start YuL pub/\Ya pub(strlit "ntx")n/\Yn pub arr/\ (w2n arr<=w2n Yy ->w2n arr+w2n(YI0 n)<=w2n Yy) /\ Ya u(strlit "index")(n2w j) /\j<=YaiF/\j<w2n n.
Proof.
intros M Cr Call At;destruct ordinal_transaction_origin as(Closed&Root&Bad&Only).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Root Bad Call)as(p&en&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _(proj1 M)Seen Mark)as In;rewrite Only in In;destruct In as[<-|[]].
destruct receipt_index_checks as(Ex&Check&Slot&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path eq_refl)as Way.
pose proof(Yazv _ _ _ _ _ _ Way Slot)as Name.
pose proof(Yeht high(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))u Cr At)as Name2.
cbn[set_var set_locals locals]in Name2;rewrite FLOOKUP_UPDATE in Name2.
destruct(YJp start en M Seen)as(init&head&j&ls&rv&last&Visit&Through&Past&On&Id&Cap&_).
destruct(Ycpa start init M Visit)as(pub&P&Steps&Same).
pose proof Steps as View;cbn[YcpX spine_route YuL]in View.
destruct View as(q&a& [= <-] &Edge&Tail).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[YcpQ]Yj8)pub Yj8 a)in Edge.
assert(Cp:=proj1(path_mapped _ _ _ _ M P)).
destruct(Ymq _ _ _ _ _ _ _ _ pub a(proj1 array_loop_path)Cp Edge)as(body&ls0&rt&val&z& (vs&A&L&_) &Run&Caller).
destruct(YcpS _ _ A)as(n&Ntx& ->).
unfold lookup_code in L;rewrite Cp,Yey in L;destruct(_&&_)%bool in L; [injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>destruct(Yd8 st z(YI0 n)val Cp eq_refl Run)as(arr&Ptr&Bound&Top&Val&_&G)end.
assert(Route:reached Yj8 a YcT callsite).
{ eapply reached_trans;[exact(YdD _ _ _ _ _ Tail)|eapply reached_trans;[exact Through|exact Path]]. }
exists pub,a,arr,n,(N.of_nat j);split;[eapply reached_child;eassumption|split;[exact Edge|split;[exact Route|]]].
split;[rewrite Caller,Val;apply YaS|split;[rewrite Caller;unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity|split;[auto|]]].
split;[exact P|split;[exact Ntx|split;[exact Ptr|split;[intros H;specialize(Bound H);lia|split;[unfold Ya;rewrite Name2,Name;exact Id|split;[exact Cap|]]]]]].
apply(YcpZ start init head j n M Visit Past);[unfold Ya;rewrite Same;exact Ntx|exact On].
Qed.
Theorem Yh8R {F} high(start callsite ret u:state 64 F)out:mapped start ->code ret=Yi ->reached QG.entry_call start YcT callsite ->reached Yb9(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret)) (Store(YTl high)(YZd high))u ->exists pub arr n j,reached QG.entry_call start YuL pub/\Ya pub(strlit "ntx")n/\Yn pub arr/\ (w2n arr<=w2n Yy ->w2n arr+w2n(YI0 n)<=w2n Yy) /\ Ya u(strlit "index")(n2w j) /\j<=YaiF/\j<w2n n.
Proof.
intros M Cr Call At;destruct(Yh8Q high start callsite ret u out M Cr Call At)as(pub&a&arr&n&j&_&_&_&_&_&_&Fields).
exists pub,arr,n,j;exact Fields.
Qed.
Theorem Yh8S {F} high(start callsite ret u:state 64 F)out:mapped start ->code ret=Yi ->reached QG.entry_call start YcT callsite ->reached Yb9(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret)) (Store(YTl high)(YZd high))u ->exists pub n j,reached QG.entry_call start YuL pub/\Ya pub(strlit "ntx")n/\ Ya u(strlit "index")(n2w j) /\j<=YaiF/\j<w2n n.
Proof.
intros M Cr Call At;destruct(Yh8R high start callsite ret u out M Cr Call At)as(pub&arr&n&j&P&Ntx&_&_&Id&Cap&Count).
exists pub,n,j;auto 8.
Qed.
End QCN.
Module QUX.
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
Import QT QJ QbY Qac QQ Qdc Qbd Qak QG.
Import alignment.
Import QPM QaP QaX QaW QCN QZu QWA Qa5 QaM Qdy.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ QT QQ Qac QbY Qab Qh5 Qas QET Qnx Qc4 Qa5 QaM Qdy Qak.
Open Scope N_scope.
  Lemma Yh8T {F}(m1 m2:prog 64->bool)(target:prog 64)(u:state 64 F)(p:prog 64)(s:state 64 F):caller_path m1 target u p s ->m2 target=true -> (forall q,List.In q(Qca.subs p) ->m2 q=true ->m1 q=true) ->caller_path m2 target u p s.
Proof.
induction 1 as[Mk|k sh e b s v Mf Ev Sh R IH|a b s mid Mf Ev R IH|k sh f args q s pc ls rt v mid Mf En Ev S1 S2 R IH];intros M2 C.
- apply at_mark;exact M2.
- assert(N:m2(Dec k sh e b)=false).
{ destruct(m2(Dec k sh e b))eqn:E;[rewrite(C _(Qca.YdiT _)E)in Mf;discriminate|reflexivity]. }
eapply after_dec;[exact N|exact Ev|exact Sh|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qca.subs];right;exact I].
- assert(N:m2(Seq a b)=false).
{ destruct(m2(Seq a b))eqn:E;[rewrite(C _(Qca.YdiT _)E)in Mf;discriminate|reflexivity]. }
eapply Yxi;[exact N|exact Ev|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qca.subs];right;apply in_app_iff;right;exact I].
- assert(N:m2(DecCall k sh f args q)=false).
{ destruct(m2(DecCall k sh f args q))eqn:E;[rewrite(C _(Qca.YdiT _)E)in Mf;discriminate|reflexivity]. }
eapply after_bind;[exact N|exact En|exact Ev|exact S1|exact S2|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qca.subs];right;exact I].
Qed.
Lemma Y42 {F}(m:prog 64->bool)(target:prog 64)(u:state 64 F)(a b:prog 64)(s:state 64 F):caller_path m target u(Seq a b)s ->m(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path m target u b mid.
Proof.
intros C Mf;remember(Seq a b)as p0 eqn:Ep.
destruct C as[Mk|k sh e b0 s0 v Mf0 Ev Sh R|a0 b0 s0 mid Mf0 Ev R|k sh f args q s0 pc ls rt v mid Mf0 En Ev S1 S2 R];try discriminate Ep.
- congruence.
- injection Ep as -> ->;exists mid;exact(conj Ev R).
Qed.
Lemma Yh8U:Yae=Seq Qc4.fresh_tx_call(Ydv false).
Proof. vm_compute;reflexivity. Qed.
Lemma Yh8V:YRa(Seq Qc4.fresh_tx_call(Ydv false))=false.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh8W:Yol YcT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh8X:List.forallb(fun q=>negb(Yol q)||YRa q)(Qca.subs(Ydv false))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh8Y q:List.In q(Qca.subs(Ydv false)) ->Yol q=true ->YRa q=true.
Proof.
intros I B;pose proof(proj1(forallb_forall _ _)Yh8X q I)as X;cbv beta in X;rewrite B in X;exact X.
Qed.
  Theorem Yh8Z {F}(start site:state 64 F):mapped start ->reached QG.entry_call start YcT site ->exists en mid,reached QG.entry_call start Yae en/\ evaluate(Qc4.fresh_tx_call,en)=(None,mid) /\ caller_path Yol YcT site(Ydv false)mid.
Proof.
intros M Site.
destruct ordinal_transaction_origin as(Closed&Root&Bad&Only).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Root Bad Site)as(p&en&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _(proj1 M)Seen Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
destruct receipt_index_checks as(Ex&Check&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path eq_refl)as Way.
rewrite Yh8U in Way.
destruct(Y42 _ _ _ _ _ _ Way Yh8V)as(mid&Ev&R).
exists en,mid;split;[exact Seen|split;[exact Ev|]].
exact(Yh8T YRa Yol _ _ _ _ R Yh8W Yh8Y).
Qed.
End QUX.
Module QbtC.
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
Import QkZ QbfR Qa51 QYF Qa53 QZ QT QU QfQ Qap Qam QaG QUX QaM QQ QEh Qly Qda Qay QJ Qaj QlI QN Qao Qa2 Qge QH3 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yh8a {F} mark target(u s:state 64 F)key sh f args b:mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->exists pc ls rt v mid,entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ caller_path mark target u b(set_var key v(set_locals(locals s)mid)) /\ reached(DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)).
Proof.
intros Off P;inversion P;subst;try congruence.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eassumption|]]].
eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
Qed.
  Theorem Yh8b {F}(s site:state 64 F)target tail ev request:mapped s ->YH ev ->YF s ev ->Ya s(strlit "gw")request ->caller_path YgI target site(Yaoh tail)s ->exists next child,caller_path YgI target site tail next/\ FLOOKUP(locals next)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]) /\ reached(Yaoh tail)s tail next/\YF next ev/\spendable next ev+w2n child=spendable s ev.
Proof.
intros M Fr Act Gw Path.
pose proof(proj1 M)as C.
unfold Yaoh in Path.
destruct(Yh8a YgI target site s(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")Yaof(Seq Yaog tail)eq_refl Path)as(pc&ls&rt&v&mid& (vs&A&L&_) &Calc&More&Visit).
cbn[Yaof OPT_MMAP]in A;change(eval s Yaoe)with(Some YLQ)in A;change(eval s(loc "gw"))with(FLOOKUP(locals s)(strlit "gw"))in A;rewrite Gw in A.
destruct(eval s(Ybc(strlit "ev")64))as[val|]eqn:G;[|discriminate A].
destruct(YTk _ _ _ G)as([left] & ->);injection A as<-.
fold(ValWord left)in L;rewrite C in L;pose proof(Yaok request left)as RL;rewrite RL in L;injection L as<- <- <-.
destruct(Yaol(dec_clock s)mid request left v C Calc)as(child& -> &Clamp&Frame).
unfold Yx in Frame;injection Frame as Mem Gl.
pose proof(evaluate_code_invariant _ _ _ _ Calc)as Cm;change(code mid=code s)in Cm.
set(cont:=set_var(strlit "mcg") (panSem.RStruct[ValWord child;ValWord child]) (set_locals(locals s)mid))in*.
destruct(Y42 _ _ _ _ _ _ More eq_refl)as(next&Charge&Rest).
destruct(Yaz YA Yaog cont)as(j&W).
destruct(YCb cont next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&Args&Look&Pay&_& -> &_).
assert(Mcg:FLOOKUP(locals cont)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]))by(unfold cont;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval loc]in Args;rewrite Mcg in Args;injection Args as<-.
change(code cont)with(code mid)in Look;rewrite Cm,C,Y73 in Look;injection Look as<- <- <-.
exists(set_locals(locals cont)paid),child;split;[exact Rest|split;[exact Mcg|]].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YI _ _ _ _ Calc M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in*end.
split.
- destruct(YaoX _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(Yaom entry paid ev before child rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+w2n child=spendable s ev).
rewrite(YfKI entry paid ev child rv Mid Fr E eq_refl Pay).
change(spendable mid ev=spendable s ev);unfold spendable,Qa2.Ybw,Yl.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QbtC.
Module QbtD.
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
Import QkZ QfV QbtC Qa51 Qa2R QYF Qa53 QZ Q6Z QT QU QfQ Qap QaG QeM QUX QaM QQ Qac Qay QJ Qaj QY QN Qao Qa2 Qge Qa52 QH3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yh8c {F} target(s site:state 64 F)ev access tail:mapped s ->YH ev ->YF s ev ->Ya s(strlit "access_cost")access ->caller_path Yu8 target site(Yaoa tail)s ->exists next,caller_path Yu8 target site tail next/\ reached(Yaoa tail)s tail next/\YF next ev/\spendable next ev+w2n access<=spendable s ev.
Proof.
intros M Fr Act A Path.
pose proof(proj1 M)as C.
unfold Yaoa in Path.
destruct(Yh8a Yu8 target site s(strlit "need")One(strlit "add_sat") [YKv "access_cost";RField 0(YKv "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YKv "need"])tail)eq_refl Path)as(pc&ls&rt&val&mid& (vs&Args&D&_) &Call&More&Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(Yt3 1 _ Check _ _ _ _ D(set_locals ls(dec_clock s))_ _ C Call)as Frame.
unfold Yx in Frame;injection Frame as Mem Gl.
cbn[OPT_MMAP]in Args;change(eval s(YKv "access_cost"))with(FLOOKUP(locals s)(strlit "access_cost"))in Args;rewrite A in Args.
destruct(eval s(RField 0(YKv "x")))as[memory_cost|];[|discriminate Args];injection Args as<-.
assert(Found:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct(_&&_)%bool;[injection D as<- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct(YaKw entry mid access val ltac:(unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity)Call)as(fee& -> &Bound)end.
set(entry:=set_var(strlit "need") (ValWord fee) (set_locals(locals s)mid))in*.
destruct(Y42 _ _ _ _ _ _ More eq_refl)as(next&Charge&Rest).
destruct(Yaz YA(panLang.Call(Some(None,None))(strlit "charge_gas")[YKv "need"])entry)as(j&W).
destruct(YCb entry next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&V&Look&Pay&_& -> &_).
assert(Need:Ya entry(strlit "need")fee)by(unfold Ya,entry;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[YKv eval extra.OPT_MMAP]in V;rewrite Need in V;injection V as<-.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
change(code entry)with(code mid)in Look;rewrite Cm,C,Y73 in Look;injection Look as<- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in*end.
split.
- destruct(YaoX _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(Yaom debit paid ev before fee rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+w2n access<=spendable s ev).
apply N.le_trans with(spendable paid ev+w2n fee);[lia|].
rewrite(YfKI debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qa2.Ybw,Yl.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.
Lemma Yh8d {F} target(s site:state 64 F)ev tail:mapped s ->YH ev ->YF s ev ->caller_path Yu8 target site(Y6P tail)s ->exists next,caller_path Yu8 target site tail next/\ reached(Y6P tail)s tail next/\YF next ev/\spendable next ev+100<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold Y6P in Path.
destruct(YYu _ _ _ _ _ _ _ _ Path eq_refl)as(init& [= <-] &SeqPath).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
assert(First:reached(Y6P tail)s(Seq Yaob(Yaoa tail))first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(Y42 _ _ _ _ _ _ SeqPath eq_refl)as(after&Step&Next).
pose proof(reached_child _ _ _ _ _ _ First(seq_right_run _ _ _ _ Step))as Rafter.
assert(A:Yx after=Yx s/\exists fee,Ya after(strlit "access_cost")fee/\100<=w2n fee).
{
rewrite(evaluate_eqn Yaob)in Step;unfold Yaob at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]|vs|nm vs]|];try discriminate Step.
destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[|discriminate Step].
injection Step as<-.
split;[reflexivity|exists(n2w 3000);split;[|vm_compute;discriminate]].
unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-.
split;[reflexivity|exists(n2w 100);split;[|vm_compute;discriminate]].
unfold Ya,first;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
}
destruct A as(Same&fee&Bind&Floor).
assert(E:YF after ev)by(unfold YF;rewrite(f_equal snd Same:globals after=globals s);exact Act).
destruct(Yh8c _ _ _ _ _ _(path_mapped _ _ _ _ M Rafter)Fr E Bind Next)as(u&Walk&R&Eu&Paid).
exists u;split;[exact Walk|split;[exact(reached_trans _ _ _ _ _ _ Rafter R)|split;[exact Eu|]]].
unfold spendable,Qa2.Ybw,Yl in Paid|-*;rewrite(f_equal fst Same:memory after=memory s)in Paid;lia.
Qed.
End QbtD.
Module QbtE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaM.
Open Scope N_scope.
  Lemma YX1 {F} (stop cut:prog 64->bool)target(site:state 64 F)body h first:caller_path stop target site body h ->prefix_target(fun p=>stop p||cut p) []body=Some first ->stop first=false ->exists x,caller_path cut first x body h/\caller_path stop target site first x.
Proof.
intros P;induction P;intros Check Before.
- destruct target;cbn[prefix_target]in Check;rewrite H in Check;injection Check as<-;congruence.
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Dec k sh e b))eqn:C.
+injection Check as<-;exists s;split;[apply at_mark;exact C|eapply after_dec;eassumption].
+destruct(IHP Check Before)as(x&A&B);exists x;split;[eapply after_dec;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Seq a b))eqn:C.
+injection Check as<-;exists s;split;[apply at_mark;exact C|eapply Yxi;eassumption].
+destruct(_&&_)%bool in Check;[|discriminate].
destruct(IHP Check Before)as(x&A&B);exists x;split;[eapply Yxi;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(DecCall k sh f args q))eqn:C.
+injection Check as<-;exists s;split;[apply at_mark;exact C|eapply after_bind;eassumption].
+destruct(IHP Check Before)as(x&A&B);exists x;split;[eapply after_bind;eassumption|exact B].
Qed.
End QbtE.
Module QbtF.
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
Import Qbt7 QYF QT QU Qap QaG QaM QQ Qac Qkr QJ Qa5 QN Qge.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Access.
Context {F:Type} (ev:word 64).
Definition Yh8e(s t:state 64 F):=YF s ev ->YF t ev/\spendable t ev<=spendable s ev.
Lemma Yh8f s:Yh8B Yh8e s s.
Proof. intros E;split;[exact E|reflexivity]. Qed.
Lemma Yh8g s u t:Yh8B Yh8e s u->Yh8B Yh8e u t->Yh8B Yh8e s t.
Proof. intros A B E;destruct(A E)as(Eu&I);destruct(B Eu)as(Et&J);split;[exact Et|eapply N.le_trans;eassumption]. Qed.
Lemma Yh8h root(start:state 64 F):mapped start->YH ev->Yh8C Yh8e root start(strlit "charge_gas").
Proof.
intros M Fr s args p ls rt t val(vs&Args&Look&Clock)R Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 M)as Code.
assert(C:code s=Yi)by(change(code(set_locals ls(dec_clock s))=Yi);rewrite(YlT _ _ _ _ R);exact Code).
assert(D:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite D in Look.
lazymatch type of Look with context[if ?b then _ else _]=>destruct b eqn:Shape in Look end;[|discriminate Look].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|nm arg ns rest Ty Rest];subst;inversion Rest;subst.
destruct arg as[[amount]| |];try discriminate Ty;injection Look as<- <- <-.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Ya entry(strlit "amount")amount)by(change(FLOOKUP(FEMPTY|+ (strlit "amount",ValWord amount)) (strlit "amount")=Some(ValWord amount));rewrite FLOOKUP_UPDATE;reflexivity).
change(Yh8e s t);intros E.
destruct(YKq entry t ev val E Run)as(G&_).
split;[unfold YF;rewrite G;exact E|].
pose proof(YfKI entry t ev amount val Me Fr E A Run)as Debit.
change(spendable t ev+w2n amount=spendable s ev)in Debit;lia.
Qed.
Definition Yh8i(f:mlstring):bool:=existsb(fun x=>bool_decide(x=f)) (List.map strlit["stack_pop";"to_address_masked";"extend_memory_cost2";"is_warm_address"]).
End Access.
End QbtF.
Module QbtG.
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
Import Qg0 Qbt7 QbIW QbtF QZ QT QrZ QsX QD2 Qaa Qap QaG QgJ QQ Qac Qkr Qab QN Qa2 Qge Qfh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yh8j {F} root(start:state 64 F)ev f:mapped start ->YH ev ->Yh8i f=true ->Yh8C(Yh8e ev)root start f.
Proof.
intros M Fr Name x args body ls rt z v En At Body.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 Mx)as C;change(code x=Yi)in C.
change(Yh8e ev en z);intro Ev.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En QD2.YeW4)as ->.
destruct(YEV en ev 16 Mx Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YGT en z ev sp v Ev Sp Body)as(G&_&Words).
split;[unfold YF;now rewrite G|].
unfold spendable,Ybw,Yl;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
- assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
split;[unfold YF;rewrite(proj1(Yxy en z ev v C Ev ltac:(lia)Body));exact Ev|].
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl en ev i).
{ intros i I;unfold Yl;apply(proj2(Yxy en z ev v(proj1 Mx)Ev ltac:(lia)Body));rewrite Yq by lia;lia. }
rewrite(YP9 en z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yl en ev 32)as[len]eqn:R.
destruct(YTU en z ev len v C Ev R Body)as(W&G).
split;[unfold YF;now rewrite G|unfold spendable,Ybw,Yl;now rewrite W].
- assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Has:@YaXc F(Yh guestFn_htab_has)).
{ eapply(@YCM F _(fun s=>s) (fun f=>bool_decide(f=strlit "htab_find_leaf") ||bool_decide(f=strlit "memeq"))%bool);[|vm_compute;reflexivity].
intros f Good;apply Bool.orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f.
- eapply(Yaf9 _[(strlit "t",One);(strlit "key",One)]guestFn_htab_find_leaf One);[vm_compute;reflexivity|exact Yzz].
- eapply(Yaf9 _[(strlit "a",One);(strlit "b",One);(strlit "n",One)]guestFn_memeq One);[vm_compute;reflexivity|exact YVr]. }
assert(Warm:@YaXc F(Yh guestFn_is_warm_address)).
{ eapply(@YCM F _(fun s=>s) (fun f=>bool_decide(f=strlit "htab_has")));[|vm_compute;reflexivity].
intros f G;apply bool_decide_spec in G;subst f;eapply(Yaf9 _[(strlit "t",One);(strlit "key",One)]guestFn_htab_has One);[vm_compute;reflexivity|exact Has]. }
pose proof(Warm en z _ C Body)as Eq.
change(Yj z=Yj en)in Eq.
change(YF(Yj z)ev/\spendable(Yj z)ev<=spendable en ev).
rewrite Eq;split;[exact Ev|reflexivity].
Qed.
End QbtG.
Module QbtH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa Qbf Qg0 Q7y QCm QMm QL7 QbYx QBV QZ QT QrZ QdX Qco Qaa Qap Qcf Qbl QbD Qfp QtB Qql QAB QQ QjM Qf2 Qfx Qac QJ Qaj Qbv Qmx QlI QN Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition Y8u(p:prog 64):=match p with|Seq _(DecCall k _ _ _ _)=>bool_decide(k=strlit "dl") |_=>false end.
Definition Yh8k f0:=before_mark Y8u(Ydu(Yh f0)).
Definition Yh8l f:=YJw f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Lemma Yh8m f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yjk(fun _=>false)(effect_function Yh8l 5)(Yh8k f0)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylt o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Hand:Yfq ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\YZ x).
Lemma Yh8n(e y:state 64 F)f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->Live e ->evaluate(Yh8k f0,e)=(None,y) ->Live y.
Proof.
intros Kind M Ie Run.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlR x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXI o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Yp3;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
refine(YCA _ e Live T _(Yqm _ _ Live T Yh8l _ M 5)M(fun _=>false)_ _(Yh8m f0 Kind)e None y(reached_root _ _)Ie Run Logic.I).
2:{ intros q Sp;discriminate. }
intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yh8l in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;split.
*exact(YgRE o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YwD _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
*exact(YgRE o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YwD _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgMe o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
Qed.
End Prefix.
End QbtH.
Module QbtI.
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
Import Qbf Qg0 QbtH Qzk QO8 QBV QT QrZ Qee Qco Qaa Qap QaK Qcf Qbo QtB Qql QAB QQ QjM Qf2 Qfx Qac QJ Qaj Qbv Qmx QN Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition Ynn {F}(o:state 64 F)ev rec(x:state 64 F):=rjbL o ev rec x/\YdU x ev.
Lemma Yh8o {F} stmt(e y o:state 64 F)ev rec r:Yjk Yns(effect_function Yh8l 5)stmt=true ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Ynn o ev rec e ->evaluate(stmt,e)=(r,y) ->YaX r ->Ynn o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=Ynn o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _(I&L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(Yty x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(YCA _ e Q T _(Yqm _ _ Q T Yh8l _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yh8l in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(YffZ _ e ev rec M Fe Gap site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact(conj Ix Len)].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(YffZ _ e ev rec M Fe Gap site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ apply(Yty x z ev Len);apply Mem;left;rewrite Yq by lia;lia. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
- intros q Sp x r0 z At(Ix&Len)Body Fl;destruct q;try discriminate Sp.
split;[exact(Yfxg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl)|].
apply(Yty x z ev Len).
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e0)as[[[dst]| |]|]eqn:A,(eval x e1)as[v|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sp Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Body))).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;cbn in In;destruct In as[<-|[<-|[]]];discriminate.
Qed.
Lemma YKh {F}(o x y:state 64 F)ev rec:Yx y=Yx x ->Ynn o ev rec x ->Ynn o ev rec y.
Proof.
intros E(I&L);split;[exact(rjbL_data o x y ev rec E I)|].
apply(Yty x y ev L);now rewrite(f_equal fst E:memory y=memory x).
Qed.
Lemma Yh8p {F}(h y o:state 64 F)ev rec f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Ynn o ev rec h ->evaluate(Yh8k f0,h)=(None,y) ->Ynn o ev rec y.
Proof.
intros Kind M Fr Gap H E.
assert(Check:Yjk Yns(effect_function Yh8l 5)(Yh8k f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh8o _ h y o ev rec None Check M Fr Gap H E Logic.I).
Qed.
End QbtI.
Module QbtJ.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaq QaM Qa5t QJ Qab QN.
Open Scope N_scope.
Section PricePath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yj y=Yj x ->P x ->P y.
Definition Yh8q root(start:state 64 F)f:=forall site s args p ls rt t v,YJ site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->P t.
Local Opaque evaluate Yi.
Lemma Yh8r root(start:state 64 F)allow(env:forall f,allow f=true ->Yh8q root start f)p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;cbn[straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as<-;trivial.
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
Qed.
Lemma prefix_price_sound root(start:state 64 F)allow(env:forall f,allow f=true ->Yh8q root start f)mark target u p s:caller_path mark target u p s ->prefix_gas mark allow p=true ->reached root start p s ->P s ->P u.
Proof.
induction 1;intros Checked R Ps;[exact Ps| | |].
- cbn[prefix_gas]in Checked;rewrite H in Checked;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]|eapply(Data s);[reflexivity|exact Ps]].
- cbn[prefix_gas]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]|].
eapply Yh8r;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0|exact Ps].
- cbn[prefix_gas]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]|].
eapply(Data mid);[reflexivity|];refine((env _ A _ _ _ _ _ _ _ _ _ R Ps H0 H1));split;reflexivity.
Qed.
End PricePath.
End QbtJ.
Module QbtK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbZ4 QbcG QbX9 Q9A Qbca QO0 QYw QbdR QXi Qbdw QbZ2 QSf QbZG Qas QT Q0X QDc QeY Qb1 Qap QaE QaV QmL QQ QeU Qac Qaq QJ Qab QlI QN QCO Qak QAu QbST Qar Qa7.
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
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yh8s(h:S)f0 ev rec:=forall site f args x p ls rt val z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->YJ site f args ->reached(Ydu(Yh f0))h site x ->Live ev rec(ev+n2w 112)%w x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec(ev+n2w 112)%w z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Lemma Yh8t h f0 ev rec: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgcX bs pl rows n bo arr tx log buf msg fence first h f0 ev -> (forall site args x p ls rt v z,YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->(forall q,w2n rec<=w2n q ->memory z q=memory x q)) ->Yh8s h f0 ev rec.
Proof.
intros Kind H Before After Arena M Fr Gap Stack Init Safe Price Lookup.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
intros site f args x p ls rt val z Fns Here Visit I0 Enter Body.
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YJ q(strlit "ext_code_of")args' ->reached(Ydu(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\(forall q,w2n rec<=w2n q ->memory z' q=memory y q)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YHd bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YgcZ s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGQ(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Ygd opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgS0 opcode h x site args Op Mh Visit Here _).
destruct(wmark(YhS opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(YgS1 x ev ls Fr(proj2(proj2 I0))).
exact(YgRT opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgS7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|intros q Q;apply High;pose proof(YcS x ev rec(proj1(proj2 Wa)));lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydu(Yh f0))h YjG en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y6b en z val(fun y=>Live ev rec a y/\(forall q,w2n rec<=w2n q ->memory y q=memory x q))Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru);split.
-- exact(YgYt s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
intros q Q;rewrite Hi;[exact(Ru q Q)|pose proof(YcS s ev rec Stack);lia].
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YjG en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly Kp).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz Kp).
Qed.
End Loss.
End QbtK.
Module QbtL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtI QCm QbcG Qzk QbX9 Q9A Qbca QO0 QbtJ QbtK QHf QbtF QbZ2 QSf QL7 QbYx Qyd Qas QO8 QZ QT Qb1 Qee Qaa Qap QaE QaV QdJ QaM QAB QQ Qa5t QJ Qab Qaj QlI QN Qa2 Qge QH3 Qa7.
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
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yh8u h f0 ev rec target x u p:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yh8s s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->reached(Ydu(Yh f0))h p x ->caller_path Yu8 target u p x ->prefix_gas Yu8 middle_calls p=true ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w u/\spendable u ev<=spendable x ev/\ (forall o,Ynn o ev rec x ->Ynn o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R&C);split.
- intros L Input;exact(YJs x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YJr x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypn x0 z ev ->(Links ev x0/\Tables x0/\YmS s x0 ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x0 z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x0 z ev msg Saved(YTF x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(I:=fun y=>Live ev rec a y/\spendable y ev<=spendable x ev/\ (forall o,Ynn o ev rec x ->Ynn o ev rec y)).
refine(prefix_price_sound I _ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E(Ly&Y&V);split.
+exact(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Ly).
+split;[|intros o View;exact(YKh o y z ev rec(f_equal(@Yx _)E)(V o View))].
change(spendable(Yj z)ev<=spendable x ev);rewrite E;exact Y.
- intros f Name site y args b ls rt z val Here At(Iy&Y&V)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+pose proof Iy as(((_&Sx&_) &Px) &Bf&Ga).
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
split.
*split.
-- exact(YgRE s bs tx msg fence first ev rec a Fr Gap Cls(fun w=>Links ev w/\Tables w/\YmS s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(YwD _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*split.
2:{ intros o View;destruct(V o View)as((Bank&_) &Len).
split.
- split;[exact(Yli _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YwD _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(YffZ _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(Yh8h ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdIo _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz&Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Room&_);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybw,Yl;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_&Obs) &_) &Len).
split;[|exact(Yty y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
End Loss.
End QbtL.
Module QbtM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtH QCm QbcG QbX9 Q9A Qbca QO0 QHf QbZ2 QSf QL7 QE5 Qas QZ QT Qb1 Qap Qbl QbD QaE Qql QdJ QmL QaM QQ Qab Qaj QlI QN Qa52 Qar Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem Yh8v {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->exists t,evaluate(before_mark mark p,s)=(None,t) /\Yj t=Yj u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t&Tail&Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t&Tail&Mem);destruct H0 as(vs&Args&Look&Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yh8w start0 kb0 h f0 ev rec u: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start0 s bs pl rows n bo arr tx log buf address msg fence first lo kb0 ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->caller_path Y8u(after_access(Ydu(Yh f0)))u(Ydu(Yh f0))h ->Live ev rec(ev+n2w 112)%w u.
Proof.
intros Kind H Before After Buffer Arena M Fr Gap Stack(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Seed Walk.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yh8v _ _ _ _ _ Walk)as(y&Run&E).
refine(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y u Fr Gap Cls Before After(f_equal(@Yx _)(eq_sym E))(f_equal(@memaddrs _ _)(eq_sym E))(f_equal(@be _ _)(eq_sym E))_).
refine(Yh8n s bs tx msg fence first ev rec a Fr Gap Cls(fun x=>Links ev x/\Tables x/\YmS s x ev msg)Move h y f0 Kind Mh _ Run).
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QbtM.
Module QbtN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbtD QbtH Qap Qbl QaG QaM QQ QlI Qge Qa52 QH3.
Open Scope N_scope.
Lemma Yh8x {F} target(x:state 64 F)body h:caller_path Yu8 target x body h ->prefix_target(fun p=>YgI p||Yu8 p) []body=Some target ->YgI target=false ->caller_path Yu8(Ydu target)x(Ydu body)h.
Proof.
intros Path;unfold Ydu;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target YgI Yu8 orb]in Test.
cbn[before_mark YgI];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target YgI Yu8 orb]in Test.
destruct(_&&_)%bool in Test;[|discriminate].
cbn[before_mark YgI];eapply Yxi;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(YgI(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Lemma Yh8y {F} (s w:state 64 F)ev tail:mapped s ->YH ev ->YF s ev ->Y8u tail=true ->caller_path Y8u tail w(Y6P tail)s ->spendable w ev+100<=spendable s ev.
Proof.
intros M Fr E Hit Path.
  assert(P:caller_path Yu8(request_site Skip)w(Y6P(request_site Skip))s).
{ unfold Y6P,Yaoa in*.
inversion Path;subst;[discriminate|].
eapply after_dec;[reflexivity|eassumption|eassumption|].
match goal with H:caller_path _ _ _(Seq _ _)_|- _=>inversion H;subst end;[discriminate|].
eapply Yxi;[reflexivity|eassumption|].
match goal with H:caller_path _ _ _(DecCall _ _ _ _ _)_|- _=>inversion H;subst end;[discriminate|].
eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|].
match goal with H:caller_path _ _ _(Seq(Call _ _ _)_)_|- _=>inversion H;subst end.
{ destruct tail;first[discriminate Hit|discriminate H]. }
eapply Yxi;[reflexivity|eassumption|].
match goal with H:caller_path _ ?t _ ?t _|- _=>inversion H;subst;try congruence end.
apply at_mark;reflexivity. }
destruct(Yh8d _ _ _ _ _ M Fr E P)as(u&Q&_&_&Paid).
inversion Q;subst;try discriminate;exact Paid.
Qed.
End QbtN.
Module QbtO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtG QbtH QbtI QbtE Qbt7 Q9A QO0 QbtL QbtM QbtK QbtF QbtN QbZ2 QSf QE5 Qas Qawh QT Qb1 Qee Qap Qbl QaG Qft QbD QaE QmL QaM QQ Qa5t Qac QJ Qab Qaj QlI QN Qge Qa52 QH3 QTd Qar.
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
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yh8z start kb h op ev rec x:let f0:=Yax op in let body:=Yh f0 in let pre:=Ydu body in(op=244 \/op=250) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yh8s s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->caller_path Yu8(request_site(YQW body))x body h ->Live ev rec(ev+n2w 112)%w x/\spendable x ev+100<=spendable s ev/\ (YdU s ev ->Ynn s ev rec x).
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Path.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Cut:prefix_target(fun p=>YgI p||Yu8 p) []body=Some(request_site(YQW body)))by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh8x _ _ _ _ Path Cut eq_refl)as P.
assert(A:prefix_target(fun p=>Yu8 p||Yaoc p) []pre=Some(Y6P(after_access pre)))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ P A eq_refl)as(u&Early&Rest).
assert(Pre:prefix_gas Yaoc Yh8i pre=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh8E(Yh8e ev) (Yh8f ev) (Yh8g ev)_ _ _(fun f=>Yh8j(before_mark Yaoc pre)h ev f Mh Fr)_ _ _ _ _ Early Pre(reached_root _ _))as Kept.
destruct(Kept E)as(Eu&I).
change(spendable u ev<=spendable(Yj h)ev)in I;rewrite H in I;change(spendable u ev<=spendable s ev)in I.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
assert(Mark:Y8u(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(A2:prefix_target(fun p=>Y8u p||Yaoc p) []pre=Some(Y6P(after_access pre)))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(B:prefix_target(fun p=>Yu8 p||Y8u p) []pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Yu8(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ P B Off)as(v&Init&Walk).
destruct(YX1 _ _ _ _ _ _ _ Init A2 eq_refl)as(w&Entry&Debit).
assert(u=w)by exact(Y2P _ _ _ _ _ _ Early Entry);subst w.
pose proof(Yh8y u v ev _(path_mapped _ _ _ _ Mh Visit)Fr Eu Mark Debit)as Fee.
pose proof(Yh8w s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
assert(Check:prefix_gas Yu8 middle_calls(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(Yh8u s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec _ v x _ Mh Fr Gap Stack Before After Writers(cut_path_reaches _ _ _ _ _ Init)Walk Check V)as(L&J&Keep).
split;[exact L|split;[lia|]].
intros Len;apply Keep.
destruct(Yh8v _ _ _ _ _ Init)as(y&Eval&Same).
apply(YKh s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
refine(Yh8p h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(YKh s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len).
Qed.
End Loss.
End QbtO.
Module QbtP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QcA QZ QT Qag Q9i QFM Qav Qcu Qap Qcf Qbl QbI QaG QaM QQ QjM QbeT Qaf QJ QlI QN Qa2 Qge QcI Qa7.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yi evaluate.
Definition Yh90 op:=before_mark YgI(Ygdn op).
Lemma Yh91 {F} op(s t:state 64 F)ev: (op=244 \/op=250) ->code s=Yi ->YF s ev ->evaluate(Yh90 op,s)=(None,t) ->YF t ev/\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:YbRr(YwN[72])(fun _ _=>false)YJw(Yh90 op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:YqZ(Yh90 op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")YnL(Yh90 op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(Yao _ _(proj1 active_writer_table)(Yh90 op,s)C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:YfJ(Yh90 op)s addr).
{ apply(YbRs(YwN[72])(fun _ _=>false)YJw _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(YeI Y4U YJw setup_reads_only u f args b ls rt(YN _ _ C _ _ At)En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaR Y4U YJw setup_reads_only _(set_locals ls(dec_clock u))_ st(YN _ _ C _ _ At)Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(YB8 _ _ _ _ _ _ _ Ok(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _ C G At))Ev)D V)as(i&w& [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(Yh0(Yh90 op)s addr C Foot(_,_) (reached_root _ _)Valid _ _ Run).
Qed.
Lemma Yh92 {F} op target(site s:state 64 F)ev: (op=244 \/op=250) ->mapped s ->YF s ev ->caller_path YgI target site(Ygdn op)s ->spendable site ev=spendable s ev.
Proof.
intros Kind M Ev Path.
destruct(YfS _ _ _ _ _ Path)as(z&Run&Same).
destruct(Yh91 op s z ev Kind(proj1 M)Ev Run)as(_&Keep).
unfold spendable,Ybw,Yl;rewrite<-(f_equal fst Same:memory z=memory site).
rewrite !Keep by(intro E;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.
End QbtP.
Module QbtQ.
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
Import QkZ QbtI QLt Qzk QbtP QcA Qi9 Qap QaY Qql QaM QQ Qbc Qac QbeT Qay QJ QlI QN SiteEm QG Qao Qge.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yh93 {F}(start s t o:state 64 F)ev rec args:mapped start ->reached QG.entry_call start(discard "extend_memory" args)s ->YH ev ->w2n rec+104<=w2n ev ->Ynn o ev rec s ->evaluate(discard "extend_memory" args,s)=(None,t) ->mapped t/\Ynn o ev rec t/\spendable t ev<=spendable s ev.
Proof.
intros M At Fr Gap View Call.
pose proof View as(((St&_) &Buf&Arena) &Len).
assert(Stack:Yiq s ev rec)by exact(conj St Len).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[exact(YI _ _ _ _ Call Ms)|].
destruct(Yaz YA(discard "extend_memory" args)s)as(j&W).
destruct(YCb s t _ _ j Call W)as(vs&p&ls&rt&rv&z&grade&Args&Look&Body&_& -> &_).
assert(Tick:clock s<>0)by(intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate).
assert(Enter:QJ.entry_call s(strlit "extend_memory")args p ls rt)by(exists vs;auto).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as Hit.
destruct(YdIn QG.entry_call start _(proj1 M)eq_refl Hit)as(amount&Arg&Small&_).
destruct(Y3H start s ev rec M Fr Gap _ z amount rv Hit Ms(conj Stack(N.le_refl _)) (proj1 Stack)Buf Arena Arg Small Body)as((_&Aligned) &Pay).
split;[split;[|exact Aligned]|exact Pay].
exact(YHO start s z o(discard "extend_memory" args)ev rec args _ _ _ _(proj1 M)At(conj eq_refl eq_refl)Ms Fr Gap(proj1 View)Enter Body Logic.I).
Qed.
Lemma Yh94 {F} op(o s t:state 64 F)target ev rec: (op=244 \/op=250) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ynn o ev rec s ->caller_path YgI target t(Ygdn op)s ->Ynn o ev rec t/\spendable t ev=spendable s ev.
Proof.
intros Kind M Fr Gap View Walk.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as E.
split;[|exact(Yh92 op _ t s ev Kind M E Walk)].
destruct(YfS _ _ _ _ _ Walk)as(y&Eval&Same).
apply(YKh o y t ev rec(eq_sym Same)).
refine(Yh8o _ s y o ev rec None _ M Fr Gap View Eval Logic.I).
destruct Kind as[->| ->];vm_compute;reflexivity.
Qed.
End QbtQ.
Module QbtR.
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
Import QkZ QLt Qzk QT Qi9 Qap QaG QbD QaY QaM QQ Qbc Qac Qay QJ QN SiteEm QG Qao Qge Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yh95 {F}(start s t:state 64 F)ev rec args:mapped start ->reached QG.entry_call start(discard "extend_memory" args)s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Yad s ev ->YZ s ->evaluate(discard "extend_memory" args,s)=(None,t) ->mapped t/\YF t ev/\spendable t ev<=spendable s ev.
Proof.
intros M At Fr Gap Stack Buf Arena Call.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[exact(YI _ _ _ _ Call Ms)|].
destruct(Yaz YA(discard "extend_memory" args)s)as(j&W).
destruct(YCb s t _ _ j Call W)as(vs&p&ls&rt&rv&z&grade&Args&Look&Body&_& -> &_).
assert(Tick:clock s<>0)by(intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate).
assert(Enter:QJ.entry_call s(strlit "extend_memory")args p ls rt)by(exists vs;auto).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as Hit.
destruct(YdIn QG.entry_call start _(proj1 M)eq_refl Hit)as(amount&Arg&Small&_).
destruct(Y3H start s ev rec M Fr Gap _ z amount rv Hit Ms(conj Stack(N.le_refl _)) (proj1 Stack)Buf Arena Arg Small Body)as((((E&_) &_) &_) &Pay).
exact(conj E Pay).
Qed.
End QbtR.
Module QbtS.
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
Import QfV Qzk QT QU Qgp Qee Qap QaM Qbc QbX QJ Qaj QlI QN Qa2 QH3.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yh96 {F} target(site s:state 64 F)tail:code s=Yi ->caller_path YgI target site(request_site tail)s ->exists x request,caller_path YgI target site(Yaoh tail)x/\ reached(request_site tail)s(Yaoh tail)x/\ Ya x(strlit "gw")request/\Yx x=Yx s.
Proof.
intros C Path.
unfold request_site in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(YfI _ Sv)as(request& ->).
pose proof Enter as(vs&Args&Look&Tick);rewrite C in Look.
assert(Check:arithmetic_function 1(strlit "sat_word")=true)by(vm_compute;reflexivity).
pose proof(Yt3 1 _ Check _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Call)as Same.
eexists;exists request;split;[exact P|split].
- eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
- split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Same].
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QbtS.
Module QbtT.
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
Import QbtI QbfR QbtB QbtC QcA QZ QT QU Qap QaK Qam QaG Qft QUX QaM QQ QJ QlI Qa54 QN Qa2 Qge QH3 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Yh97:prog 64:=DecCall(strlit "started")One(strlit "generic_call") []Skip.
Lemma Yh98 {F}(s site:state 64 F)target tail:caller_path YgI target site(Yaoh(Seq Yaon tail))s ->exists paid rest,caller_path YgI target site(Seq Yaon tail)paid/\ evaluate(Yaon,paid)=(None,rest) /\caller_path YgI target site tail rest/\ caller_path YgI Yh97 paid(Yaoh Yh97)s/\ caller_path YgI Yh97 rest(Yaoh(Seq Yaon Yh97))s/\ reached(Yaoh(Seq Yaon tail))s tail rest.
Proof.
intros Path;unfold Yaoh in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(Y42 _ _ _ _ _ _ P eq_refl)as(paid&Charge&More).
destruct(Y42 _ _ _ _ _ _ More eq_refl)as(rest&Store&Exit).
exists paid,rest;split;[exact More|split;[exact Store|split;[exact Exit|]]].
split.
- eapply after_bind;[reflexivity|exact Enter|exact Call|exact Sv|reflexivity|].
eapply Yxi;[reflexivity|exact Charge|apply at_mark;reflexivity].
- split.
+eapply after_bind;[reflexivity|exact Enter|exact Call|exact Sv|reflexivity|].
eapply Yxi;[reflexivity|exact Charge|].
eapply Yxi;[reflexivity|exact Store|apply at_mark;reflexivity].
+unfold Yaoh.
eapply reached_child;[|exact(seq_right_run _ _ _ _ Store)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Charge)].
eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh99(s site o:S)op ev rec request gas:let body:=Yh(Yax op)in(op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Ya s(strlit "gw")request ->w2n rec+104<=w2n ev ->Ynn o ev rec s ->caller_path YgI(Y8U body)site(Yaoh(YQW body))s ->eval site YJO=Some(ValWord gas) ->exists rest,caller_path YgI(Y8U body)site(YPn body)rest/\ reached(Yaoh(YQW body))s(YPn body)rest/\ Ynn o ev rec rest/\spendable rest ev+w2n gas=spendable s ev.
Proof.
intros body Kind M Fr Act Req Gap View Path Field.
assert(Shape:YQW body=Seq Yaon(YPn body))by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite Shape in Path.
destruct(Yh98 _ _ _ _ Path)as(paid&rest&Walk&Store&Exit&ToPaid&ToRest&Visit).
destruct(Yh8b _ _ _ _ _ _ M Fr Act Req ToPaid)as(u&child&Stop&Mcg&_&E&Debit).
assert(u=paid)by(inversion Stop;subst;try discriminate;reflexivity);subst u.
rewrite<-Shape in Walk.
assert(Stable:preserves_to YgI(strlit "mcg")(YQW body)=true).
{ unfold body;destruct Kind as[->| ->];vm_compute;reflexivity. }
pose proof(path_local _ _ _ _ _ _ Walk Stable)as Seen.
rewrite Mcg in Seen;unfold YJO in Field;cbn[eval]in Field;rewrite Seen in Field;injection Field as<-.
exists rest;split;[exact Exit|split;[rewrite Shape;exact Visit|]].
split.
- destruct(YfS _ _ _ _ _ ToRest)as(y&Eval&Same).
apply(YKh o y rest ev rec(eq_sym Same)).
refine(Yh8o _ s y o ev rec None _ M Fr Gap View Eval Logic.I).
vm_compute;reflexivity.
- destruct(Yvb _ _ _ _ Store)as(v&V).
destruct(Yaoo _ _ _ _ V)as(a&b&_&_& ->).
destruct(YbT _ _ _ _ _ _(YdQ paid _ ev 184 E)V Store)as(_&_&Keep).
rewrite<-Debit;unfold spendable,Ybw,Yl.
rewrite !Keep by(intro H;apply YdI in H;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.
End QbtT.
Module QbtU.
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
Import QbtI QbtE QbtQ QbsD QbtS QbtB QbtT QZ QT QU Qgp Qb1 Qee Qap Qft Qxa QUX QaY QaM QQ Qbc Qac QbeT Qq8 QJ QlI Qa54 QY QN QG Qa2 Qge QH3 Qlk QTd.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh9A(start a h t:S)op ev rec ret:let body:=Yh(Yax op)in(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev ->evaluate(body,h)=(Some(panSem.Return ret),t) -> (forall x,caller_path Yu8(request_site(YQW body))x body h ->Ynn a ev rec x/\spendable x ev+2<=spendable a ev) -> (forall en mid gas,reached body h Ybn en ->Ymc en ->Ya en(strlit "gas")gas ->YaE en ev rec ->Yeu a en ev rec ->YdU en ev ->spendable en ev+w2n gas+2<=spendable a ev ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->YmV a mid ev rec) ->YmV a t ev rec.
Proof.
intros body Kind M At Fr Gap Run Before Launched.
refine(Yh8P op a h t ev rec ret Kind(path_mapped _ _ _ _ M At)Fr Gap Run _ Launched).
intros site pre gas Path Exec Data Field.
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
refine(conj Stack(conj Obs(conj Len _))).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybw,Yl;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
Qed.
End QbtU.
Module QbtV.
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
Import Qao Qay QT QN Qam.
Open Scope N_scope.
Import QU Qap Qa2 Qpy Qly Qa7 QaZ QpT QsU Qm9 QJ QC7 Qab Qlk Qf2 Ql4.
Local Opaque evaluate Yi.
Import QbEK QkZ.
Theorem Yh9B {F}(s t:state 64 F)ev empty err gas:Ya s(strlit "gas")gas ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->exists u last branch,Ya u(strlit "gas")gas/\ (branch=YTn \/branch=snd YxW) /\ reached Ybn s branch u/\ evaluate(branch,u)=(Some(Exception evm_tag err),last) /\Yj t=Yj last/\globals u=globals s/\ (forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YE0(Dec(strlit "msg")One(Ybc(strlit "ev")112)Yap2)))s)in Root.
destruct(Yd6l true _ _ _ _ _ _ err Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YH2 YE0 _ x z err Code ltac:(vm_compute;reflexivity)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNm x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yd6l true _ _ _ _ _ _ err Body)as(v&last&V&Tail&End2).
destruct(Qly.YTk _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
assert(Loc:locals y=locals x).
{ destruct(Yaz YA YE0 x)as(k&W).
destruct(YCb x y _ _ k Clear W)as(vs&p&ls&sh&rv&post&j&Args&Lookup&Call&_& -> &_).
reflexivity. }
assert(Amt:Ya u(strlit "gas")gas).
{ unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybc(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YVy(snd YxW),u)=(Some(Exception evm_tag err),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YVy,u))as[[r|]mid]eqn:Guard.
2:{ destruct(YapU _ _ Guard)as(-> &_).
exists u,last,(snd YxW);split;[exact Amt|split;[now right|split]].
- exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard)).
- split;[exact Tail|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]]. }
injection Tail as -> ->.
unfold YVy in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YxW)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate Guard].
exists u,last,YTn;split;[exact Amt|split;[now left|split]].
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YxW))YTn panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End QbtV.
Module QbtW.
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
Import Qbsd QZ QU QsU QC7 QmM Qb1 Qap QaO Qam QaG Q7k QbEF QaY Qql QQ QvD Qac Qct QJ Qab QN Qa2 Qge Qlk Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbtV QbZ5 QbEK QBt QAa Qf2 Qar QmC Qaa.
Lemma Yh9C {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->Ya9 s ev rec ->evaluate(YLr,s)=(Some(Exception evm_tag rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(Exception evm_tag rv),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(discard "stack_push" args,s))as[[r|]u]eqn:Call.
- injection Run as -> ->.
destruct(YcND s t args ev rv M Fr Ev(Yer8 _ _ Stack)Call)as(_&_&Data).
unfold spendable,Ybw,Yl;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;discriminate.
Qed.
Lemma Yh9D {F}(s t:state 64 F)ev rec rv gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ya s(strlit "gas")gas ->evaluate(YTn,s)=(Some(Exception evm_tag rv),t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:YdX s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YH2(Ywf 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2(Ywf 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YH2 YqQ _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(Yfxa s u s ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfxa u v s ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfxb v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(Yh9C w t ev rec rv(YI _ _ _ _ Cond Mv)Fr(proj1(proj1 Iw))Push).
refine(N.le_trans _ _ _(Yh7J v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond)_).
destruct(Yap6 _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yap6 _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybr _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Ya in Gas,Amt;rewrite Gas in Amt;injection Amt as<-.
unfold spendable,Ybw,Yl in*.
rewrite Other,Other,(Keep(ev+n2w 192)%w)by(intro E;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia).
rewrite Total,Reg;pose proof(YayJ reg gas);lia.
Qed.
Theorem Yh9E {F}(s t:state 64 F)ev rec flag gas:mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ya s(strlit "gas")gas ->evaluate(Ybn,s)=(Some(Exception evm_tag flag),t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Ga Fr Gap Sx Gas Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(Yh9B s t ev empty flag gas Gas(proj1 M)Ev Empty Run)as(u&last&branch&Amount&Kind&At&Branch&End&Gl&Mem).
assert(Iu:YdX s u ev rec).
{ apply(YfxZ s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->Yl u ev i=Yl s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
change(spendable(Yj t)ev<=spendable s ev+w2n gas);rewrite End.
destruct Kind as[->| ->].
- refine(N.le_trans _ _ _(Yh9D u last ev rec flag gas(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Amount Branch)_).
unfold spendable,Ybw;rewrite !Keep by auto;lia.
- assert(Gu:YZ u)by(unfold YZ,YaH in*;rewrite Gl;exact Ga).
assert(Ar:child_arena u rec).
{ destruct Gu as(hp&fp&top& (_&Fp&T) &_&_&_&Ord&_).
destruct(proj1 Iu)as(_& (b&cap&top1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(YgRU u last rec flag(path_mapped _ _ _ _ M At)Gu Ar Branch)as(_&Words).
assert(Same:forall i,i=64 \/i=192 ->Yl last ev i=Yl u ev i).
{ intros i I;apply Words;right;rewrite Yq by(destruct Fr as(_&Rf&_);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia. }
change(spendable last ev<=spendable s ev+w2n gas).
unfold spendable,Ybw;rewrite !Same,!Keep by auto;lia.
Qed.
End QbtW.
Module QbtX.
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
Import QbIU QZ QT QU QsU QC7 Qgp QmM Qb1 Qee Qap QaO Qam QaG Q7k QbEF Qql QQ QvD Qac QJ Qab QN Qge Qlk Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbtW QbZ5 QbtA QbsE QbEK Qf2 Qar QmC Qaa.
Lemma Yh9F {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(YTn,s)=(Some(Exception evm_tag rv),t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:YdX s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YH2(Ywf 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2(Ywf 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YH2 YqQ _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(Yfxa s u s ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfxa u v s ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfxb v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(YffU YLr w t ev rec 2 _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr Gap(proj1 Iw)Push eq_refl).
rewrite(Yh8J v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond).
destruct(Yap6 _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yap6 _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybr _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yl;rewrite Other,Keep by(intro E;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.
Theorem Yh9G {F}(a s t:state 64 F)ev rec flag gas:mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ya s(strlit "gas")gas ->Yeu a s ev rec ->YdU s ev ->spendable s ev+w2n gas<=spendable a ev ->evaluate(Ybn,s)=(Some(Exception evm_tag flag),t) ->Ysx a t ev rec.
Proof.
intros M Ga Fr Gap Sx Gas Obs Len Budget Run.
assert(Ar:child_arena s rec).
{ destruct Ga as(hp&fp&top& (_&Fp&T) &_&_&_&Ord&_).
destruct Sx as(_& (b&cap&top1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(Yfxm s t ev rec flag M Fr Gap Ga Ar Sx Run)as(((Et&Rt&Em&_) &_) &Keep).
split;[exact Et|split;[exact Rt|split;[exact Em|]]].
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split;[|exact(N.le_trans _ _ _(Yh9E s t ev rec flag gas M Ga Fr Gap Sx Gas Run)Budget)].
apply(Yty s t ev Len).
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfRV s t ev empty flag(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
assert(Iu:YdX s u ev rec).
{ apply(YfxZ s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in In|-*;tauto. }
rewrite(f_equal(@memory 64 _)End:memory t=memory last).
transitivity(Yl u ev 32).
- destruct Cases as[->| ->].
+exact(Yh9F u last ev rec flag(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Branch).
+assert(Gu:YZ u)by(unfold YZ,YaH in*;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena;rewrite Gl;exact Ar).
apply(proj2(YgRU u last rec flag(path_mapped _ _ _ _ M At)Gu Au Branch)).
right;rewrite Yq by(destruct Fr as(_&Rf&_);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mem;intros i I E;cbn[List.In]in I;apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia.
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
Import Parameters.
Import SourceSemantics.
Import QbtI QbtE QbtQ QbtS QbtB QbtT QZ QT Qgp Qb1 Qee Qap Qft Qxa QUX QaY QaM QQ Qbc Qac QbeT QJ QlI Qa54 QY QN QG Qa2 Qge QH3 Qlk QTd.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbsE QbtX QcA Qji QAQ QGj QSe Qf2 Qab Qa5 Qar.
Import extra.
Local Opaque Yh.
Theorem Yh9H(start a h t:S)op ev rec ret:let body:=Yh(Yax op)in(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev ->evaluate(body,h)=(Some(Exception(strlit "EvmErr")ret),t) -> (forall x,caller_path Yu8(request_site(YQW body))x body h ->Ynn a ev rec x/\spendable x ev+2<=spendable a ev) -> (forall en,reached body h Ybn en ->YZ en) -> (evaluate(Ydu body,h)=(Some(Exception(strlit "EvmErr")ret),t) ->Ysx a t ev rec) ->Ysx a t ev rec.
Proof.
intros body Kind M0 At0 Fr Gap Run Before Arena EarlyFault.
pose proof(path_mapped _ _ _ _ M0 At0)as M.
assert(Cut:prefix_target YgI[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls body))QGj.after_started))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YDG _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(site&last&Path&Site&Bind)];[exact(EarlyFault Early)|].
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(res&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply Yap8 in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Yls body))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_&&_)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as ->_.
exfalso;refine(YjH(after_started,_)_(eq_refl:evm_free YeU after_started=true)_ _ Tail ret eq_refl).
exact(proj1(YI _ _ _ _ Body(path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
assert(First:List.nth_error(fst(Yls body))0=Some YJO)by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite(YlT _ _ _ _ Site),(proj1 M)in Look.
destruct(Yh8O site _ _ _ _ _ First Args Look)as(gas&Arg&Gas).
change(Ysx a(Yj t)ev rec);rewrite Exit.
assert(Paid:YaE site ev rec/\Yeu a site ev rec/\YdU site ev/\ spendable site ev+w2n gas+2<=spendable a ev).
{ assert(P0:caller_path YgI(Y8U body)site body h)by(unfold Y8U,Yls;rewrite Cut;exact Path). clear Cut At;rename M into Mh;rename M0 into M;rename At0 into At.
assert(Cut:prefix_target(fun p=>YgI p||Yu8 p) []body=Some(request_site(YQW body)))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ P0 Cut eq_refl)as(x&Early&After).
destruct(Before x Early)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Visit))as Mx.
destruct(Yh96 _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Same).
pose proof(reached_trans _ _ _ _ _ _ Visit Step)as Local.
pose proof(reached_trans _ _ _ _ _ _ At Local)as All.
pose proof(YKh a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(Yh99 u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Arg)as(rest&More&R&Vr&Debit).
assert(Shape:YPn body=Seq(discard "extend_memory"[Y6g])(Ygdn op))by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y42 _ _ _ _ _ _ More eq_refl)as(z&Call&Tail).
destruct(Yh93 start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))Fr Gap Vr Call)as(Mz&Vz&Drop).
destruct(Yh94 op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack&Obs) &_) &Len) &Final).
refine(conj Stack(conj Obs(conj Len _))).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybw,Yl;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
}
destruct Paid as(Stack&Obs&Len&Pay).
exact(Yh9G a _ mid ev rec ret gas(path_mapped _ _ _ _ M At) (Arena _ At)Fr Gap(YeG site(set_locals ls(dec_clock site))ev rec eq_refl Stack)Gas Obs Len(N.le_trans _ _ _(N.le_add_r _ 2)Pay)Body).
Qed.
End QbtY.
Module QbtZ.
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
Import Qbf QbtH Qzk QBV QT QrZ Qee Qap Qcf Qbo QtB QAB QQ QjM Qf2 Qfx Qac QJ Qaj Qmx QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QbtF QbtG QD2 QgJ Qmy Q4e QaG Qge Qa2 QZ Qk2.
Lemma Yh9I {F}(h t:state 64 F)stmt ev r:Yjk(fun _=>false)(effect_function Yh8l 5)stmt=true ->mapped h ->YH ev ->YF h ev ->evaluate(stmt,h)=(r,t) ->YaX r ->spendable t ev<=spendable h ev.
Proof.
intros Kind M Fr Ev Run Flow.
set(Q:=fun x:state 64 F=>YF x ev/\spendable x ev<=spendable h ev).
assert(Same:forall x y,Yx y=Yx x ->Q x ->Q y).
{ intros x y E;unfold Q,YF,spendable,Ybw,Yl;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x);auto. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(Same x z E)).
refine(proj2(YCA _ h Q T _(Yqm _ _ Q T Yh8l _ M 5)M(fun _=>false)_ _ Kind h r t(reached_root _ _)(conj Ev(N.le_refl _))Run Flow)).
- intros site f args B Here x p ls rt rr z At(E&I)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(reached_child _ _ _ _ _ _ At(call_child site x f args p ls rt Here Enter))as Hit.
unfold Yh8l in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h Q f Ar T M site args Here x p ls rt rr z At(conj E I)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh8h ev _ h M Fr x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Fn)as ->.
exact(Same x z(YbNo(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+apply bool_decide_spec in Cost;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh8j _ h ev(strlit "extend_memory_cost2")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh8j _ h ev(strlit "stack_pop")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter QD2.YeW4)as ->.
exact(Same x z(YR8(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+apply bool_decide_spec in Mask;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh8j _ h ev(strlit "to_address_masked")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*destruct Enter as(vs&_&Lg&_);rewrite(proj1 Mx)in Lg.
change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
- intros;discriminate.
Qed.
Lemma Yh9J {F}(h t:state 64 F)f0 ev r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->YH ev ->YF h ev ->evaluate(Yh8k f0,h)=(r,t) ->YaX r ->spendable t ev<=spendable h ev.
Proof.
intros Kind;exact(Yh9I h t _ ev r(Yh8m f0 Kind)).
Qed.
End QbtZ.
Module Qbta.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qa5t QJ Qab.
Open Scope N_scope.
Import Qf2.
Import QT Qcf QlI Qa52 QjM.
Definition Yh9K f:=middle_calls f||YJw f.
Lemma Yh9L f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->prefix_gas(evm_free YeU)Yh9K(after_access(Ydu(Yh f0)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Lemma Yh9M f:Yh9K f=true ->f<>strlit "charge_gas" ->YeU f=true.
Proof.
intros N Diff;unfold Yh9K in N;apply Bool.orb_true_iff in N as[N|N].
- apply List.existsb_exists in N as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]];try contradiction;vm_compute;reflexivity.
- unfold YJw in N;apply Ync in N.
assert(C:List.forallb YeU YcOR=true)by(vm_compute;reflexivity).
exact(proj1(List.forallb_forall _ _)C f N).
Qed.
End Qbta.
Module Qbtb.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaq QaM Qa5t QJ Qab QN.
Open Scope N_scope.
Import Qaf QbtJ Qf2.
Section FaultPath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yj y=Yj x ->P x ->P y.
Context(root:prog 64)(start:state 64 F)(allow:mlstring->bool).
Hypothesis Normal:forall f,allow f=true ->Yh8q P root start f.
Hypothesis Fault:forall f,allow f=true ->forall site s args p ls rt t v,YJ site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(Exception evm_tag v),t) ->P t.
Local Opaque evaluate Yi.
Lemma Yh9N p:straight_gas allow p=true ->forall s t err,reached root start p s ->evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;cbn[straight_gas];try discriminate 1.
- intros _ s t err R E;rewrite evaluate_eqn in E;discriminate E.
- intros H s t err R E Ps;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run.
+injection E as -> ->;exact(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps).
+exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))E(Yh8r P Data root start allow Normal p1 A s u(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps)).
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
Qed.
Hypothesis Code:code start=Yi.
Lemma Yh9O(mark:prog 64->bool) (Stop:forall p,mark p=true ->evm_free YeU p=true)p:prefix_gas mark allow p=true ->forall s t err,reached root start p s ->evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;intros Q st t err Reach E Ps;cbn[prefix_gas]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[match type of Reach with reached _ _ ?q _=>exfalso;exact(YjH(q,st) (YN _ _ Code _ _ Reach) (Stop q Mark)_ _ E err eq_refl)end];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
refine(Data z _ _ _);[reflexivity|];exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail(Data st(set_var _ _ st)eq_refl Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:Left.
+injection E as -> ->;exact(Yh9N _ A _ _ _(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps).
+exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ Left))E(Yh8r P Data root start allow Normal p1 A st z(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps)).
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
End Qbtb.
Module Qbtc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtI QCm QbcG Qzk QbX9 Q9A Qbca QO0 QbtK QHf QbtF QbZ2 QSf QL7 QbYx Qyd Qas QO8 QZ QT Qb1 Qee Qaa Qap QaE QaV QdJ QaM QAB QQ Qa5t QJ Qab Qaj QlI QN Qa2 Qge Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qbf Qaf Qbta Qbtb QjM QtB Qcf Qf2 Q4e Qak Qe0.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yh9P h f0 ev rec err x u p:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yh8s s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->reached(Ydu(Yh f0))h p x ->evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas(evm_free YeU)Yh9K p=true ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w u/\spendable u ev<=spendable x ev/\ (forall o,Ynn o ev rec x ->Ynn o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R&C);split.
- intros L Input;exact(YJs x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YJr x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypn x0 z ev ->(Links ev x0/\Tables x0/\YmS s x0 ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x0 z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x0 z ev msg Saved(YTF x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(I:=fun y=>Live ev rec a y/\spendable y ev<=spendable x ev/\ (forall o,Ynn o ev rec x ->Ynn o ev rec y)).
assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z).
{ intros y z E Dom Byte(Ly&Y&V);split.
- exact(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After E Dom Byte Ly).
- split;[|intros o View;exact(YKh o y z ev rec E(V o View))].
unfold spendable,Ybw,Yl;rewrite(f_equal fst E:memory z=memory y);exact Y. }
refine(Yh9O I _ _ _ Yh9K _ _(proj1 M) (evm_free YeU) (fun _ A=>A)p Check x u err Visit Walk(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E;exact(Transfer y z(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros f Name site y args b ls rt z val Here At(Iy&Y&V)Enter Body.
unfold Yh9K in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
2:{ assert(Ar:Qbf.arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At(conj Iy(conj Y V))Enter Body Logic.I). }
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+pose proof Iy as(((_&Sx&_) &Px) &Bf&Ga).
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
split.
*split.
-- exact(YgRE s bs tx msg fence first ev rec a Fr Gap Cls(fun w=>Links ev w/\Tables w/\YmS s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(YwD _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*split.
2:{ intros o View;destruct(V o View)as((Bank&_) &Len).
split.
- split;[exact(Yli _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YwD _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(YffZ _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(Yh8h ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdIo _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz&Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Room&_);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybw,Yl;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_&Obs) &_) &Len).
split;[|exact(Yty y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YN _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbNo(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+exfalso;exact(YjH(b,set_locals ls(dec_clock y))Cy(YsZ y f args b ls rt Cy Enter(Yh9M f Name Other))_ _ Body val eq_refl).
Qed.
End Loss.
End Qbtc.
Module Qbtd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtH QbtI Q9A QO0 QbtL QbtM QbtK QbZ2 QSf QE5 Qas QT Qb1 Qee Qap QaG Qft QbD QaE QmL QaM QQ QJ Qab Qaj QlI QN Qge Qa52 Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QbtZ Qbtc Qbta QbsE QSe Qji Qf2 QBV Qfx QtB.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yh9Q start kb h op ev rec t err:let f0:=Yax op in let body:=Yh f0 in let pre:=Ydu body in(op=244 \/op=250) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yh8s s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->YdU s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->Ysx s t ev rec.
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Len Run.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Start:Ynn s ev rec h).
{ apply(YKh s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,Ynn s ev rec z ->spendable z ev<=spendable h ev ->Ysx s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yj h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y8u[]pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YDG _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yjk Yns(effect_function Yh8l 5)(Yh8k f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh8o _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(Yh9J h t f0 ev _ Kind Mh Fr E Early eq_refl).
- destruct(Ykq _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
pose proof(Yh8w s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
destruct(Yh9P s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec err v last _ Mh Fr Gap Stack Before After Writers Site Body(Yh9L f0 Kind)V)as(_&J&Keep).
destruct(Yh8v _ _ _ _ _ Init)as(y&Eval&Same).
change(Ysx s(Yj t)ev rec);rewrite Exit;apply(Final last).
+apply Keep;apply(YKh s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
exact(Yh8p h y s ev rec f0 Kind Mh Fr Gap Start Eval).
+transitivity(spendable v ev);[exact J|].
change(spendable(Yj v)ev<=spendable h ev);rewrite<-Same.
exact(Yh9J h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End Loss.
End Qbtd.
Module Qbte.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsD Q9A QO0 Qbt6 QbtO QbtK Qbdw QbtU QE5 Qas QT QU Qgp Qb1 Qan Qee Qap Qft QbD Qah QaE QmL QQ Qba Qai Qq8 QJ Qab QY QN QG Qge Qaz Qlk Qar.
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
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yh9R input ctxt s0 k sys lower h op t ret ev rec kb:let f0:=Yax op in let body:=Yh f0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (op=244 \/op=250) ->Yj h=Yj s ->evaluate(body,h)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YdU s ev -> (forall en mid gas,reached body h Ybn en ->Ymc en ->Ya en(strlit "gas")gas ->YaE en ev rec ->Yeu s en ev rec ->YdU en ev ->spendable en ev+w2n gas+2<=spendable s ev ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->YmV s mid ev rec) ->YmV s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len Launched.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(YgcY s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(Yh9A start s h t op ev rec ret Op M(reached_trans _ _ _ _ _ _ Sys Hit)Fr Gap Run _ Launched).
intros x Path.
assert(W:Yh8s s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec).
{ refine(Yh8t s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec Kind H Before After Arena Mx Fr Gap St Init Safe Pricing _).
intros site args y p ls rt v z.
exact(Yh8A input ctxt s0 k sys lower h f0 site args y p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Hit U P Time Sponge Order Gap). }
destruct(Yh8z s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec x Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Path)as(_&Fee&View).
split;[exact(View Len)|lia].
Qed.
End Loss.
End Qbte.
Module Qbtf.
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
Import QCI QRG QZ QT QU QaO Qam MessageFields QfR Qax Qly QN Qa1.
Import QmZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Lemma Yh9S {F} (s t:state 64 F)m parent gas bank ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->YapJ s gas bank ->evaluate(YaeB,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\ Yl t m 40=panSem.Word gas/\ Yl t m 48=panSem.Word bank.
Proof.
intros M P(Sc&G&B& (a&b&c&d&Quad) &tr&st&dis&Tr&St&Dis).
rewrite checked_message_program;intro E.
destruct(YapE YapA _ _ _ _ _ M Sc YapH E)as(v&Lv&Fv&T).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(Yc4 _ _ _ _ _ _ T)as(w&Put&T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw&Gas&Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(Yc4 _ _ _ _ _ _ T1)as(x&Put1&T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx&Bank&Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(Yc4 _ _ _ _ _ _ T2)as(y&Put2&T3).
pose proof(YapI x y m a b c d Mx Qx Put2)as Fy.
destruct(Ybr _ _ _ _ Put2)as(Ly&_).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
destruct(YapE YapB _ _ _ _ _ My Sy YapG T3)as(z&Lz&Fz&T4).
assert(L:locals z=locals s)by congruence.
destruct(YaeH z t m parent tr st dis ret)as(actual&Read& -> &Depth&Ft);try solve[unfold Ya;rewrite L;assumption];try exact T4.
split;[reflexivity|split].
- unfold Yl;rewrite Ft,Fz,Fy,Fx;[exact Gas|frame_offsets| | |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
- unfold Yl;rewrite Ft,Fz,Fy;[exact Bank| | |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.
Lemma Yh9T {F}(s t:state 64 F)fp sp gas bank ret:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->YapJ s gas bank ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\ Yl t m 40=panSem.Word gas/\ Yl t m 48=panSem.Word bank.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(Qly.YTk _ _ _ Read)as([parent] & ->).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(YapK alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
exists m;exact(Yh9S entry z m parent gas bank ret M P(YapL s u parent m gas bank Args)Fields).
Qed.
End Qbtf.
Module Qbtg.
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
Import Qbtf Qvh Qlt Qqz QZ QT QmC QJo QU Qaa QSd Qt9 QaM QcZ MessageFields Qax Qtj Qbr Qq8 QiX QJ Qab Qa5 QN Qlk Qbb Qer Qos.
Import QIw.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Lemma Yh9U {F}(s:state 64 F)vs ls rt gas:Ya s(strlit "gas")gas ->extra.OPT_MMAP(eval s)YapR=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock s))(strlit "gas")gas.
Proof.
intros Arg Args Look.
cbn[YapR List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem Yh9V {F}(s t:state 64 F)ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybn s Qt9.child_msg_site v/\ evaluate(Qt9.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCO(strlit "gas"::YgMF)s v/\globals v=globals s/\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YdDh;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate||reflexivity.
Qed.
Theorem Yh9W {F}(s t:state 64 F)ev rec tail empty forwarded:Ya s(strlit "gas")forwarded ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Ykn ev rec tail ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybn s launch_tail site/\ evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 40=panSem.Word forwarded/\(exists bank,Yl site m 48=panSem.Word bank) /\ Yj t=Yj last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymc s ->YiP site m) /\transfer_arguments s site m.
Proof.
intros Arg C Ev Empty Arena Geo Run.
destruct(Yh9V s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qt9.child_msg_site,Ybn in Bind,Here;rewrite YapS in Bind,Here.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YI3(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd3x(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YPx(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Gas:Ya v(strlit "gas")forwarded)by(unfold Ya;rewrite Slots by(now left);exact Arg).
pose proof(Yh9U v vs ls rt forwarded Gas Args Fn)as Input.
pose proof(proj1(proj2 Typed))as Value.
unfold Ya in Input,Value;rewrite Input in Value;injection Value as<-.
destruct(Yh9T(set_locals ls(dec_clock v))endc fp sp forwarded bank(ValWord m)Cv Sp Fp Order Typed Body)as(m' & [= <-] &Debit&Bank).
destruct(YTT(set_locals ls(dec_clock v))endc fp sp forwarded bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbH _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact Debit|split;[exists bank;exact Bank|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YgME v endc vs ls rt fp sp forwarded bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);unfold Ya;rewrite Slots by(unfold YgMF;cbn;auto);assumption. }
intro Q;change(YiP endc m);eapply YdDr;[exact Cv|exact(YdDq s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qbtg.
Module Qbth.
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
Import Qbtg QZ Qhw QT QmC QU Qgp Qb1 Qee Qaa Qap QaG Qbr Qq8 QiX QJ Qab Qadt Qa5 QN Qa2 Qge Qlk Qar Qa7 QIw.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Theorem Yh9X {F}(a s t:state 64 F)ev rec gas:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->YZ s ->YaE s ev rec ->Yeu a s ev rec ->YdU s ev ->Ya s(strlit "gas")gas ->spendable s ev+w2n gas+2<=spendable a ev ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists en fin ret m fp bank,reached Ybn s(Yh guestFn_start_child)en/\ evaluate(Yh guestFn_start_child,en)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 1) /\Yiz en YfL/\ YF en ev/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n rec/\ Yl en m 40=panSem.Word gas/\Yl en m 48=panSem.Word bank/\ (Ymc s ->YiP en m) /\ transfer_arguments s en m/\globals en=globals s|+ (strlit "scratch_ptr",ValWord m) /\ (forall a,w2n a<scratchStart ->memory en a=memory s a) /\ Yeu a en ev rec/\YdU en ev/\spendable en ev+w2n gas+2<=spendable a ev.
Proof.
intros C Fr Gap(hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&_) ((Ev&Cur& (empty&Em) &_) & (base&cap&top&_&_&Top&Bound&_) &_)Obs Len Arg Credit Run.
rewrite Sp in Top;injection Top as<-.
assert(Ar:child_arena s rec)by(exists fp,sp;auto).
assert(Geo:Ykn ev rec[])by(refine(conj Fr(conj Gap _));intros f I;contradiction).
destruct(Yh9W s t ev rec[]empty gas Arg C Ev Em Ar Geo Run)as(site&last&m&fp' &sp' &At&Launch&Cm&_&Sp' &Fp' &Fit&Room&G&Gas& (bank&Bank) &End&Keep&Quiet&Transfer).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
destruct(YdDv _ _ _ _ _ _(eq_trans(YlT _ _ _ _ At)C)Cm At Launch)as(en&fin&ret&Hit&Start&Exit&Same&Msg&Kind&Keys&_).
exists en,fin,ret,m,fp,bank.
pose proof(f_equal(@memory 64 F)Same:memory en=memory site)as W.
pose proof(f_equal(@globals 64 F)Same:globals en=globals site)as Gl.
assert(High:forall i,i=32 \/i=64 \/i=192 ->memory en(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i I;rewrite W;apply Keep;right;split.
- rewrite Yq by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia);lia.
- intros off In Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;intuition lia. }
refine(conj Hit(conj Start(conj(eq_trans End Exit)(conj Msg(conj Kind(conj Keys _)))))).
unfold YF;rewrite Gl,G,!FLOOKUP_UPDATE.
refine(conj Ev(conj Cur(conj eq_refl(conj Fp(conj Low(conj Fit(conj(N.le_trans _ _ _ Room Bound)_))))))).
split;[unfold Yl;rewrite W;exact Gas|split;[unfold Yl;rewrite W;exact Bank|]].
split.
- intros Q;change(YiP(Yj en)m);rewrite Same;exact(Quiet Q).
- split.
{ intros sender recipient A B;unfold Yl;rewrite W;exact(Transfer sender recipient A B). }
split;[reflexivity|].
split;[intros q Below;rewrite W;apply Keep;left;lia|].
split.
+intros q Link;rewrite W,Keep;[exact(Obs q Link)|].
right;destruct Link as([(i&Small& ->)|Hi] &_).
*split;[rewrite Yq by(pose proof(w2n_lt ev);lia);lia|].
intros off In Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616 in*;cbn in In;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
*split;[lia|];intros off In Eq;subst q;cbn in In;rewrite Yq in Hi by(pose proof(w2n_lt(ev+n2w off)%w);intuition lia);intuition lia.
+split;[apply(Yty s en ev Len);apply High;auto|].
unfold spendable,Ybw,Yl;rewrite !High by auto;exact Credit.
Qed.
End Qbth.
Module Qbti.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiZ QT Qaw Qav Qah Qai Qcc Qf7 QJ QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Definition Yh9Y(p:prog 64):=match p with|Dec k _ _(Seq(If _ _ _)_) =>bool_decide(k=strlit "csnap") |_=>false end.
Example child_observer:Yh9Y(Yh guestFn_start_child)=true.
Proof. reflexivity. Qed.
Example Yh9Z:forallb(YaD Yh9Y Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example child_init:forallb(YaD Yh9Y Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh9a input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_start_child)en ->lower<=clock en ->YZ en.
Proof.
intros D start U P R Time.
refine(Yld Yh9Y start en(Yh guestFn_start_child)lower Yh9Z child_init _ _ _ _ _ _(Yaa guestAst _ s0 D)U P child_observer R Time).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros;reflexivity.
- intros;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
Qed.
End Qbti.
