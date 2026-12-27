From Candidate Require Import ProofBatch0054 ProofBatch0053 ProofBatch0047 ProofBatch0042 ProofBatch0049 ProofBatch0004 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0043 ProofBatch0046 ProofBatch0006 ProofBatch0015 ProofBatch0005 ProofBatch0037 ProofBatch0036 ProofBatch0013 ProofBatch0024 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0022 ProofBatch0016 ProofBatch0051 ProofBatch0044 ProofBatch0055 ProofBatch0028 ProofBatch0007 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0003 ProofBatch0031 ProofBatch0011 ProofBatch0030 ProofBatch0025 ProofBatch0032 ProofBatch0033 ProofBatch0012 ProofBatch0019 ProofBatch0027 ProofBatch0045 ProofBatch0041 ProofBatch0020.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.

Module QqO.
Import Qas.
Import Qi6 QbT Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Lemma returning_ext_target {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(system_after_new,s)=(Some(panSem.Return ret),t) ->
exists target,has_word s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail system_after_new),s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & u & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(shaped_one arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import QvU.
Definition after_code_constructor {F}(sys codefin fin:state 64 F)(ret:v 64):Prop:=
exists ready last,reached (function_body guestFn_process_unchecked_system_transaction) sys system_ext_tail ready /\state_frame ready=state_frame codefin /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last.
Definition system_code_continuation {F}(sys result fin:state 64 F)(target:word 64)(ret:v 64):Prop:=
exists lookup codefin cv,reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_get_code) lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\after_code_constructor sys codefin fin ret /\
forall hp,heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a).
Theorem returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
exists mid mark after target tx log builder,evaluate(QcC.fresh_tx_call,sys)=(None,mid) /\
has_word sys(strlit "target")target /\state_frame mark=state_frame mid /\has_word mark(strlit "addr")target /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory after a=memory mid a) /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\reached (function_body guestFn_process_unchecked_system_transaction)sys(after_account_mark(function_body guestFn_get_account_optional))after /\exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(declaration_base _ _ _ D)as Bs0.
change(evaluate(Seq QcC.fresh_tx_call system_after_new,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(returning_sequence QcC.fresh_tx_call _ _ _ _ eq_refl Run)as(mid & Fresh & Tail).
assert(R:reached QG.entry_call start QcC.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(returning_fresh_table_group start sys mid lower bs pl rows n bo arr M Bs0 R U P Cut Fresh Base Bs Init)as(tx & log & builder & Ready).
assert(EndKey:w2n(block_key_address bs)+64<=w2n tx).
{ pose proof Init as(h & lo & b & buf & olds & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Ready as(stop & old & new & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(fresh_call_block_frame start sys mid lower M Bs0 R U P Cut Fresh)as(v & H & T & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;rewrite Ts in T;injection T as <-.
apply(proj2(proj2(Bounds (block_key_address bs)64 ltac:(right;right;right;left;left;left;split;reflexivity)))).
}
pose proof(mapped_preserved _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret (proj1 Mm) Tail)as(target & Key).
assert(KeyS:has_word sys(strlit "target")target).
{ destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names).
unfold has_word in Key|-*;rewrite Names in Key;exact Key. }
destruct(system_target_origin start sys target (proj1 M) At KeyS)as(g & Member & Actual).
destruct(system_static_target start sys g M Bs0 At Member)as(ptr & G & Lo & _);rewrite Actual in G;injection G as <-.
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At KeyS)as(owner & B & Hi);rewrite Bs in B;injection B as <-.
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail system_after_new),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached (function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs & pc & ls & rt & ev & ef & last & Args & Look & SiteEx & Call & Post & Running & Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(ext_return_code_memory _ _ _ _ target ev SiteEx (proj1 Mm) eq_refl Call)as(mark & after & result & value & lookup & codefin & cv & Addr & Frame & Mark & AfterAt & After & Site & Code & CodeKey & Ef & Credit & Slice & Memory & Carry).
assert(Done:after_code_constructor sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs1 & b1 & ls1 & rt1 & val1 & end1 & last1 & A1 & L1 & E1 & T1 & Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as <-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as <- <-;change(evaluate(system_ext_tail,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(system_ext_tail,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as <-;now rewrite Close.
}
assert(Cont:system_code_continuation sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
assert(Gm:active_block_transaction_tables mark bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame mark)bs pl rows n bo arr tx log builder);rewrite Frame;exact Ready).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite Frame;exact Mm).
destruct(mark_active_address mark after bs pl rows n bo arr tx log builder target Map Gm ltac:(unfold sourceBase in Lo;lia) ltac:(lia) Addr Mark)as(Result & Kept).
exists mid,mark,after,target,tx,log,builder;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact Result|]]]]]].
split;[|split;[exact EndKey|split;[unfold sourceBase in Lo;lia|split;[exact Hi|split;[exact AfterAt|exists result,value;auto]]]]].
intros b len a O Cell;rewrite(Kept b len a O Cell);change(memory(state_frame mark)a=memory mid a);rewrite Frame;reflexivity.
Qed.
End QqO.

Module QY3.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst.
Local Transparent guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqO QqB Qr4 Qb6 Qdh.
Import QWM Qi6.
Theorem returning_system_lookup_group_with_older_words input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
exists st last rv target tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\
(exists owner,heap_ptr_at sys owner /\ (112<=w2n owner ->block_prefix_frame sys st owner)) /\
exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]. }
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0049.QqB.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(Gs:active_block_transaction_tables second bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_address second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia) SecondAddr Second)as(Post & Keep).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.

assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:heap_ptr_at second hp).
{ change(heap_ptr_at(state_frame second)hp);now rewrite Entry. }
pose proof(two_marks_older_block_words start sys mid mark after second st target lower owner hp M
(declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap
U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
split;[exists owner;exact Old|exists result;exact(conj Final Cont)].
Qed.

Theorem returning_system_lookup_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
exists st last rv target tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init.
destruct(returning_system_lookup_group_with_older_words input ctxt s0 k sys fin lower bs pl rows n bo arr ret
D At U P Cut Run Base Bs Init)as(st & last & rv & target & tx & log & builder &
Site & Read & Enough & Addr & Order & Lo & Hi & Post & _ & Continuation).
exists st,last,rv,target,tx,log,builder;exact(conj Site(conj Read(conj Enough
(conj Addr(conj Order(conj Lo(conj Hi(conj Post Continuation)))))))).
Qed.
End QY3.

Module Qlp.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Theorem withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
apply(active_table_frame en last bs pl rows n bo arr tx log builder hp next G Hp H Align Span);try assumption;apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
Qed.
End Qlp.

Module Qx6.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qlp.
Theorem active_witness_return input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Run Time.
pose proof G as(hp & old & fresh & _ & _ & _ & _ & _ & Bs & _).
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo).
rewrite Bs in B;injection B as <-.
exact(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D (reached_trans _ _ _ _ _ _ Sys Site) Nib Nlo U P G Floor Run Time).
Qed.
End Qx6.

Module QYK.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Theorem active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(active_block_transaction_tables(state_frame last)bs pl rows n bo arr tx log builder);rewrite Eq;exact G.
- assert(MarkG:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(mark_active_block_read en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin & Kept).
assert(Gw:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(active_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(active_block_transaction_tables(state_frame last)bs pl rows n bo arr tx log builder);rewrite Exit;exact Gt.
Qed.
End QYK.

Module QsV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq Qax.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qit Qkr QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe9 QgY Qoi Qbh.
Import QN QJ QbH Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qnd QaP Ql4 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgg QuT Qn2.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe2 QrI Qbm QaV Qat.
Import panLang.
Definition code_lookup_entry(p:prog 64):=match p with DecCall _ _ f [Var Local h;Var Global g;_] _=>
bool_decide(f=strlit "memeq")&&bool_decide(h=strlit "code_hash")&&bool_decide(g=strlit "empty_code_hash")|_=>false end.
Example code_lookup_observer:forallb(excluded_entry code_lookup_entry writer_family)(functions guestAst)=true /\
forallb(excluded_entry code_lookup_entry init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_code_heap_alignment {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_get_code)s ->
heap_ptr_at s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(source_selected_heap code_lookup_entry (proj1 code_lookup_observer)(proj2 code_lookup_observer)
eq_refl eq_refl eq_refl start s (function_body guestFn_get_code) M Base eq_refl At)as(p & Ptr & _ & _ & Al).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exact Al.
Qed.
End QsV.

Module QZx.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqO QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Theorem returning_system_code_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
exists lookup codefin cv target tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables lookup bs pl rows n bo arr tx log builder /\after_code_constructor sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor.
destruct(returning_system_lookup_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)
as(st & last & rv & target & tx & log & builder & Site & Read & Enough & Addr & KeyEnd & Low & High & G & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End)as After.
assert(Gr:active_block_transaction_tables result bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt) Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1(path_mapped _ _ _ _ M At)) eq_refl CodeAt)). }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
split;[|exact Done].
apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound).
Qed.
End QZx.

Module QLt.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 QmV QmX QC0 Qbx.
Import Qcs QXm QaA Qhk QcU.
Fixpoint returning_tail_at(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with
|[]=>Some p
|d::more=>match d,p with
|seq_second,Seq a q=>if falls_through a then returning_tail_at more q else None
|binding_tail,DecCall _ _ _ _ q=>returning_tail_at more q
|_,_=>None end end.
Lemma follow_returning_tail {F} ds p goal(s t:state 64 F) ret:
returning_tail_at ds p=Some goal ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists en last,follows_route ds p s goal en /\evaluate(goal,en)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\clock t=clock last.
Proof.
revert p s t;induction ds as[|d ds IH];intros p s t Path Run.
- injection Path as <-;exists s,t;repeat split;auto.
- destruct d,p;cbn[returning_tail_at]in Path;try discriminate Path.
+ lazymatch type of Path with context[falls_through ?q]=>destruct(falls_through q)eqn:Fall;[|discriminate Path] end.
destruct(returning_sequence _ _ _ _ _ Fall Run)as(mid & Pre & Tail).
destruct(IH _ _ _ Path Tail)as(en & last & Route & E & Frame & Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Route]]|auto].
+ destruct(returning_binding_route _ _ _ _ _ _ _ _ Run)as(mid & done_ & Edge & Tail & ->).
destruct(IH _ _ _ Path Tail)as(en & last & Route & E & Frame & Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|exact(conj Edge Route)]|exact(conj E(conj Frame Time))].
Qed.
Example returning_system_constructor_path:returning_tail_at path_after_ext system_ext_tail=Some system_route.
Proof. reflexivity. Qed.
End QLt.

Module QGs.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 QmV QmX QC0 Qbx.
Import Qcs QXm QaA Qhk QcU.
Import QaW.
Fixpoint tail_key_check key depth(ds:list lexical_edge)(p:prog 64):bool:=match ds with
|[]=>true |d::rest=>match d,p with
|seq_second,Seq a q=>call_global_check key(preserves_key key depth)a && tail_key_check key depth rest q
|declaration_tail,Dec _ _ _ q=>true && tail_key_check key depth rest q
|binding_tail,DecCall _ _ f _ q=>preserves_key key depth f && tail_key_check key depth rest q
|_,_=>false end end.
Lemma tail_key_check_sound {F} key depth ds p(s:state 64 F) goal t:
code s=guest_table ->tail_key_check key depth ds p=true ->follows_route ds p s goal t ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
revert p s;induction ds as[|d ds IH];intros p s C Check Route;[destruct Route as[_ <-];reflexivity|].
destruct Route as(b & u & Below & Edge & Tail).
destruct d,p;cbn[tail_key_check]in Check;try discriminate Check;injection Below as <-;
apply Bool.andb_true_iff in Check as[First More];rewrite(IH _ u (child_code _ _ _ _ C Edge) More Tail).
- inversion Edge;subst;try reflexivity.
eapply(full_globals_sound key _ (preserves_key_sound key depth));eassumption.
- inversion Edge;reflexivity.
- inversion Edge;subst;try reflexivity.
lazymatch goal with En:QJ.entry_call s ?f _ ?body ?ls ?rt, R:evaluate(?body,_)=(Some(panSem.Return _),?z) |- _=>
destruct En as(vs & _ & Look & _);rewrite C in Look;
exact(preserves_key_sound key depth f First vs body ls rt Look (set_locals ls(dec_clock s)) z _ C R) end.
Qed.
Example system_constructor_keys:tail_key_check(strlit "bs") 6 path_after_ext system_ext_tail=true /\
tail_key_check(strlit "ts") 6 path_after_ext system_ext_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
End QGs.

Module QakF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q84 QcC QJ2 Qaau Qau QaD Qbx Ql6 Qdp Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdh Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabS Qhk QcU.
Import Qabb.
Import QqB Qadp Qb6.
Import Qfe QaZ Qs2 Qah Qqk.
Import QdP QhT.
Import QEk.

Import QagW Q3T Qbq QcI Qao.

Import QaiI QMp Qad4 QIE.
Import QaN QjB.
Import Qct6 Qm3 QaT.
Import QaiX Qoj Qbb Qahf QsU QAn QU9.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Definition ctor (env:bool):=if env then function_body guestFn_te_new else function_body guestFn_msg_new.
Lemma constructor_memory_prefix {F} env (s t:state 64 F) hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(ctor env,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Hp Hi Run.
destruct env.
- destruct(new_environment_heap_prefix s t ret C Run)as(base & Hb & _ & Keep).
unfold heap_ptr_at in Hb,Hp;rewrite Hp in Hb;injection Hb as <-;apply Keep;change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
- destruct(new_message_heap_prefix s t ret C Run)as(base & Hb & _ & Keep).
unfold heap_ptr_at in Hb,Hp;rewrite Hp in Hb;injection Hb as <-;apply Keep;change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
Qed.
Lemma message_memory_through_fields {F}(sys ready wrapper:state 64 F) hp:
mapped ready ->heap_ptr_at ready hp ->w2n hp<=w2n heap_limit ->
reached sysbody sys system_constructor ready ->follows_route system_to_message system_constructor ready system_route wrapper ->
exists warm,reached sysbody sys system_address_table_binding warm /\
follows_route after_message_fields system_address_table_binding warm system_route wrapper /\
(exists msg,has_word warm(strlit "m")msg /\w2n hp<=w2n msg /\w2n msg<=w2n heap_limit /\allocated_through(w2n msg)(globals warm)) /\
forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path.
change(follows_route(binding_tail::QMp.system_field_steps)system_constructor ready system_route wrapper)in Path.
destruct Path as(q & en & [= <-] & Edge & Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ ready en system_constructor_route (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>pose proof(message_allocation_fits s z hp ret (proj1 M) Hp Hi Run)as FitMsg;destruct(new_ordinary_message s z ret (proj1 M) Run)as(base & Old & -> & EndHp & _)end.
change(heap_ptr_at ready base)in Old;unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in * end.
assert(K:has_word en(strlit "m")hp)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run M)).
destruct(record_store_prefix_sound _ _ _ _ _ system_message_store_check en wrapper hp after_message_fields system_route Me K ltac:(change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia) Rest)
as(warm & Site & Tail & Loc & Glob & _ & Keep).
exists warm;split;[exact(reached_trans _ _ _ _ _ _ Entry Site)|split;[exact Tail|split]].
{ exists hp;split;[unfold has_word;rewrite Loc;exact K|split;[lia|split;[exact Hi|]]].
rewrite Glob;change(allocated_through(w2n hp)(globals z)).
exists(heap_next hp(n2w 176));split;[exact EndHp|change(w2n hp+176<=w2n(heap_next hp(n2w 176))<=w2n heap_limit)in FitMsg;lia]. }
intros a Fit;rewrite Keep by lia;exact(constructor_memory_prefix false (set_locals ls(dec_clock ready)) z hp _ (proj1 M) Hp Hi Run a Fit).
Qed.

Lemma environment_memory_to_address_table {F}(sys ready wrapper:state 64 F) hp:
mapped ready ->heap_ptr_at ready hp ->w2n hp<=w2n heap_limit ->
reached sysbody sys system_ext_tail ready ->follows_route path_after_ext system_ext_tail ready system_route wrapper ->
exists warm,reached sysbody sys system_address_table_binding warm /\
follows_route after_message_fields system_address_table_binding warm system_route wrapper /\
(exists msg,has_word warm(strlit "m")msg /\w2n hp<=w2n msg /\w2n msg<=w2n heap_limit /\allocated_through(w2n msg)(globals warm)) /\
forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path;change(follows_route(binding_tail::after_environment_route)system_environment_bind ready system_route wrapper)in Path.
destruct Path as(q & env & [= <-] & Edge & Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ ready env environment_route_to_output (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(new_transaction_environment s z ret (proj1 M) Run)as(base & Old & -> & Next & _);
pose proof(environment_allocation_fits s z hp _ (proj1 M) Hp Hi Run)as Bounds end.
change(heap_ptr_at ready base)in Old;unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in * end.
assert(K:has_word en(strlit "te")hp)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run M)).
destruct(record_store_prefix_sound _ _ _ _ _ system_environment_store_check en wrapper hp system_to_message system_route Me K ltac:(change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia) Rest)
as(msg & Site & Tail & _ & Globals & _ & Keep).
assert(Heap:heap_ptr_at msg(heap_next hp(n2w 200)))by(unfold heap_ptr_at;rewrite Globals;exact Next).
destruct(message_memory_through_fields sys msg wrapper _ (path_mapped _ _ _ _ Me Site) Heap (proj2 Bounds) (reached_trans _ _ _ _ _ _ Entry Site) Tail)
as(warm & WarmAt & Final & (m & Msg & Gap & HiMsg & Credit) & FinalKeep).
exists warm;split;[exact WarmAt|split;[exact Final|split]].
{ exists m;split;[exact Msg|split;[lia|auto]]. }
intros a Fit;rewrite FinalKeep by lia;rewrite Keep by lia;exact(constructor_memory_prefix true (set_locals ls(dec_clock ready)) z hp _ (proj1 M) Hp Hi Run a Fit).
Qed.
End QakF.

Module QJV.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q84 QcC QJ2 Qaau Qau QaD Qbx Ql6 Qdp Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdh Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabS Qhk QcU.
Import Qabb.
Import QqB Qadp Qb6.
Import Qfe QaZ Qs2 Qqk.
Import QdP QhT.
Import QEk.

Import Qahf QagW Q3T Qbq QcI Qao.

Import QaiI QMp Qad4 QIE QsU.

Import Qgd Qw0 QaN Qaah Qly Qah QafU QaC QaiW QNo QaM Qbm.
Import Qh8 QjB.
Import QaiX QaI.
Import Qake Qoj QAn QU9.
Import QakF.
Section MemoryWarm.
Context {F:Type}(msg limit:word 64)(orig:state 64 F).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_through(w2n msg)(globals s) /\(forall a,w2n a+8<=w2n limit ->memory s a=memory orig a).
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s system_route last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:fixed_offset(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _);
apply(More u last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ E M)|split;[unfold has_word;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
intros a Below;rewrite <-(R a Below);exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia) E)) end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)system_route_mark(DecCall bind sh(strlit "htab_new")args tail)system_route ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u Unique (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
apply(More (set_var bind ret(set_locals(locals s)z)) last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+ eapply(table_run_floor (set_locals ls(dec_clock s)) z (function_body guestFn_htab_new) (Some(panSem.Return ret)) _ ltac:(vm_compute;reflexivity) M Hp Run);eauto.
+ destruct Hp as(hp & P & Floor & Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
intros a Below;rewrite <-(R a Below);exact(fresh_table_keeps_cell (set_locals ls(dec_clock s)) z hp _ a M P Hi ltac:(lia) Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame after_message_fields system_address_table_binding.
Proof.
change(warm_route_frame [binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip system_route)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row (q & u & [= <-] & Edge & _ & <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <-;exact Row end.
Qed.
End MemoryWarm.

Theorem environment_memory_at_wrapper {F}(sys ready wrapper:state 64 F) hp:
mapped sys ->mapped ready ->heap_ptr_at ready hp ->w2n hp<=w2n heap_limit ->
reached (function_body guestFn_process_unchecked_system_transaction) sys system_ext_tail ready ->
follows_route path_after_ext system_ext_tail ready system_route wrapper ->
exists msg,has_word wrapper(strlit "m")msg /\w2n hp<=w2n msg /\allocated_through(w2n msg)(globals wrapper) /\(forall a,w2n a+8<=w2n hp ->memory wrapper a=memory ready a).
Proof.
intros Msys M Hp Hi At Path.
destruct(environment_memory_to_address_table sys ready wrapper hp M Hp Hi At Path)as(warm & Warm & Tail & (msg & Msg & Low & Limit & Credit) & Keep).
assert(W:warm_inputs msg hp ready warm)by(exact(conj(path_mapped _ _ _ _ Msys Warm)(conj Msg(conj Credit Keep)))).
destruct(warm_to_wrapper msg hp ready ltac:(change(w2n msg+176<=18446744073709551616);change(w2n msg<=2952790016)in Limit;lia) ltac:(lia) warm wrapper W Tail)as(_ & Name & Floor & End).
exists msg;auto.
Qed.
End QJV.

Module QKY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq Qax.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qit Qkr QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe9 QgY Qoi Qbh.
Import QN QJ QbH Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qnd QaP Ql4 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgg QuT Qn2.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe2 QrI Qbm QaV Qat.
Import panLang.
Import QcI QcU.
Example system_wrapper_heap_observer:forallb(excluded_entry system_route_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry system_route_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem system_wrapper_heap_alignment {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_route s ->heap_ptr_at s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(source_selected_heap system_route_mark (proj1 system_wrapper_heap_observer)(proj2 system_wrapper_heap_observer)
eq_refl eq_refl eq_refl start s system_route M Base eq_refl At)as(p & Ptr & _ & _ & Al).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exact Al.
Qed.
End QKY.

Module Qxp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 QhX Qda.
Import QaI Qad Qbbx Qlq QaT QaC Qdj Qae.
Local Opaque evaluate guest_table.
Import QEk QdP QdA Qe4 Qg5 Qe7 QcF Qfq QaD Qb9 QsU QaJ Qi2 QcE Qah QZ QcO Qi8 QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\ret=ValWord m /\
(w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "te")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(cleared_range st z m 200 _ eq_refl eq_refl ltac:(reflexivity) Room Clear) as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.

Import QafU.
Local Definition ctor (env:bool):=(if env then function_body guestFn_te_new else function_body guestFn_msg_new).
End Qxp.

Module QSR.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Import QeN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc QT3.
Import QBq QTL.
Import Qh7 QfX QhM.
Import QVe QCz QUY.
Import QW8.
Import Qsk QW9.
Import QYI QD7 QTM QjW QRB QRt.
Import alignment.
Import Qju Q38 QkE Qjj Qadm QUF Qaat QTt Qab4 QXR QB4 Q1P QWy.
Import Qe7 QwD QT3 QiU Qa8 Qh9.
Import QbUs Qc0.
Lemma storage_key_result {F} (s t:state 64 F) buf ret :
code s=guest_table -> FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) -> w2n buf+52<=dimword 64 ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
ret=ValWord buf.
Proof.
intros C Buf Fit E.
pose proof (globals_check_sound _ copy_globals_env (function_body guestFn_sk_make) eq_refl s t _ C E) as G.
change (evaluate(Seq storage_key_copy1 (Seq storage_key_copy2 storage_key_return),s)=(Some(panSem.Return ret),t)) in E.
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit storage_key_copy1 eq_refl) E) as (u & One & Tail).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit storage_key_copy2 eq_refl) Tail) as (v & Two & End).
assert (Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ One) C).
assert (Gu:globals u=globals s) by exact (globals_check_sound _ copy_globals_env storage_key_copy1 eq_refl _ _ _ C One).
assert(Gv:globals v=globals u) by exact(globals_check_sound _ copy_globals_env storage_key_copy2 eq_refl _ _ _ Cu Two).
unfold storage_key_return in End;rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Gv,Gu,Buf in End;destruct(_<=?_) in End;[injection End as <- _;reflexivity|discriminate End].
Qed.
End QSR.

Module QVT.
Import Qas.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import QfB Qaz.
Import alignment.
Lemma mark_active_code_key {F}(s t:state 64 F) bs pl rows n bo arr tx log builder:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(active_tx_set en fin bs pl rows n bo arr tx log builder row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia) Covered Body)as(Done & Words).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End QVT.

Module Qvy.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOO QEk Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFp Qi9 Qa8.
Import QXa QIR.
Import Qxp Qqg.
Import QSR.
Import Qfy QfB QVT QbJ Qaz.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp & old & fresh & Ptr & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(active_table_frame s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import QdA Qam Qbd.
Theorem active_code_return_with_older_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->active_block_transaction_tables t bs pl rows n bo arr tx log builder /\ QdA.older_words s t bs.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- split;[exact(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)|].
intros addr _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & KeepMark).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
split.
+ apply(active_same_data mid t bs pl rows n bo arr tx log builder Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
+ intros addr Low Bound.
rewrite Mem,(KeepMark(n2w 88)(w2n bs+80-88)addr).
* change(memory z addr=memory s addr).
rewrite Around by(left;lia);change(memory en addr=memory s addr).
now rewrite(f_equal fst Before:memory en=memory s).
* left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
* unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem active_code_return {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros buf M G Buf Lo Floor Run.
exact(proj1(active_code_return_with_older_words s t bs pl rows n bo arr tx log builder ret M G Buf Lo Floor Run)).
Qed.
End Qvy.

Module Q86.
Import Qaw Qxc Qbk.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx QqO QLt QGs QJV QKY Qvy Qcd QcU QcI.
Import Qa7.
Theorem returning_system_wrapper_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper last msg tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_code_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor)
as(lookup & codefin & cv & target & tx & log & builder & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(active_code_return lookup codefin bs pl rows n bo arr tx log builder cv (path_mapped _ _ _ _ Ms CodeAt) Group Buf Lo End Code)as Fin.
assert(Gr:active_block_transaction_tables ready bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.
pose proof(reached_return_time _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

exists wrapper,last,msg,tx,log,builder;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj (conj Lo End) Floor)|].
split;[exact(frame_block_tables ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(install_message_tables ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Q86.

Module QadU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qh1 QcI Qgb Qem.
Local Opaque route_site evaluate guestAst guest_table.
Import Qqd.
Lemma output_prefix_memory {F}(s t:state 64 F)q msg:
code s=guest_table ->allocated_region s msg ->follows_route out_path route_body s q t ->
forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a.
Proof.
intros C (hp & fp & sp & P & O & End) H cell Below;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;cbn[set_var set_locals memory];rewrite Clean.
+ cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+ left;lia.
Qed.
End QadU.

Module Qajd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgZ Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSw QnC QaM.
Import QSF Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwJ QbL Qcs.
Import QEt Qa0 Qnt.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import QIt Qahe QagV Qae.
Import Qada QaG Qf1 QG QGp QbS Qak Qgd QfE.
Import SourceSemantics Parameters.
Import alignment.
Import Qcv Qac Qaf Qad Qoi Qav QaG.
Import ffi.
Import Qfe QaZ QcU QhT Qqd Qh1 Qk7 QcI QiQ.
Import QZ QzO QadU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgZ Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSw QnC QaM.
Import QSF Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QT.
Local Lemma ordinary_route_frame {F} (s t:state 64 F) rv msg :
has_word s(strlit "msg")msg ->
code s=guest_table ->eval s route_guard=Some(ValWord(n2w 0)) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->
exists entry mid out frame,has_word s(strlit "out")out /\reached route_site s process_body entry /\
evaluate(process_body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
state_frame entry=state_frame s /\has_word entry(strlit "msg")msg.
Proof.
intros Msg C Guard E;rewrite(proj2 wrapper_route) in E.
set(sel:=If route_guard create_branch process_call).
assert(Route:evaluate(sel,s)=evaluate(process_call,s)) by (unfold sel;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(process_call,s)) as [[r|] u] eqn:Call.
{ injection E as -> ->;exfalso;exact(Qcs.falls_through_sound process_call eq_refl _ _ _ Call). }
destruct(assignment_call _ _ _ _ _ Call) as (vs & p & ls & rt & ret & mid & Args & Look & Exec & ->).
assert(D:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(process_body,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look) as ->.
assert(Clock:clock s<>0) by (intro Z;unfold process_call in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s)) in *;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid)) in *.
destruct(result_pointers post t rv E) as (out & frame & Out & Frame).
assert(Ret:ret=ValWord frame) by (unfold post,has_word in Frame;cbn [set_var set_locals locals] in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached route_site s process_body entry).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ process_body ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
split;[reflexivity|].
cbn [extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;unfold entry;rewrite <-Ls;reflexivity|discriminate Look].
Qed.
Import Qax Qab Qpd QNo QaJ Qbw Qaju QaD QcF.


Import QT5 Qbz Qn3 QmE QbN Qai QaP Qav.
Import QFk QH7 Qk3.
End Qajd.

Module Q2h.
Import Qbk.
Import Qk3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgZ Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSw QnC QaM.
Import QSF Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwJ QbL Qcs.
Import QEt Qa0 Qnt.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import QIt Qahe QagV Qae.
Import Qada QaG Qf1 QG QGp QbS Qak Qgd QfE.
Import SourceSemantics Parameters.
Import alignment.
Import Qcv Qac Qaf Qad Qoi Qav QaG.
Import ffi.
Import Qfe QaZ QcU QhT Qqd Qh1 Qk7 QcI QiQ.
Import QZ QzO QadU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgZ Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSw QnC QaM.
Import QSF Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QT.
Import Qfy QbJ QGs.
Example wrapper_allocation_keys:tail_key_check(strlit "bs") 5 out_path route_body=true /\tail_key_check(strlit "ts") 5 out_path route_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qajd Qpd Qab Qax.
Lemma active_wrapper_process {F}(s t:state 64 F)msg ptr te bs pl rows n bo arr tx log builder out:
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
empty_message s msg te ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord out)),t) ->
exists en mid frame,reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\empty_message en msg te /\active_block_transaction_tables en bs pl rows n bo arr tx log builder /\exists hp stop,table_heap_frame s en hp stop.
Proof.
intros M Msg Region Cell Bound Empty G Run;pose proof(proj1 M)as C.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)as(route & last & Path & Visit & _ & R).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route) in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & base & Out & Fit).
destruct(Qajd.ordinary_route_frame route last _ msg Arg (path_code _ _ C _ _ Visit) (system_guard_on_return route last msg ptr _ Arg Read Bound R) R)
as(en & mid & base' & frame & Out' & Sub & Call & Frame & In).
pose proof(reached_trans _ _ _ _ _ _ Visit Sub)as RR.
destruct Region as(hp & fp & sp & P & O & End).
pose proof G as(h & old & fresh & H & Al & Hi & _);pose proof(proj1 P)as Hp;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(output_prefix_heap s route route_site hp fp sp C P O Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next hp(n2w 96))in *.
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(Gr:table_heap_frame s route hp stop).
{ constructor;[exact(proj1 P)|exact(proj1 Ptrs)|..].
- destruct Order as(_ & _ & _ & _ & _ & Aln & _);exact Aln.
- change(w2n hp<=w2n stop<=scratchStart);destruct Order as(_ & HiStop & _);lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ C (proj1 wrapper_allocation_keys) Steps).
- exact(tail_key_check_sound _ _ _ _ _ _ _ C (proj2 wrapper_allocation_keys) Steps).
- now rewrite(proj2 Mr),(proj2 M).
- clear -Visit;induction Visit;[reflexivity|];rewrite <-IHVisit;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- exact Keep. }
exists en,mid,frame;split;[exact RR|split;[exact Call|split;[exact In|]]].
split.
- destruct Empty as(Sz & Gap & Link & Zero);split;[exact Sz|split;[exact Gap|]].
assert(W:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a B;change(memory(state_frame en)a=memory s a);rewrite Frame;exact(Keep a B)).
split;unfold gas_cell in *;rewrite W;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- assert(Ge:table_heap_frame s en hp stop)by(exact(table_heap_frame_exit s route en hp stop Frame Gr)).
split;[exact(frame_block_tables s en bs pl rows n bo arr tx log builder hp stop G Ge)|exists hp,stop;exact Ge].
Qed.
End Q2h.

Module Qr6.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG Qbm QjK QbN Qwn Q8N QSp QiQ QY QwE.
Import QbFD Qbz Qd9 Qbh QaM Qao.
Import Parameters.
Import QN QQ QU QJ Qaf Qan Qcx Qcl QcK Qjr Qay Qnq Qgg Qdx Qeo Qd9 Qbh Qc8 QcL Qtr Qwn Qxb QwE QjK QbN Qai QG QY Qab.
Import QbUr Qbz Q8N QiQ QaM.
Import QbFD QctM QaNd.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qac QcU QSP Qbn QZ.
Import extra.
Example actual_system_out_bind:system_out_bind=system_route /\system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail.
Proof. split;reflexivity. Qed.
End Qr6.

Module QakG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdc.
Import QcN QsP QhN QcT QdZ QaV QdU Qbm QaA.
Import QrZ Qrv QmX Qns Qnq Qew Qbr QkS.
Local Opaque functions keeps_key Qah.entry_ok after_fork_routine forallb.
Import QJa Qcb QhY Qhe.
Import Qaz.
Import QC0 QLs Qoj QcN.
Import Qajc Qbq Qhk QcI QcU QhT QkS.
Import Qai.
Theorem initialized_recipient_before_block input ctxt s0 k call msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start system_route call ->has_word call(strlit "m")msg ->lower<=clock call ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists target bs,gas_cell call msg 24=panSem.Word target /\FLOOKUP(globals call)(strlit "bs")=Some(ValWord bs) /\w2n target+24<=w2n bs.
Proof.
intros D start Site Msg Cut U P.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reached_system_first_read_target start call (proj1 M) Site)as(sys & mid & ex & ef & target & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
destruct(initialized_system_target_before_block input ctxt s0 k sys target D Root Target)as(bs & B & Old).
destruct(system_message_recipient start call msg lower M (declaration_base _ _ _ D) Site U P Cut Msg)as(p & Name & _ & _ & Cell & _).
assert(T:has_word call(strlit "target")target)by(unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (path_code _ _ (proj1 M) _ _ Root) Route);exact Target).
unfold has_word in Name,T;rewrite T in Name;injection Name as <-.
exists target,bs;split;[exact Cell|split;[|exact Old]].
rewrite(proj2(reached_keeps_key _ _ (proj1 QkS.block_pointer_after_init) _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key(strlit "bs")after_init_name (function_body guestFn_process_unchecked_system_transaction)=true) (route_reaches _ _ _ _ _ Route)));exact B.
Qed.
End QakG.

Module Qxk.
Import Qaw Qbk.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx QqO QLt QGs QJV QKY Qvy Qcd QcU QcI.
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Definition system_recipient_inputs {F}(s:state 64 F)(msg bs:word 64):=
exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell s msg 24=Word ptr /\gas_cell s msg 32=Word ptr /\
gas_cell s msg 104=Word ptr /\gas_cell s msg 136=Word(n2w 0) /\forall j,7<=j<=10 ->gas_cell s msg (8*j)=Word(n2w 0).
Lemma system_recipient_dispatch_inputs {F}(s:state 64 F)msg bs:system_recipient_inputs s msg bs ->system_dispatch_inputs s msg.
Proof. intros(ptr & L & _ & V & R & _ & _ & Z);split;[exists ptr;auto|exact Z]. Qed.
Lemma system_recipient_inputs_frame {F}(s t:state 64 F)msg bs hp stop:
system_recipient_inputs s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->system_recipient_inputs t msg bs.
Proof.
intros(ptr & L & End & V & R & Code & Flag & Z)[_ _ _ _ _ _ _ _ Keep] Fit.
exists ptr;split;[exact L|split;[exact End|]];unfold gas_cell in *.
assert(K:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Small;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite K by lia;exact V|split;[rewrite K by lia;exact R|split;[rewrite K by lia;exact Code|split;[rewrite K by lia;exact Flag|intros j J;rewrite K by lia;exact(Z j J)]]]].
Qed.
Lemma message_before_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp.
Proof.
intros(h & old & fresh & warm & H & _ & _ & _ & _ & _ & Top & Limit & _) [P _ _ _ _ _ _ _ _].
unfold heap_ptr_at in H;rewrite P in H;injection H as <-;lia.
Qed.
Theorem initialized_system_recipient_inputs input ctxt s0 k wrapper msg lower bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start system_route wrapper ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock wrapper ->has_word wrapper(strlit "m")msg ->
FLOOKUP(globals wrapper)(strlit "bs")=Some(ValWord bs) ->system_recipient_inputs wrapper msg bs.
Proof.
intros D start At U P Time Msg Bs;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(system_message_recipient start wrapper msg lower M (declaration_base _ _ _ D) At U P Time Msg)as(ptr & Target & L & _ & V & Rec).
destruct(initialized_recipient_before_block input ctxt s0 k wrapper msg lower D At Msg Time U P)as(v & base & Q & B & End).
rewrite V in Q;injection Q as <-;rewrite Bs in B;injection B as <-.
exists ptr;split;[exact L|split;[exact End|split;[exact V|split;[exact Rec|split;[exact(constructed_system_code_address start wrapper msg ptr lower M (declaration_base _ _ _ D) At U P Time Msg Target)|split;[exact(reached_system_transfer_flag input ctxt s0 k wrapper msg lower D At U P Time Msg)|]]]]]].
intros j J;exact(reached_system_value_word input ctxt s0 k wrapper msg lower j J D At U P Time Msg).
Qed.
End Qxk.

Module Qad5.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbd.
Theorem initialized_beacon_block_instances input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b first bo arr pl rows n bs,reached QG.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
journal_output_state first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\w2n bs+80<=w2n(block_key_address bs) /\prepared_block_tables first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & At & Frame & Which & J & W & KeyEnd & Low & Group & Builder).
pose proof(initialized_system_key_address input ctxt s0 k first _ first D (reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
exists b,first,bo,arr,pl,rows,n,bs;exact(conj Visit(conj At(conj Frame(conj Which(conj J(conj W(conj (proj1(proj2 Group))(prepare_block_instances b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)))))))).
Qed.
End Qad5.

Module Qbdo.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaL QaB Qat Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QN QT Qm2 Qp8.
Lemma error_after_clean_bind {F} root (start s t:state 64 F) key sh f args q ret:
code s=guest_table ->@callee_avoids F f ->reached root start (DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q (set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last.
Proof.
intros Cs Safe R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as Tag Val _;subst;rewrite Cs in L;exact(False_rect _ (Safe _ _ _ _ L (set_locals ls(dec_clock s)) z _ Cs Call)). }
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|split;[exact L|split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|split;[exact Call|split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]]]]]].
Qed.
End Qbdo.

Module Qh0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaL QaB Qat Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QN QT Qm2 Qp8.
Import Qbdo Qfx QaT Qaf.
Definition preparation_outcome (raised:bool)(v:panSem.v 64):option(result 64):=Some(if raised then Exception(strlit "EvmErr")v else panSem.Return v).
Lemma finished_bind_to_frame {F} raised root (start s t:state 64 F) key sh f args q ret:
code s=guest_table ->@callee_avoids F f ->reached root start (DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(preparation_outcome raised ret,t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q (set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(preparation_outcome raised ret,last) /\state_frame t=state_frame last.
Proof. intros C Safe;destruct raised;[apply error_after_clean_bind;assumption|apply binding_returns_to_frame]. Qed.
Lemma finished_decl {F} raised name sh e p (s t:state 64 F) value :
evaluate(Dec name sh e p,s)=(preparation_outcome raised value,t) ->
exists v u,eval s e=Some v /\ evaluate(p,set_var name v s)=(preparation_outcome raised value,u) /\
t=set_locals (res_var (locals u) (name,FLOOKUP (locals s) name)) u.
Proof.
destruct raised;[|apply returned_decl]. cbn[preparation_outcome];rewrite evaluate_eqn;cbn [evaluate_body]. destruct (eval s e) as [v|];[|discriminate];
destruct (bool_decide _);[|discriminate]. destruct (evaluate(p,_)) as [r u] eqn:B;
intros [= -> <-];exists v,u;auto.
Qed.
Lemma returned_past_zero_finished {F} raised(s t:state 64 F)g arm q ret:
(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->
evaluate(Seq(If g arm Skip)q,s)=(preparation_outcome raised ret,t) ->evaluate(q,s)=(preparation_outcome raised ret,t).
Proof.
all:destruct raised;cbn[preparation_outcome];intros Zero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run;specialize(Zero w eq_refl);subst w.
all:change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;rewrite(evaluate_eqn Skip)in Run;exact Run.
Qed.
Lemma returning_zero_guard_reached_finished {F} raised root(start s t:state 64 F)g arm q ret:
reached root start (Seq(If g arm Skip)q)s ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->
evaluate(Seq(If g arm Skip)q,s)=(preparation_outcome raised ret,t) ->reached root start q s.
Proof.
all:destruct raised;cbn[preparation_outcome];intros At Zero Run;apply(reached_child _ _ _ _ _ _ At);apply seq_right_run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run.
all:specialize(Zero w eq_refl);subst;reflexivity.
Qed.
End Qh0.

Module QaDK.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH.
Import QmH QhP QaK.
Import QJJ Qc9 QaLR.

Import Qh0 Qfx Qs6 QYk.
Definition dispatch_discard:prog 64:=Call(Some(None,None))(strlit "prepare_dispatch")[].
Definition depth_exit:prog 64:=Seq Skip(panLang.Return(Const(n2w 0))).
Lemma skip_before_eval {F}(s:state 64 F)q:evaluate(Seq Skip q,s)=evaluate(q,s).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn Skip);reflexivity. Qed.
Lemma depth_exit_eval {F}(s:state 64 F):evaluate(depth_exit,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof. unfold depth_exit;rewrite skip_before_eval,evaluate_eqn;reflexivity. Qed.
Lemma finished_dispatch_discard {F} raised (s t:state 64 F)rv:
code s=guest_table ->evaluate(Seq dispatch_discard depth_exit,s)=(preparation_outcome raised rv,t) ->
exists en fin v,reached (Seq dispatch_discard depth_exit)s dispatch_body en /\state_frame en=state_frame s /\
evaluate(dispatch_body,en)=(preparation_outcome raised v,fin) /\state_frame t=state_frame fin.
Proof.
intros C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
unfold dispatch_discard in Run;rewrite(evaluate_eqn(Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(L:lookup_code(code s)(strlit "prepare_dispatch")([]:list(panSem.v 64))=Some(dispatch_body,(FEMPTY,One))).
{ unfold lookup_code;rewrite C,Fn;cbn[list.LENGTH list.ZIP List.map fst snd].
assert(Distinct:list.LIST_REL(fun(arg:varname*shape)(v:panSem.v 64)=>snd arg=shape_of v)[][])by constructor.
now rewrite((proj2(bool_decide_spec _))Distinct). }
rewrite L in Run.
destruct(clock s=?0)eqn:Tick;[destruct raised;discriminate Run|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s)).
assert(At:reached(Seq dispatch_discard depth_exit)s dispatch_body en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|];unfold dispatch_discard;apply called_run with(rt:=One);exists [];split;[reflexivity|split;[exact L|exact Tick]]. }
lazymatch type of Run with context[evaluate(dispatch_body,?st)]=>change st with en in Run end.
destruct(evaluate(dispatch_body,en))as[[r|]fin]eqn:R;[destruct r|];try (destruct raised;discriminate Run).
all:try match type of Run with context[negb ?test]=>destruct(negb test)eqn:Check;[destruct raised;discriminate Run|]end.
all:try rewrite depth_exit_eval in Run.
all:destruct raised;cbn[preparation_outcome]in Run;try discriminate Run;injection Run as Eq End;subst;do 3 eexists;split;[exact At|split;[reflexivity|split;[exact R|reflexivity]]].
Qed.
End QaDK.

Module Qajx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaL Qcv QUX QN QT Qd3 QaS QQ QoP Qeq Qc7 Qag QG Qaf Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Lemma prepare_catch_handler {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(catch_prepare,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,state_frame en=state_frame s /\ reached catch_prepare s depth_prepare en /\
evaluate(depth_prepare,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
state_frame handler=state_frame failed /\ reached catch_prepare s prep_handler handler /\
evaluate(prep_handler,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold catch_prepare in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]depth_prepare ls rt)by(exists [];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(depth_prepare,en))as[[res|] failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]].
Qed.

Import QhE QaG QbH Qbo QgC QaW QY Qaa.
End Qajx.

Module QPJ.
Import Qaa QaO QaF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaL Qcv QUX QN QT Qd3 QaS QQ QoP Qeq Qc7 Qag QG Qaf Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaDK Qh0 Qd3 QeC Qajx.
Definition child_prepare_exit {F} (raised:bool) (s finish t:state 64 F)(ret:panSem.v 64):Prop:=
if raised then exists h last,reached process_child_tail s prep_handler h /\state_frame h=state_frame finish /\evaluate(prep_handler,h)=(Some(panSem.Return ret),last) /\memory t=memory last
else exists post,reached process_child_tail s prepared post /\memory_globals post=memory_globals finish /\evaluate(prepared,post)=(Some(panSem.Return ret),t).
End QPJ.

Module QpB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QN Qay Qd3.
Open Scope N_scope.

Import panSem.
Import QNN Qm2 Qp8 QJ.
Definition dispatch_nonfee_names := map strlit [
"_rlp_validate_items_body";"acct_empty";"acct_is_empty";"acct_new";"add_sat";
"alloc";"compute_jumpdests";"decode_account_from_leaf";"ext_code_of";"get_account";
"get_account_optional";"get_code";"get_delegated_code_address";"get_pre_state_account";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_has";"htab_new_internal";"htab_new_leaf";"htab_new_node";
"htab_set";"is_account_alive";"is_valid_delegation";"is_warm_address";"keccak256";
"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";
"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"sk_make";"trap_with";"trie_lookup";
"trie_walk";"u256_is_zero";"warm_address";"ws_account_leaf";"ws_get_account_optional";
"ws_get_code"].
Definition dispatch_nonfee (f:funname):=existsb(fun n=>bool_decide(f=n))dispatch_nonfee_names.
Definition raises_evm (p:prog 64):=match p with Raise tag _=>bool_decide(tag=strlit "EvmErr")|_=>false end.
Example dispatch_nonfee_closed:forallb(excluded_entry raises_evm dispatch_nonfee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst evaluate.
Lemma no_dispatch_nonfee_error {F} f:dispatch_nonfee f=true ->@callee_avoids F f.
Proof.
intros Name args p ls rt L s t err C E.
unfold lookup_code in L;destruct(FLOOKUP guest_table f)as[[ps[b sh]]|]eqn:Decl;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
pose proof(guest_excluded raises_evm dispatch_nonfee dispatch_nonfee_closed f ps b sh Decl Name)as Check.
destruct(exception_origin (strlit "EvmErr") err (b,s)t E)as(label & e & u & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed b s (Raise(strlit "EvmErr")e)u C Check At)as Abs;discriminate Abs.
Qed.
End QpB.

Module Q2K.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QER Qbdo QpB.
Lemma error_declaration_frame {F} root(start s t:state 64 F) key sh e q err:
reached root start (Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists v u,reached root start q(set_var key v s) /\ evaluate(q,set_var key v s)=(Some(Exception(strlit "EvmErr")err),u) /\state_frame t=state_frame u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> <-;exists v,u;split;[eapply reached_child;[exact At|apply dec_run;assumption]|split;[exact R|reflexivity]].
Qed.
Theorem exceptional_delegation_guard {F} root(start s t:state 64 F)msg ret:
code s=guest_table ->reached root start code_resume_tail s ->has_word s(strlit "msg")msg ->
evaluate(code_resume_tail,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists u z,reached root start delegation_guard_tail u /\has_word u(strlit "msg")msg /\state_frame u=state_frame s /\evaluate(delegation_guard_tail,u)=(Some(Exception(strlit "EvmErr")ret),z) /\state_frame t=state_frame z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(error_declaration_frame _ _ _ _ _ _ _ _ _ At Run)as(v & l & A & Body & Exit).
destruct(error_declaration_frame _ _ _ _ _ _ _ _ _ A Body)as(n & l' & A' & Next & Exit').
destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ (C:code (set_var (strlit "code_n") n (set_var (strlit "code") v s))=guest_table) (no_dispatch_nonfee_error (strlit "get_delegated_code_address") eq_refl) A' Next)as(vs & pc & ls & rt & val & z & last & Args & Look & _ & Test & Post & Tail & Final).
assert(Fn:FLOOKUP guest_table(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(delegation_test_frame callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End Q2K.

Module Qayd.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD.
Import QaFs QaK QhP QhD QavT QbA.
Theorem dispatch_message_store_away {F}(en s:state 64 F) ev msg addr a e dst value:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_message_write(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(dispatch_message_store_argument en s ev msg (Store a e) C Ev D Cell At Mark) as M.
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad) At Mark value Value) as(w & ->).
destruct(dispatch_message_offset a e Mark) as(i & In & ->).
rewrite(increment_eval s _ msg _ M) in Dest;injection Dest as <-;split;[|exact Logic.I].
exact(Away i In).
Qed.
Lemma direct_dispatch_away {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(dispatch_message_store_away en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
End Qayd.

Module QQ6.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD.
Import QaFs QaK QhP QhD QavT QbA.
Import Qayd.

Import asm.
Import QER QbQ QaA.
Import panLang.
Definition delegation_arm:=match delegation_guard_tail with Seq(If _ p _) _=>p|_=>panLang.Skip end.
Definition after_delegation_test:=match delegation_guard_tail with Seq _ p=>p|_=>panLang.Skip end.
Definition delegation_test:exp 64:=Cmp asm.NotEqual(Var Local(strlit "da"))(Const(n2w 0)).
Example delegation_tail_shape:delegation_guard_tail=Seq(If delegation_test delegation_arm panLang.Skip)after_delegation_test.
Proof. reflexivity. Qed.
Definition dispatch_final_leaf(p:prog 64):=pure_statement p ||match p with Store a e=>dispatch_direct a e|_=>false end.
Example dispatch_final_check:invariant_check dispatch_final_leaf (fun f=>bool_decide(f=strlit "compute_jumpdests")) after_delegation_test=true.
Proof. vm_compute;reflexivity. Qed.
End QQ6.

Module Q4J.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac Qgt Qag Qcc QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import QeT.
Import Ast.
Import QdK Qay.
Import string.
Import Q9J QjN Qdg.
Import Qg4 Qan QbX QAh QU.
Import QGf QaZ Qbm QG.
Import asm.
Import Qqh QaaV.
Import QTN Q3n Qac.
Import QN4 Qft Qag.
Import QCn Q9J QdK QAh QkD Qdg Qmx.
Import QfX Q0x Qaja Qkl Q52 Qat QaD Qdw QcE QZ Qf1 Q82 Q0X.
Import lemmas.
Import Qcf.
Import Qc0 QhG Qbp.
Local Abbreviation has_body := (function_body guestFn_htab_has).
Local Abbreviation find_body := (function_body guestFn_htab_find_leaf).
Local Opaque evaluate guest_table.






Lemma warm_lookup_data_frame {F}:@preserves_data F (function_body guestFn_is_warm_address).
Proof. apply(arithmetic_read_only_sound _ (arithmetic_reader_sound 3));vm_compute;reflexivity. Qed.
End Q4J.

Module QNP.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import Q4J QaD Qcf QhI Qbp Qaj Qag.

Definition cold_access_tail:=local_tail dispatch_copy_rest.
Definition after_warming:=match cold_access_tail with Seq _ p=>p|_=>Skip end.
Definition fee_for (n:N):prog 64:=Call(Some(None,None))(strlit "charge_gas")[Const(n2w n)].
Definition delegated_warm:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "daddr")]:prog 64.
Definition warm_test:exp 64:=Cmp asm.NotEqual(Var Local(strlit "warm"))(Const(n2w 0)).
Example cold_access_shape:dispatch_copy_rest=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "daddr")]cold_access_tail /\
cold_access_tail=Seq(If warm_test (fee_for 100)(Seq(fee_for 3000)delegated_warm))after_warming.
Proof. split;reflexivity. Qed.
End QNP.

Module Q3p.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import Q4J QaD Qcf QhI Qbp Qaj Qag.

Import Qeb QNP QaJ Qb9 QmU Qi2 QaA QhG Qc0.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qcm QgW Qaw QcO QaX QaR QbG Qam.
Lemma warm_message_setter_view {F}(s t:state 64 F) child tab key:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->evaluate(delegated_warm,s)=(None,t) ->
exists setter_entry fin rv,
state_frame setter_entry=state_frame s /\state_frame t=state_frame fin /\locals t=locals s /\
has_word setter_entry(strlit "t")tab /\has_word setter_entry(strlit "key")key /\
has_word setter_entry(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev (D & Slot) Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq warm_mark (panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(returning_sequence warm_mark _ entry z ret eq_refl Call)as(mid & Write & End).
assert(EndFrame:state_frame z=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call entry mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval entry)[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.

Theorem warm_message_table {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->locals t=locals s /\message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M K Ev Slot MsgSlot G Bs Tx Fam Fit Q Run.
destruct(warm_message_setter_view s t child tab key M K Ev Slot Run)
as(setter_entry & fin & rv & Input & Output & Names & Table & Key & Value & SetCall).
assert(Gs:message_tables_owning setter_entry bs tx msg fence first owns).
{ change(message_tables_owning(state_frame setter_entry)bs tx msg fence first owns);rewrite Input;exact G. }
assert(Ms:mapped setter_entry).
{ change(mapped(state_frame setter_entry));rewrite Input;exact M. }
assert(SlotS:gas_cell setter_entry msg 152=Word tab).
{ change(gas_cell(state_frame setter_entry)msg 152=Word tab);rewrite Input;exact MsgSlot. }
set(row:=Build_record_table 152 20 24 4).
destruct(owned_message_record_set setter_entry fin bs tx msg fence first owns warm_fields row tab key (n2w 1) rv
Bs Tx Fam Gs (or_introl eq_refl) SlotS Ms Table Key Value Fit Q SetCall)as(Group & Keep).
split;[exact Names|split].
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Output;exact Group.
- intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a).
rewrite Output,<-Input;exact(Keep b len a O C).
Qed.
End Q3p.

Module QaA9.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Example delegation_alloc_shape:delegation_arm=dispatch_alloc. Proof. reflexivity. Qed.

Lemma delegation_copy_frame {F}(s t:state 64 F) dst:
mapped s ->has_word s(strlit "daddr")dst ->w2n dst+20<=dimword 64 ->evaluate(dispatch_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 20.
Proof.
intros M Key Room Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
cbn [dispatch_copy_args extra.OPT_MMAP eval] in Args;rewrite Key in Args;destruct(FLOOKUP(locals s)(strlit "da"))as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(copied_range en z dst 20 ret eq_refl eq_refl ltac:(reflexivity) Room Body)as Cells;pose proof(memcpy_globals en z _ (proj1 M) Body)as Globals end.
split;[exact Loc|split;[change(globals(state_frame t)=globals s);rewrite Frame;exact Globals|]].
intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(Cells a Away).
Qed.
End QaA9.

Module Qbrr.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import Q4J QaD Qcf QhI Qbp Qaj Qag.

Import QNP QOB QacL QbUy Qjw QpB Qm2 Qbdo.
Lemma clean_dispatch_statement {F} p:evm_error_free dispatch_nonfee p=true ->@avoids_evm_error F p.
Proof. exact(evm_error_free_sound dispatch_nonfee (@no_dispatch_nonfee_error F) p). Qed.
Import QAl.
Lemma unary_exception {F}(s t:state 64 F)f name arg w body tag err:
FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(unary_statement f arg,s)=(Some(Exception tag err),t) ->
exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\memory t=memory last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[unary_statement evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_ && _)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
End Qbrr.

Module QbBN.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.


Import QER QaA9 Qbrr Qbdo QpB Qm2 QbUy.
Lemma raised_after_nonfee {F} p q(s t:state 64 F)err:
code s=guest_table ->@avoids_evm_error F p ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]mid]eqn:Run;[injection E as -> <-;exfalso;exact(Safe _ _ _ C Run)|exists mid;auto].
Qed.


Lemma raised_delegation_choice {F} root (start s t:state 64 F)err:
reached root start delegation_guard_tail s ->code s=guest_table ->
evaluate(delegation_guard_tail,s)=(Some(Exception(strlit "EvmErr")err),t) ->
reached root start delegation_arm s /\ evaluate(delegation_arm,s)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros Site C Run;rewrite delegation_tail_shape in Site,Run.
pose proof(raise_before_suffix _ _ s t err C (clean_dispatch_statement after_delegation_test eq_refl) Run)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval s delegation_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
pose proof(branch_run delegation_test delegation_arm panLang.Skip s w G)as B.
destruct(negb _)eqn:Which in Branch,B;[split;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|exact B]|exact Branch]|rewrite evaluate_eqn in Branch;discriminate].
Qed.
End QbBN.

Module QapF.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import QaA9 QbBN Qbdo QpB Qp8 Qbrr Qbl Qcm.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F) k sh f args q err:
code s=guest_table ->@callee_avoids F f ->reached root start (DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\state_frame t=state_frame last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs & b & ls & rt & v0 & z & last & Args & Look & _ & Run & Site & End & Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(binding_exit_view _ _ _ _ _ _ _ _ _ R E)as(vs & b & ls & rt & v0 & z & last & Args & Look & _ & Run & _ & Site & End & ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Definition delegation_copy_observation {F}(gate copied:state 64 F)hp stop:=
heap_ptr_at gate hp /\globals copied=globals gate |+(strlit "heap_ptr",ValWord stop) /\unchanged_around_bytes gate copied (w2n hp)20.
Theorem delegated_buffer_tables {F} (gate after:state 64 F) err bs tx msg fence first owns:
mapped gate ->message_tables_owning gate bs tx msg fence first owns ->evaluate(delegation_arm,gate)=(delegation_outcome err,after) ->
exists hp stop copied last,reached delegation_arm gate dispatch_copy_rest copied /\evaluate(dispatch_copy_rest,copied)=(delegation_outcome err,last) /\
state_frame after=state_frame last /\has_word copied(strlit "daddr")hp /\(aligned 3 hp /\w2n hp+24<=w2n stop /\delegation_copy_observation gate copied hp stop) /\
message_tables_owning copied bs tx msg fence first(add_interval owns hp stop).
Proof.
intros Mg G Run;pose proof(reached_root delegation_arm gate)as Visit;rewrite delegation_alloc_shape in Visit,Run;unfold dispatch_alloc in Visit,Run.
pose proof G as(hp & old & fresh & warm & Ptr & Al & Bound & _).
destruct(finished_delegation_bind _ _ _ _ _ _ _ _ _ err (proj1 Mg)(no_dispatch_nonfee_error (strlit "alloc")eq_refl)Visit Run)
as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Site & Body & Exit).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 Mg),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 Mg) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at gate p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Bound);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Mb:mapped before)by(exact(mapped_preserved _ _ _ _ Alloc Mg)).
assert(CopyTail:exists copied,evaluate(dispatch_copy,before)=(None,copied) /\evaluate(dispatch_copy_rest,copied)=(delegation_outcome err,last)).
{ destruct err as[e|];[exact(raised_after_nonfee _ _ _ _ e (proj1 Mb)(clean_dispatch_statement dispatch_copy eq_refl)Body)|exact(seq_done _ _ _ _ Body)]. }
destruct CopyTail as(copied & Copy & Tail).
assert(Key:has_word before(strlit "daddr")hp)by(unfold before,has_word;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(delegation_copy_frame before copied hp Mb Key ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals copied=globals gate |+(strlit "heap_ptr",ValWord stop))by(exact(eq_trans Globals Gl)).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
assert(Obs:delegation_copy_observation gate copied hp stop).
{ split;[exact Ptr|split;[exact BG|intros a Away;rewrite(Kept a Away);exact(f_equal(fun m=>m a)Mem)]]. }
exists hp,stop,copied,last;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Exit|split;[unfold has_word;rewrite Names;exact Key|split;[exact(conj Al(conj Room Obs))|]]]]].
apply(reserve_message_buffer gate copied bs tx msg fence first hp stop owns G Ptr).
- unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity.
- unfold stop,heap_next;apply aligned_align.
- exact(conj Room Limit).
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros a Fit;rewrite(Kept a)by(left;exact Fit);exact(f_equal(fun m=>m a)Mem).
Qed.
End QapF.

Module QiI.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import Q4J QaD Qcf QhI Qbp Qaj Qag.

Import Qeb QNP QaJ Qb9 QmU Qi2 QaA QhG Qc0.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qcm QgW Qaw QcO QaX QaR QbG Qam.
Import Qul Q3p Qaq.
Import QapF.
Definition message_warm_handle {F}(s:state 64 F)child msg:=exists tab,FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) /\
gas_cell s child 168=Word tab /\gas_cell s msg 152=Word tab.
Lemma copied_warm_handle {F}(s t:state 64 F)child bs tx msg fence first owns hp stop:
frame_record child ->message_tables_owning s bs tx msg fence first owns ->message_warm_handle s child msg ->
delegation_copy_observation s t hp stop ->message_warm_handle t child msg.
Proof.
intros Fr (h & old & fresh & warm & H & _ & Hi & _ & _ & _ & MsgLo & Top & _) (tab & Ev & Slot & Field) (Ptr & Gl & Copy).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists tab;split;[rewrite Gl,FLOOKUP_UPDATE;exact Ev|split];unfold gas_cell;rewrite Copy;try assumption.
- right;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia.
- left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QiI.

Module Qaak.
Import Qxk.
Import Qaw Qbk.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx QqO QLt QGs QJV QKY Qvy Qcd QcU QcI.
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import Qa7.
Import Qbk.
Theorem returning_system_process_group_with_prefix input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en mid frame msg te before returned out tx log builder,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\has_word en(strlit "msg")msg /\empty_message en msg te /\
(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables en bs pl rows n bo arr tx log builder /\(exists fence first,active_message_tables en bs pl rows n bo arr tx log builder msg fence first) /\system_recipient_inputs en msg bs /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
exists wrapper entry hp stop,reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
state_frame entry=state_frame wrapper /\reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
active_block_transaction_tables entry bs pl rows n bo arr tx log builder /\table_heap_frame entry en hp stop.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_wrapper_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(wrapper & last & msg & tx & log & builder & Site & Wrap & Exit & Time & Msg & Order & G & fence & first & Warm).
pose proof(path_clock_bound _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(system_message_target start wrapper msg lower M (declaration_base _ _ _ D) Root U P ltac:(lia) Msg)as(ptr & Low & Region & Cell).
destruct(system_message_authorization input ctxt s0 k wrapper msg lower D Root U P ltac:(lia) Msg)as(te & _ & Gap & Sized & Link & Zero).
assert(Empty:empty_message wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0 & o0 & f0 & _ & _ & _ & _ & _ & B0 & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia) Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Wrap)
as(vs & pc & ls & rt & val & returned & post & Args & Look & In & R & Post & Tail & EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity) L R))as(out & ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in * end.
assert(G0:active_block_transaction_tables entry bs pl rows n bo arr tx log builder)by exact G.
destruct(active_wrapper_process entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en & mid & frame & E & Body & Name & InitMsg & Good & h & stop & Prefix).
assert(WarmE:active_message_tables en bs pl rows n bo arr tx log builder msg fence first)by(exact(frame_message_tables entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:system_recipient_inputs en msg bs)by(exact(system_recipient_inputs_frame entry en msg bs h stop Inputs Prefix (message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as <-.
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder.
split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|]]]]].
split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply bind_same|split;[reflexivity|]]]]]].
exists wrapper,entry,h,stop;split;[exact WrapperSite|split;[reflexivity|]].
exact(conj In(conj E(conj R(conj G0 Prefix)))).
Qed.
End Qaak.

Module Q8x.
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
Import QG QT QN QJ Qaf Qab QQ Qak Qav QbS QeQ Qu0 QUl Qrj Qai QbN Qax Qih Qv5 Qc7 QeC QR0 Qjo QbL QY Qbm Qcv Qyr QU QZ QaS Qbn QkN Qev.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qaq Qg8.
Import Qeq QbE.
Import QiI QajT Qi7 QdT Qk3.
Theorem opened_message_warm_handle input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->has_word x(strlit "msg")msg ->gas_cell x msg 152=Word tab ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory x)msg i)+32<=scratchStart) ->
message_warm_handle t child msg.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached QG.entry_call start frame_open_body en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(opening_uses_clock en t _ Run)as Strict.
pose proof(opening_entry_arenas start en (lower+1) M B U P Visit ltac:(lia))as Arena.
assert(Binds:has_word en(strlit "kind")(n2w 0) /\exists msg,has_word x(strlit "msg")msg /\has_word en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Site),open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one v (eq_sym Shape))as[other ->].
unfold en,has_word;cbn [set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & m & Arg & Msg);unfold has_word in Arg,Mx;rewrite Mx in Arg;injection Arg as <-.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "evm_empty") D Visit ltac:(cbn;auto))as Empty.
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L.
pose proof(returned_frame_open_length en t parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Fit.
destruct(heap_opened_snapshots input ctxt s0 k en t msg (n2w 0) (ValWord child) hp fp sp D Visit Kind Msg (conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) Sized Room Fit Tabs Run)as(ch & [= <-] & Global & (Addr & _) & _).
destruct(opening_heap_frame en t parent(n2w 0)msg hp fp sp _ Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Fit Ev Cur Kind Msg Run)as(_ & Keep & _).
exists tab;split;[exact Global|split].
- pose proof(load_cell_word t child 168)as Word;rewrite Addr in Word;unfold load_table in Word;change(gas_cell en msg 152=panSem.Word tab)in Slot;unfold gas_cell in Slot;rewrite Slot in Word;exact Word.
- unfold gas_cell;rewrite Keep;[exact Slot|rewrite frame_slot_offset by lia;lia].
Qed.
End Q8x.

Module QaeF.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qrd.
Import Qbl.
Import QbKa QmU QQV Qe4 Qcf Qar QaX Qcm QgW.
Import Qaw.
Lemma message_access_handles {F}(s:state 64 F)bs tx msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->
exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart.
Proof.
intros(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Group & _) i I.
assert(Row:exists row,List.In row message_access_rows /\record_offset row=i)by(destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]).
destruct Row as(row & R & <-);destruct(row_binding_member _ _ _ _ _ Warm R)as(pre & item & post & Eq & ((Dom & Field) & _)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span s hp item (table_address item) 88 (proj1(proj1 Group item Member)) ltac:(left;auto))as(_ & Fit).
exists(table_address item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.
End QaeF.

Module Q0A.
Import Qbk.
Import Qad.
Import QH7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgZ Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSw QnC QaM.
Import QSF Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwJ QbL Qcs.
Import Qbn Qaq.
Import Qcv Qyr QcL QhT Qaf Qeq Qc7 Qaa Qak Qai QbN QaS QeQ Qih QeC Qac.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qk3 QoP Qqd QkN QaZ QcI QY.
Import QbJ Qfy QGs QaW Qab.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QbE Q8x QiI QaeF Qaw QdT.
Lemma active_process_open input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\forall fence first,active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->message_warm_handle after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(opened_root_layout input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
assert(Fb:empty_message b msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct(opened_system_environment_heap input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg te Bm Fb)as(Link & Env & Heap).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail] process_body s root_open b)in Steps.
assert(Keys:forall key,List.In key(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock b)) mid _ Cb Body).
exact(tail_key_check_sound _ _ _ _ _ _ _ (path_code _ _ C _ _ Site) Prefix Steps). }
assert(Name:has_word after(strlit "msg")msg)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]].
pose proof G as(hp & old & fresh & H & Al & Hi & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply (f_equal (fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(frame_block_tables s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_access_handles s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
exact(opened_message_warm_handle input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab (proj1 Fb) Bm Slot Tabs).
Qed.
End Q0A.

Module QrP.
Import Qba.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH.
Import QmH QhP QaK.
Import QJJ Qc9 QaLR.

Import Qfx Qs6 QYk.
Import QaDK Qh0 QzI.
Lemma empty_depth_finished_dispatch {F} raised(en t:state 64 F)ev msg te rv:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->evaluate(depth_prepare,en)=(preparation_outcome raised rv,t) ->
exists st fin v,reached depth_prepare en dispatch_body st /\state_frame st=state_frame en /\
evaluate(dispatch_body,st)=(preparation_outcome raised v,fin) /\state_frame t=state_frame fin.
Proof.
intros C Ev Dom Msg Env Zero Run;rewrite depth_message_origin,skip_before_eval in Run.
assert(Site:reached depth_prepare en depth_message_decl en).
{ rewrite depth_message_origin;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
unfold depth_message_decl in Run.
destruct(finished_decl _ _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
rewrite(frame_slot_read en ev 112 msg Ev Dom Msg)in Read;injection Read as <-.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word ms(strlit "msg")msg)by(unfold ms;apply bind_same).
assert(Here:reached depth_prepare en after_message_read ms).
{ eapply reached_child;[exact Site|unfold depth_message_decl;apply dec_run;[apply(frame_slot_read en ev 112 msg Ev Dom Msg)|reflexivity]]. }
rewrite depth_environment_shape in Tail,Here.
destruct(finished_decl _ _ _ _ _ _ _ _ Tail)as(v & z & Rd & R & ->).
pose proof Rd as Raw;unfold header_load in Rd;cbn[eval]in Rd;rewrite(increment_eval ms _ _ (n2w 8) M)in Rd;cbn[ValWord mem_load mem_load_f is_wf_shape]in Rd;destruct(classical_dec _)in Rd;[|discriminate Rd].
change(memory ms(msg+n2w 8)%w)with(gas_cell en msg 8)in Rd;rewrite Env in Rd;injection Rd as <-.
set(ts:=set_var(strlit "te")(ValWord te)ms)in *.
assert(A:reached depth_prepare en (Seq depth_authorizations dispatch_after_authorizations)ts).
{ eapply reached_child;[exact Here|apply dec_run;[exact Raw|reflexivity]]. }
rewrite authorization_shape in A,R.
assert(Z:forall w,eval ts auth_guard=Some(ValWord w) ->w=n2w 0)by(intros w Test;apply(zero_authorization_test ts te w);[unfold ts;apply bind_same|exact Zero|exact Test]).
pose proof(returning_zero_guard_reached_finished raised _ _ _ _ _ _ _ _ A Z R)as S.
pose proof(returned_past_zero_finished raised _ _ _ _ _ _ Z R)as Y.
change(evaluate(Seq Skip(Seq dispatch_discard depth_exit),ts)=(preparation_outcome raised rv,z))in Y;rewrite skip_before_eval in Y.
assert(B:reached depth_prepare en (Seq dispatch_discard depth_exit)ts).
{ eapply reached_child;[exact S|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(finished_dispatch_discard raised ts z rv C Y)as(entry & fin & val & Visit & Frame & Exec & Exit).
exists entry,fin,val;split;[exact(reached_trans _ _ _ _ _ _ B Visit)|exact(conj Frame(conj Exec Exit))].
Qed.
End QrP.

Module QYv.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QpB Qh0 Qp8.
Lemma unary_finished_with_continuation {F} raised root (start s t:state 64 F) bind sh fn key tail callee psh val ret:
code s=guest_table ->@callee_avoids F fn ->reached root start (DecCall bind sh fn [Var Local key]tail) s ->
FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->has_word s key val ->
evaluate(DecCall bind sh fn [Var Local key]tail,s)=(preparation_outcome raised ret,t) ->
exists en fin v post last,reached root start callee en /\has_word en(strlit "addr")val /\state_frame en=state_frame s /\evaluate(callee,en)=(Some(panSem.Return v),fin) /\reached root start tail post /\evaluate(tail,post)=(preparation_outcome raised ret,last) /\state_frame post=state_frame fin /\state_frame t=state_frame last /\FLOOKUP(locals post)bind=Some v /\forall other,other<>bind ->FLOOKUP(locals post)other=FLOOKUP(locals s)other.
Proof.
intros Cs Safe At Decl K Run;destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ Cs Safe At Run)as(vs & p & ls & rt & v & z & u & Args & Lookup & Enter & Body & Post & Tail & Final).
cbn [extra.OPT_MMAP eval] in Args;unfold has_word in K;rewrite K in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?st)=_=>lazymatch type of Tail with evaluate(_,?post)=_=>exists st,z,v,post,u end end;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Body|split;[exact Post|split;[exact Tail|split;[reflexivity|split;[exact Final|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|intros other Diff;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]]]]]]]]].
Qed.
Theorem finished_system_recipient_site {F} raised root(start en t:state 64 F)child msg ret:
reached root start dispatch_body en ->
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->leaf_table_slot en child 112 msg ->
system_dispatch_inputs en msg ->evaluate(dispatch_body,en)=(preparation_outcome raised ret,t) ->
exists st last recipient,reached root start recipient_code_site st /\state_frame st=state_frame en /\has_word st(strlit "recipient")recipient /\
gas_cell en msg 24=panSem.Word recipient /\has_word st(strlit "msg")msg /\state_frame t=state_frame last /\evaluate(recipient_code_site,st)=(preparation_outcome raised ret,last).
Proof.
intros At C Ev (D & Cell) Inputs Run.
rewrite dispatch_reads_message in Run,At;destruct(finished_decl raised _ _ _ _ _ _ _ Run)as(val & last & Read & Tail & Exit1).
pose proof Read as Rmsg.
rewrite(frame_slot_read en child 112 msg Ev D Cell)in Read;injection Read as <-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word s(strlit "msg")msg)by(unfold s,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hit:reached root start dispatch_tail s)by(eapply reached_child;[exact At|apply dec_run;[exact Rmsg|reflexivity]]).
rewrite recipient_prefix in Tail,Hit.
pose proof(returning_zero_guard_reached_finished raised root start s last _ _ _ ret Hit (fun w=>system_dispatch_creation_guard s msg w M Inputs) Tail)as Decl.
pose proof(returned_past_zero_finished raised s last route_guard create_arm _ ret (fun w=>system_dispatch_creation_guard s msg w M Inputs) Tail)as Past.
destruct(finished_decl raised _ _ _ _ _ _ _ Past)as(v & last2 & Read2 & Next & Exit2).
destruct(proj1 Inputs)as(ptr & _ & Target & Rec).
assert(Value:v=ValWord ptr).
{ unfold recipient_load in Read2;cbn[eval]in Read2;rewrite(increment_eval s _ _ _ M)in Read2.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read2;lazymatch type of Read2 with context[classical_dec ?X]=>destruct(classical_dec X)in Read2 end;[|discriminate Read2].
change(memory s(msg+n2w 32)%w=panSem.Word ptr)in Rec;rewrite Rec in Read2;now injection Read2. }
subst v.
set(u:=set_var(strlit "recipient")(ValWord ptr)s)in *.
assert(Mu:has_word u(strlit "msg")msg)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
assert(Bind:reached root start (DecCall(strlit "vz")One(strlit "u256_is_zero")[dispatch_value_load](Seq(If live_guard live_arm Skip)recipient_code_site))u)by(eapply reached_child;[exact Decl|apply dec_run;[exact Read2|reflexivity]]).
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ (C:code u=guest_table) (no_dispatch_nonfee_error (strlit "u256_is_zero") eq_refl) Bind Next)as(vs & pc & ls & rt & vz & z & last3 & Args & Look & _ & Call & Post & End & Exit3).
assert(Cu:code u=guest_table)by exact C.
pose proof(system_dispatch_value_test u z msg pc ls rt vs vz Cu Mu Inputs Args ltac:(rewrite <-Cu;exact Look) Call)as ->.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu iszero_lookup Look)as ->.
pose proof(read_only_observation (fun x:state 64 F=>x)(fun _=>false)ltac:(intros f H;discriminate H)
(function_body guestFn_u256_is_zero)eq_refl (set_locals ls(dec_clock u)) z _ Cu Call)as Fr.
lazymatch type of End with evaluate(_,?post)=_=>exists post,last3,ptr end.
split;[eapply returning_zero_guard_reached_finished;[exact Post| |exact End];intros w V;unfold live_guard in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V|].
split;[exact Fr|split;[unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Target|]]].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mu|split;[rewrite Exit1;change(state_frame last=state_frame last3);rewrite Exit2;exact Exit3|]].
eapply returned_past_zero_finished;[|exact End];intros w V;unfold live_guard in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V.
Qed.
End QYv.

Module QGl.
Import Qas.
Import Qbd Q1z Qaw Qam.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qcm.
Theorem owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
message_tables_owning en bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
message_tables_owning last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
assert(BaseBs:88<=w2n bs)by(exact(proj1(Bounds bs 80 (Cover _ _ (or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
apply(owned_message_region_frame en last bs pl rows n bo arr tx log builder msg fence first owns Cover hp next (n2w 88) (w2n bs-88) (n2w 88) (w2n bs+80-88) G Hp H Align Span);try assumption.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- apply N.le_refl.
- change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- intros a Low End Away;change(w2n(n2w 88:word 64))with 88 in Away;apply Old;lia.
Qed.
End QGl.

Module QM6.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import Qcm.
Theorem owned_message_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Addr Fit Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:message_tables_owning en bs tx msg fence first owns)by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(owned_mark_message_block_read en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
assert(Gw:message_tables_owning before bs tx msg fence first owns)by(change(message_tables_owning(state_frame before) bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(owned_message_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Exit;exact Gt.
Qed.
End QM6.

Module QES.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOO QEk Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFp Qi9 Qa8.
Import QXa QIR.
Import Qxp Qqg.
Import QSR.
Import Qfy QfB QVT QbJ Qaz.
Import Qaw Qa7.
Import Qcm.
Import Qyy Qam.
Definition message_external_word(msg a:word 64):=contained_word msg 176 a \/w2n heap_limit<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:
message_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->framed_table_word owns a /\w2n tx<=w2n a.
Proof.
intros(hp & old & fresh & warm & H & Al & Hi & Bf & Tf & Mf & Top & First & _) Reg [Cell|High].
- destruct Cell as(L & E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Theorem owned_message_code_return_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ret:
let buf:=block_key_address bs in mapped s ->message_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns /\forall a,message_external_word msg a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- split;[|intros;now rewrite(f_equal fst Data:memory t=memory s)].
exact(owned_message_same_data s t bs pl rows n bo arr tx log builder msg fence first owns Cover G Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(owned_message_same_data s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(owned_message_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0 (conj Lo Floor) Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(owned_mark_message_code_key_words u mid bs pl rows n bo arr tx log builder msg fence first owns Cover Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & Wm).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
split.
2:{ intros a Cell;destruct(message_external_region s bs tx msg fence first owns a G (Cover _ _ (or_intror(conj eq_refl eq_refl))) Cell)as(Obs & Bound).
rewrite Mem,(Wm a Obs);change(memory z a=memory s a);rewrite(Around a)by(right;lia);exact(f_equal(fun p=>fst p a)Before). }
apply(owned_message_same_data mid t bs pl rows n bo arr tx log builder msg fence first owns Cover Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
Theorem owned_message_code_return {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ret:
let buf:=block_key_address bs in mapped s ->message_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns.
Proof. intros buf M G K L H R;exact(proj1(owned_message_code_return_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover ret M G K L H R)). Qed.
End QES.

Module QGg.
Import Qao.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qfx QaD Qnj Qcf QJ QaL QQB QqN Qdp QaA Ql6 QaR Qac.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Lemma optional_mark_branches {F} root (start s t:state 64 F) target ret:
reached root start optional_tail s ->code s=guest_table ->has_word s(strlit "addr")target ->
evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s \/exists m z f v,has_word m(strlit "addr")target /\state_frame m=state_frame s /\evaluate(mark_read_call 8 "addr",m)=(None,z) /\reached root start (after_account_mark pre) z /\evaluate(after_account_mark pre,z)=(Some(panSem.Return v),f) /\state_frame t=state_frame f.
Proof.
intros At C K Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Final).
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid val C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Addr:has_word after(strlit "addr")target)by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn [evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:Test;try discriminate Tail.
destruct(negb _)eqn:Hit in Tail.
{ rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;rewrite Final;exact Frame. }
right.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Test,Hit;rewrite evaluate_eqn;reflexivity]. }
destruct(unary_forward_return root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db) Addr Tail)as(m & f & v & Pre & Key & E & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(z & Mark & Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QGg.

Module Qaxs.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 QES Qul Qa7 QGg Qr4 QvU Qcd QsV QfB.
Import Qbx.
Import Qcm.
Theorem owned_message_ext_code_return input ctxt s0 k sys ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns.
Proof.
intros D start Sys Site U P Time G Order Floor Key Fit Query Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_memory _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(owned_mark_message_transaction mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & _).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Gr:message_tables_owning result bs tx msg fence first owns).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
destruct(owned_mark_message_transaction m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & _).
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
pose proof(owned_message_block_lookup_return input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys (reached_trans _ _ _ _ _ _ Site Where) U P G3 Floor K3 Fit Query Read Time)as End.
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End. }
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & _ & _ & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(owned_message_code_return lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order) Code)as End.
change(message_tables_owning(state_frame ef) bs tx msg fence first owns);rewrite Exit;exact End.
Qed.
End Qaxs.

Module QajU.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD.
Import QaFs QaK QhP QhD QavT QbA.
Import Qayd.

Import asm.
Import QER QbQ QaA.
Import panLang.
Import QNP QuJ QQ6 Qhk.
Definition delegated_result_tail:=local_tail after_warming.
Example delegated_result_site:after_warming=DecCall(strlit "dcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "daddr")]delegated_result_tail.
Proof. reflexivity. Qed.
Example delegated_stores_checked:invariant_check dispatch_final_leaf (fun _=>false) delegated_result_tail=true.
Proof. vm_compute;reflexivity. Qed.
End QajU.

Module QaMw.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import Q4J QaD Qcf QhI Qbp Qaj Qag.

Import Qeb QNP QaJ Qb9 QmU Qi2 QaA QhG Qc0.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qcm QgW Qaw QcO QaX QaR QbG Qam.
Import Qul Q3p Qaq.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(fee_for fee,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(returning_local_call s t None _ _ Charge)as(pc & l & sh & rv & done_ & (vals & _ & L & _) & Call & Fr & Names).
assert(Fee:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(charge_gas_frame (set_locals l(dec_clock s))done_ child rv Ev Call)as(G & Word).
split;[exact Names|split;[change(globals(state_frame t)=globals s);now rewrite Fr|intros a A B;change(memory(state_frame t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Lemma paid_message_tables {F}(s t:state 64 F)child fee bs tx msg fence first owns tab:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
evaluate(fee_for fee,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\locals t=locals s /\globals t=globals s /\leaf_table_slot t child 168 tab /\gas_cell t msg 152=Word tab.
Proof.
intros M Fr Ev (D & Cell) Slot G E;destruct(returning_delegation_fee s t child fee M Ev E)as(Names & Gl & W).
pose proof G as(hp & old & fresh & warm & H & Al & Hi & L1 & L2 & L3 & L4 & L5 & _).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1 Fr)as Floor;change(w2n hp<=scratchStart)in Hi.
assert(Prefix:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split.
- refine(owned_message_tables_frame s t bs tx msg fence first owns hp hp G H _ Al (conj (N.le_refl _) Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte Prefix).
unfold heap_ptr_at;rewrite Gl;exact H.
- split;[exact Names|split;[exact Gl|split]].
+ split;[now rewrite Dom|unfold gas_cell;rewrite W;[exact Cell| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia].
+ unfold gas_cell;rewrite Prefix;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QaMw.

Module Qciq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qar Qgx QaX QU Qad Qae Qg5 Qam QbG Qe7 QcE QG QQ QN QT QJ Qaf Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma instance_setter_observes_segment {F}(s t:state 64 F) hp item key value ret base len:
instance_ready s hp item ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->
(forall b bytes,instance_segments item b bytes ->segment_apart base len b bytes) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,contained_word base len a ->memory t a=memory s a.
Proof.
intros (Floor & Width & Stride & Content) M H Limit T K V Lo Size Hi Apart Run.
pose proof(table_contents_segments _ _ _ _ _ _ Content Floor Stride
(table_address item) 88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Table).
destruct Content as(Min & _ & _ & _ & _ & Shape).
assert(Cap:2<=array_capacity(table_arrays_at item))by(unfold array_capacity;nia).
assert(Outside:table_outside_segment base len (table_address item)(array_keys(table_arrays_at item))
(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))
(array_capacity(table_arrays_at item))(table_stride item)).
{ unfold table_outside_segment;repeat split;apply Apart;unfold instance_segments,array_segments,table_segment;auto 8. }
destruct Shape as[(Layout & Header & Empty)|(pos & next & Route & Range & Twice)].
- refine(setter_segment_frame s t (table_address item) _ _ _ (n2w 0)
(table_bytes item)(table_stride item) _ (n2w 1) hp key value ret base len
M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
left;split;[exact Empty|split;[exact Header|split;[|split;[|exact Layout]]]];change (w2n (n2w 0:word 64)) with 0 || change (w2n (n2w 1:word 64)) with 1;lia.
- refine(setter_segment_frame s t (table_address item) _ _ _ pos
(table_bytes item)(table_stride item) _ next hp key value ret base len
M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
right;split;[exact Width|split;[exact Route|lia]].
Qed.
End Qciq.

Module Qa5w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qciq Q3p Qcm Qaw Qar QaR Qbe Qa2 QeL QaX Qg5 QcE Qe7 QwD Qam Qad Qae QaD QNP Qac QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.

Theorem warm_message_observes_segment {F}(s t:state 64 F) child tab key bs tx msg fence first owns hp base len:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tab ->
evaluate(delegated_warm,s)=(None,t) ->
forall a,contained_word base len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G H Low Length Below Run.
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
destruct G as(h & old & fresh & warm & Ptr & A & Limit & Bs & Tx & Msg & Top & End
& Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & item & post & Found & Row).
pose proof Row as((_ & Field) & Width & Stride).
change(gas_cell s msg 152=Word(table_address item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item ((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:instance_ready setter hp item).
{ change(instance_ready(state_frame setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(state_frame setter));rewrite Input;exact M. }
assert(P:heap_ptr_at setter hp).
{ change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact H. }
assert(LowTable:w2n tab+88<=w2n hp /\forall b len,instance_segments item b len ->w2n tab<=w2n b).
{ pose proof Ready as(B & W & S & Content).
pose proof(table_contents_segments _ _ _ _ _ _ Content B S (table_address item) 88
(or_introl(conj eq_refl eq_refl)))as(_ & _ & EndTab).
rewrite Addr;split;[exact EndTab|].
destruct Content as(_ & _ & _ & _ & _ & Shape).
assert(HasLayout:exists pos,insertion_table_layout s (table_address item)
(array_keys(table_arrays_at item))(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))
pos(table_bytes item)(table_stride item)(array_capacity(table_arrays_at item))).
{ destruct Shape as[(Lay & _)|(pos & next & ((Lay & _) & _) & _)];eauto. }
destruct HasLayout as(pos & (B0 & N0 & O0) & K0 & K1 & _).
intros b width [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
assert(Away:forall b bytes,instance_segments item b bytes ->segment_apart base len b bytes).
{ intros b bytes Seg;left;pose proof(proj2 LowTable b bytes Seg);lia. }
intros a Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Output,<-Input.
exact(instance_setter_observes_segment setter last hp item key (n2w 1) rv base len R Ms P Limit
ltac:(now rewrite <-Addr) Key V Low Length ltac:(pose proof(proj1 LowTable);lia) Away SetRun a Cell).
Qed.
End Qa5w.

Module Qat3.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import Q4J QaD Qcf QhI Qbp Qaj Qag.

Import Qeb QNP QaJ Qb9 QmU Qi2 QaA QhG Qc0.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qcm QgW Qaw QcO QaX QaR QbG Qam.
Import Qul Q3p Qaq.
Import QaMw Q4J QNP.
Import Qa5w QaT.
Theorem finished_warming_tables_observer {F}(copied last:state 64 F)child tab key bs tx msg fence first owns (before after:state 64 F->Prop):
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
(forall s,memory s=memory copied ->globals s=globals copied ->memaddrs s=memaddrs copied ->be s=be copied ->before s) ->
(forall s t fee,mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
message_tables_owning s bs tx msg fence first owns ->evaluate(fee_for fee,s)=(None,t) ->before s ->before t) ->
(forall s t,mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
message_tables_owning s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->before s ->after t) ->
(forall s,before s ->after s) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
after warmed.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query KeepRead KeepFee KeepWarm Done Run;pose proof(reached_root dispatch_copy_rest copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ (proj1 M) Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
assert(Km:has_word mid(strlit "daddr")key)by(unfold mid,restored_bindings,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:leaf_table_slot mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold gas_cell;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:gas_cell mid msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:message_tables_owning mid bs tx msg fence first owns).
{ refine(owned_message_tables_frame copied mid bs tx msg fence first owns h h G Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- intros;now rewrite Mem. }
assert(Before:before mid)by(exact(KeepRead mid Mem Gl Dom Byte)).
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(seq_done _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(paid_message_tables mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold has_word;rewrite Nm;exact Km|split;[exact Gw|]].
exact(Done warmed (KeepFee mid warmed 100 Mm Em Gm Branch Before)).
- destruct(seq_done _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(paid_message_tables mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:has_word paid(strlit "daddr")key)by(unfold has_word;rewrite Np;exact Km).
destruct(warm_message_table paid warmed child tab key bs tx msg fence first owns (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & _).
split;[unfold has_word;rewrite Nw;exact Kp|split;[exact Gw|]].
assert(Mp:mapped paid)by(exact(mapped_preserved _ _ _ _ Fee Mm)).
assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
exact(KeepWarm paid warmed Mp Kp Ep Sp Vp Gp Warm (KeepFee mid paid 3000 Mm Em Gm Fee Before)).
Qed.

Theorem finished_warming_tables_with_frame {F}(copied last:state 64 F)child tab key bs tx msg fence first owns (observe:word 64->N->Prop):
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
(forall b len,observe b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n tab /\w2n b+len<=scratchStart) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
forall b len a,observe b len ->contained_word b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Ranges Run.
set(P:=fun s:state 64 F=>forall b len a,observe b len ->contained_word b len a ->memory s a=memory copied a).
assert(FeeKeep:forall (u v:state 64 F) fee, mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(fee_for fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & _ & Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(finished_warming_tables_observer copied last child tab key bs tx msg fence first owns P P
M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ (fun _ H=>H) Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_ & _ & _ & Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
specialize(Ranges b len Seen)as(L & Size & Below & Limit).
pose proof Gu as(hp & os & fs & ws & Ptr & _).
rewrite(warm_message_observes_segment u v child tab key bs tx msg fence first owns hp b len
Mu Ku Eu Su Vu Gu Ptr L Size Below Heat a Cell);exact(Before b len a Seen Cell).
Qed.

Theorem finished_warming_tables {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
destruct(finished_warming_tables_with_frame copied last child tab key bs tx msg fence first owns
(fun _ _=>False) M Fr K Ev Slot Msg G Bs Tx Reg Fit Query ltac:(intros;contradiction) Run)
as(warmed & fin & At & End & Frame & Name & Tables & _).
exists warmed,fin;exact(conj At(conj End(conj Frame(conj Name Tables)))).
Qed.
End Qat3.

Module Qara.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import QaA9 QbBN Qbdo QpB Qp8 Qbrr Qbl Qcm.
Import QapF Qh0 QER QaA QbQ.
Definition delegation_exit {F}(gate after end_arm:state 64 F)(raised:bool)(rv:v 64):Prop:=
if raised then end_arm=after else reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),after).
Lemma finished_delegation_choice {F}(gate after:state 64 F) raised rv:
code gate=guest_table ->evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,after) ->
(raised=false /\delegation_exit gate after gate false rv) \/
exists end_arm,reached delegation_guard_tail gate delegation_arm gate /\evaluate(delegation_arm,gate)=(delegation_outcome(if raised then Some rv else None),end_arm) /\delegation_exit gate after end_arm raised rv.
Proof.
intros C Run;pose proof(reached_root delegation_guard_tail gate)as At.
destruct raised.
- destruct(raised_delegation_choice _ _ _ _ rv At C Run)as(Site & E);right;exists after;exact(conj Site(conj E eq_refl)).
- rewrite delegation_tail_shape in Run,At.
destruct(returning_sequence (If delegation_test delegation_arm panLang.Skip) after_delegation_test gate after rv eq_refl Run)as(u & Test & End).
assert(Next:reached delegation_guard_tail gate after_delegation_test u)by(eapply reached_child;[exact At|apply seq_right_run;exact Test]).
destruct(if_or_skip _ _ _ _ Test)as[(w & Val & Nz & Body)| ->];[right|left;exact(conj eq_refl(conj Next End))].
exists u;split;[|exact(conj Body(conj Next End))];eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
pose proof(branch_run delegation_test delegation_arm Skip gate w Val)as Edge;destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Edge].
Qed.
Theorem finished_delegated_buffer {F}(gate after:state 64 F) raised rv bs tx msg fence first owns:
mapped gate ->message_tables_owning gate bs tx msg fence first owns ->evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,after) ->
(raised=false /\delegation_exit gate after gate false rv) \/
exists end_arm hp stop copied last,reached delegation_guard_tail gate dispatch_copy_rest copied /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")hp /\(aligned 3 hp /\w2n hp+24<=w2n stop /\delegation_copy_observation gate copied hp stop) /\
message_tables_owning copied bs tx msg fence first(add_interval owns hp stop) /\delegation_exit gate after end_arm raised rv.
Proof.
intros M G Run;destruct(finished_delegation_choice gate after raised rv (proj1 M) Run)as[Skip|(end_arm & At & Arm & Exit)];[now left|right].
destruct(delegated_buffer_tables gate end_arm (if raised then Some rv else None) bs tx msg fence first owns M G Arm)
as(hp & stop & copied & last & Site & Tail & Frames & Key & Fit & Group).
exists end_arm,hp,stop,copied,last;exact(conj(reached_trans _ _ _ _ _ _ At Site)(conj Tail(conj Frames(conj Key(conj Fit(conj Group Exit)))))).
Qed.
End Qara.

Module Qa6J.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import Q4J QaD Qcf QhI Qbp Qaj Qag.

Import QNP QOB QacL QbUy Qjw QpB Qm2 Qbdo.
Import Qbrr.
Import QAl.
Lemma unary_exception_data {F}(s t:state 64 F)f name arg w body tag err:
FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(unary_statement f arg,s)=(Some(Exception tag err),t) ->
exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\memory_globals t=memory_globals last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[unary_statement evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_ && _)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
Lemma failed_delegation_fee_data {F}(s t:state 64 F)n err:code s=guest_table ->
evaluate(fee_for n,s)=(Some(Exception(strlit "EvmErr")err),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(rewrite C;exact(gas_fee_lookup false)).
destruct(unary_exception_data s t (strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(function_body guestFn_charge_gas) _ err Fn eq_refl E)as(z & Call & ->).
exact(charge_exception_unchanged (unary_entry s (strlit "amount")(n2w n)) z _ _ C Call).
Qed.
Lemma raised_delegated_access_data {F}(copied last:state 64 F)err:
code copied=guest_table ->evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")err),last) ->
memory_globals last=memory_globals copied.
Proof.
intros C Run;rewrite(proj1 cold_access_shape)in Run.
destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ C (no_dispatch_nonfee_error (strlit "is_warm_address") eq_refl) (reached_root _ copied) Run)as(vs & b & ls & rt & v & z & fin & Args & Look & _ & Test & _ & Tail & Exit).
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Cm:code mid=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(raise_before_suffix _ _ mid fin err Cm (clean_dispatch_statement after_warming eq_refl) Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Same:memory_globals fin=memory_globals mid).
{ destruct(negb _)in Branch;[apply(failed_delegation_fee_data mid fin 100 err Cm Branch)|].
apply(failed_delegation_fee_data mid fin 3000 err Cm);apply(raise_before_suffix _ _ mid fin err Cm (clean_dispatch_statement delegated_warm eq_refl) Branch). }
change(memory_globals(state_frame last)=memory_globals copied);rewrite Exit;change(memory_globals fin=memory_globals copied);rewrite Same;exact Data.
Qed.
End Qa6J.

Module QWB.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import QaA9 QbBN Qbdo QpB Qp8 Qbrr Qbl Qcm.
Import QapF Qh0 QER QaA QbQ.
Import Qara Qul Qa6J.
Lemma narrow_message_tables {F}(s:state 64 F) bs tx msg fence first (big small:word 64->N->Prop):
(forall b n,small b n ->big b n) ->message_tables_owning s bs tx msg fence first big ->message_tables_owning s bs tx msg fence first small.
Proof.
intros Sub (hp & old & fresh & warm & H & Al & Hi & L1 & L2 & L3 & L4 & L5 & Bs & Ts & B & T & W & (G & Pair) & Unique & Bounds).
exists hp,old,fresh,warm;repeat first[split;[assumption|]|assumption].
split.
- split;[|exact Pair];intros r I;destruct(G r I)as(Ready & Apart);split;[exact Ready|intros b n c k Sg Seg;exact(Apart _ _ _ _ (Sub _ _ Sg) Seg)].
- split;[exact Unique|intros b n O;exact(Bounds b n (Sub _ _ O))].
Qed.
Theorem raised_delegation_tables {F}(gate after:state 64 F)rv bs tx msg fence first owns:
mapped gate ->message_tables_owning gate bs tx msg fence first owns ->evaluate(delegation_guard_tail,gate)=(Some(Exception(strlit "EvmErr")rv),after) ->
message_tables_owning after bs tx msg fence first owns.
Proof.
intros M G Run.
destruct(finished_delegated_buffer gate after true rv bs tx msg fence first owns M G Run)
as[(Bad & _)|(end_arm & hp & stop & copied & last & Site & Tail & Exit & Key & Room & Group & Same)];[discriminate|].
change(end_arm=after)in Same;subst end_arm.
pose proof(raised_delegated_access_data copied last rv (proj1(path_mapped _ _ _ _ M Site)) Tail)as Data.
pose proof(f_equal snd Data:globals last=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof Group as(h & old & fresh & warm & Ptr & Al & Hi & _).
assert(Fin:message_tables_owning last bs tx msg fence first(add_interval owns hp stop)).
{ refine(owned_message_tables_frame copied last bs tx msg fence first _ h h Group Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory last=memory copied). }
change(message_tables_owning(state_frame after)bs tx msg fence first owns);rewrite Exit.
exact(narrow_message_tables last bs tx msg fence first _ owns (fun b n O=>or_introl O) Fin).
Qed.
End QWB.

Module Qazw.
Import Qb8 Qa3.
Import alignment.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import QzE QbT Qbe.
Import Qxc Qbl Qa2 QbJ.
Import Qaw.
Import Qcm Qam.
Lemma message_fields_frame {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) hp stop offsets:
(forall i,List.In i offsets ->i<=168 /\i<>152 /\i<>160) ->
owns fence (w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off offsets ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros Fields Region (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i offsets ->i<=168)by(intros i I;exact(proj1(Fields i I))).
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a L;apply Keep;[lia|intros i J Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);lia]. }
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* assert(Move:forall row item,List.In row message_access_rows ->represents_block_row s msg row item ->represents_block_row t msg row item).
{ intros row item [<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold gas_cell;rewrite Keep;try exact Word.
all: cbn[record_offset];try(rewrite Off by lia;lia);intros i J Eq;apply(f_equal w2n)in Eq;specialize(Fields i J);rewrite !Off in Eq by lia;lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]].
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1 Gr r I)as(Ready & Apart);pose proof(instance_span s hp r b len Ready Seg)as(_ & Bound).
apply Keep;[lia|intros i J Eq;specialize(Apart fence (w2n first-w2n fence) b len Region Seg);unfold segment_apart in Apart;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);pose proof(Range i J);lia].
Qed.
Lemma message_output_fields_frame {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) hp stop:
owns fence (w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof. apply(message_fields_frame s t bs tx msg fence first owns hp stop [104;112;120;168]);intros i [<-|[<-|[<-|[<-|[]]]]];lia. Qed.
End Qazw.

Module Qaqd.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD.
Import QaFs QaK QhP QhD QavT QbA.
Import Qayd.

Import asm.
Import QER QbQ QaA.
Import panLang.
Import QNP QuJ QQ6 Qhk.
Import QajU Qazw Qad Qcm Qae QaW Qab QGs Q0A Qaq.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
preserves_phrase dispatch_body en (tracked_word addr initial) delegated_result_tail.
Proof.
intros M Ev Cells V Away Below.
refine(invariant_check_sound _ _ _ (tracked_word_frame addr initial) dispatch_final_leaf _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z o (path_code _ _ (proj1 M) _ _ Visit) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)delegated_result_tail)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegated_result_tables {F}(en s t:state 64 F)child bs tx msg fence first owns:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(delegated_result_tail,s)=(None,t) ->message_tables_owning t bs tx msg fence first owns.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 0) delegated_result_tail Checks s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(message_output_fields_frame s t bs tx msg fence first owns hp hp Reg G Ptr _ Al (conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a (memory s a) M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End Qaqd.

Module Qalk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq Qax.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qit Qkr QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qaa Qe9 QnX Qiy QiC QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import Qaf Qbf QbM.
Import Qs0 Qai Qsl QbN.
Import Qdy.
Definition bitmap_observer(p:prog 64):=match p with panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "compute_jumpdests")|_=>false end.
Example bitmap_no_arena_writer:forallb(excluded_entry bitmap_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example bitmap_no_initializer:forallb(excluded_entry bitmap_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_bitmap_arenas {F}(start s:state 64 F)p args lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->calls_here p(strlit "compute_jumpdests")args ->
reached QG.entry_call start p s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P Site At Time;apply(paired_source_arena bitmap_observer start s p lower bitmap_no_arena_writer bitmap_no_initializer);try assumption.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
- destruct p;cbn[calls_here]in Site;try contradiction;destruct Site as[-> _];reflexivity.
Qed.
End Qalk.

Module QaxP.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD.
Import QaFs QaK QhP QhD QavT QbA.
Import Qayd.

Import asm.
Import QER QbQ QaA.
Import panLang.
Import QNP QuJ QQ6 Qhk.
Import QajU Qazw Qad Qcm Qae QaW Qab QGs Q0A Qaq.
Import Qalk Q4T QabQ Qjw Qai QQ Qat Q9F QhD QaY.
Import Qaqd.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start after_delegation_test s ->lower<=clock(snd(evaluate(after_delegation_test,s))) ->
w2n addr<scratchStart ->forall initial site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation after_delegation_test s (tracked_word addr initial) site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_return_time _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(initialized_bitmap_arenas start u site args lower M B U P Here Site ltac:(lia))as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mu)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock u)) t x (proj1 Mu) Run). }
destruct(bitmap_call_length u t args b ls rt v Mu Enter Run)as(len & -> & Len & Fit).
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock u)) t len fp sp v (proj1 Mu) Len Fit Fp Sp Order Run)
as(bm & _ & Lo & _ & _ & Keep);unfold tracked_word in *;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)after_delegation_test)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finished_dispatch_tables {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->message_tables_owning t bs tx msg fence first owns.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 6) after_delegation_test Checks s t _ (path_code _ _ (proj1 Me) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(message_output_fields_frame s t bs tx msg fence first owns hp hp Reg G Ptr _ Al (conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word a (memory s a)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame a (memory s a)) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en u z child msg a _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I).
Qed.
End QaxP.

Module Qahi.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 QES Qul Qa7 QGg Qr4 QvU Qcd QsV QfB.
Import Qbx.
Import Qcm Qbl Qaxs QNP QajU QuJ QgW Qat3 QapF.
Lemma allocated_message_query(key stop:word 64)(owns:word 64->N->Prop):
aligned 3 key ->w2n key+24<=w2n stop ->
forall a,query_words key 20 a ->exists b len,add_interval owns key stop b len /\contained_word b len a.
Proof.
intros Al Fit a (j & J & ->);exists key,(w2n stop-w2n key);split;[right;auto|].
unfold contained_word;rewrite(query_cell_address key 20 j ltac:(pose proof(w2n_lt stop);lia) J).
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al;pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem delegated_message_code input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns.
Proof.
intros D start Sys At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(owned_message_ext_code_return input ctxt s0 k sys ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) D Sys (reached_trans _ _ _ _ _ _ At Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as End end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact End]]].
Qed.
End Qahi.

Module QaE2.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 QES Qul Qa7 QGg Qr4 QvU Qcd QsV QfB.
Import Qbx.
Import Qcm Qbl Qaxs QNP QajU QuJ QgW QapF.
Import Qe2 QzI QZ QbA QiI Qara QWB Qaqd QaxP Qat3 Qahi Qca Qaq Qh0 QQ6 QER.
Theorem delegation_guard_tables input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
(raised=false ->message_warm_handle gate child msg) ->evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) ->
active_message_tables ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
destruct raised;[exact(raised_delegation_tables gate ended rv bs tx msg fence first base Mg G Run)|].
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->message_tables_owning u bs tx msg fence first base ->message_tables_owning ended bs tx msg fence first base).
{ intros u Visit End Gu;exact(finished_dispatch_tables start en u ended lower child bs tx msg fence first base rv M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Reg Gu End Tm). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- apply(Finish gate (reached_trans _ _ _ _ _ _ At Visit) End G).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
apply(Finish end_arm (reached_trans _ _ _ _ _ _ At Next) End).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G (Handle eq_refl) Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_tables copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Entry Site) U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz).
pose proof(delegated_result_tables en post z child bs tx msg fence first owns Me Ev Cells Fr Link (reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg) Gz Done)as Good.
change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(narrow_message_tables z bs tx msg fence first owns base (fun b l O=>or_introl O) Good).
Qed.
End QaE2.

Module Q4b.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6.
Import QagD Qcr Qe8 Qqk Qal5 Qa5 Qbs Qab6 QpH QaoQ QhD Qaou.
Import Qcb Qff Qe3 Qb6 QaaW QaG.
Theorem dispatch_witness_mark_cell input ctxt s0 k en st last rv nib addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start dispatch_body en ->reached dispatch_body en after_block_read st ->
scratchStart<=w2n addr ->dispatch_order en addr ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Order Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Sub))as C.
apply(witness_word_kept st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold witness_writer in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(reached_trans _ _ _ _ _ _ Sub At)as Visit.
+ refine(dispatch_hash_invocation_frame start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow (word_points_to addr (memory st addr)) _ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=initialized_lane_room start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit (observe_call _ _ _ Here (or_intror eq_refl)))as[(lo & hi & _ & Sp & Bound)(hp & fp & sp & Ptr & Ordered)].
assert(Arenas:decoder_entry_room(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_ & S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as <-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:decoder_record_sites(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=guest_table) by exact(path_code _ _ (proj1 M) _ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(initialized_decoder_field_width start u field_state site xs _ ls rt i e val (proj1 M)
(installed_root_constants input ctxt s0 k D) All Here Enter Seen Read). }
unfold tracked_word in *;rewrite(decoder_entry_frame start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member (proj1 witness_nibble_key) _ _ _ _ C (proj2 witness_nibble_key) At))as G.
apply(witness_nibble_frame st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Q4b.

Module QZU.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcJ QbBx QgU QbU Qap QhY Qjr QhL Qnd QcB Qan Qac Qah Qay Qbc QJ Qaf QG Qlk Qao QcH Qa1 Qie QN QT Qit Qkr QbV Qax Qp1 Qad Qae QQ QaN Qcb Qhe Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Example cache_init_workspace_checks:
forallb(excluded_entry state_init_mark before_database_calls)(functions guestAst)=true /\
forallb(excluded_entry state_init_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma before_cache_init {F} a b(s u:state 64 F)p:
code s=guest_table ->state_init_mark(Seq a b)=false ->
excludes_site state_init_mark before_database_calls a=true ->state_init_mark p=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path.
destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 cache_init_workspace_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.

Theorem state_init_cache_workspace_order_with_startup_nibble {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (function_body guestFn_state_init)u ->
exists ws,heap_ptr_at u ws /\w2n sponge_frontier<=w2n ws /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\
FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n ws /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n nib+64<=w2n digits)).
Proof.
intros M Base Visit;pose proof state_init_signature as Mark.
destruct(reach_first _ _ _ _ Visit)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))
entry (function_body guestFn_state_init) u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(before_cache_init first_initializer _ entry u _ (proj1 M0) eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0)as Ma.
pose proof(first_initializer_arenas entry a M0 Base Mem)as Aa.
destruct(before_cache_init sha_start _ a u _ (proj1 Ma) eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(before_cache_init sponge_start _ b u _ (proj1 Mb) eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb)as Mc.
assert(SpongeTail:reached after_sponge_startup c (function_body guestFn_state_init)u)by exact T3.
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge)as Floor.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
assert(NoInit:forall p s args,reached after_sponge_startup c p s ->calls_here p(strlit "mem_init")args ->False).
{ intros p s args Site Here;pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Mc) Early Site)as No.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier)(proj1 Mc) NoInit
state_init_mark (proj2 cache_init_workspace_checks) Marks Pure Floor _ u SpongeTail Mark)as(ws & W & WLo & Wh).
destruct(before_cache_init mpt_ssz_start _ c u _ (proj1 Mc) eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(mapped_preserved _ _ _ _ Ssz Mc)as Md.
destruct(before_cache_init mpt_start _ d u _ (proj1 Md) eq_refl eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall p(x y:state 64 F),arena_check checkpoint_env p=true ->
mapped x ->guest_arenas x ->evaluate(p,x)=(None,y) ->guest_arenas y).
{ intros p x y Safe Map A Run;exact(arena_check_sound _ checkpoint_env_sound p Safe x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha)as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac Ssz)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt)as(out & _ & Stable).
destruct(Stable state_init_mark (proj2 cache_init_workspace_checks) _ u T5 Mark)as(Val & q & Q & Bound & Max).
change(heap_ptr_at u q)in Q;unfold heap_ptr_at in Q,W;rewrite W in Q;injection Q as <-.
assert(Startup:startup_mpt_state start=e).
{ unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];
rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;reflexivity. }
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
assert(Nibble:exists nib,FLOOKUP(globals e)nibble_key=Some(ValWord nib) /\allocated_through(w2n nib+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))
by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Run). }
destruct mpt_scratch_checks as(_ & _ & Excluded & Clean & Checked & NoHeapWrites).
exists ws;split;[exact W|split;[exact WLo|split]].
- intros key Name;rewrite Startup in Name.
destruct mpt_index_checks as(Keep & Safe & _).
pose proof(proj2(reached_keeps_key _ _ Keep _ _ _ _ (proj1 Me) Safe T5))as Same.
rewrite Same,Name in Val;injection Val as <-;exact Bound.
- destruct Nibble as(nib & Binding & NibFloor).
destruct nibble_key_checked as(NibClosed & After & _).
exists nib;split;[now rewrite Startup|split].
{ rewrite(proj2(reached_keeps_key _ _ NibClosed _ _ _ _ (proj1 Me) After T5));exact Binding. }
split.
+ assert(NoMemInit:forall p s args,reached after_mpt_startup e p s ->calls_here p(strlit "mem_init")args ->False).
{ intros p s args At Call.
pose proof(excluded_reach _ _ Excluded _ _ _ _ (proj1 Me) Clean At)as No.
destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate No. }
destruct(runtime_heap_floor after_mpt_startup e(w2n nib+64)(proj1 Me) NoMemInit
state_init_mark (proj2 cache_init_workspace_checks) Checked NoHeapWrites NibFloor _ u T5 Mark)
as(last & Here & Lo & _).
change(heap_ptr_at u last)in Here;unfold heap_ptr_at in Here;rewrite W in Here;injection Here as <-;exact Lo.
+ intros digits H.
rewrite Startup in H;unfold heap_ptr_at in H.
destruct NibFloor as(front & NibHeap & NibSpace & _).
rewrite H in NibHeap;injection NibHeap as <-;exact NibSpace.
Qed.

Theorem state_init_cache_workspace_order_with_nibble {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (function_body guestFn_state_init)u ->
exists ws,heap_ptr_at u ws /\w2n sponge_frontier<=w2n ws /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\
FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n ws).
Proof.
intros M Base Visit;destruct(state_init_cache_workspace_order_with_startup_nibble start u M Base Visit)
as(ws & Heap & Sponge & Key & nib & Nib & Local & Space & Earlier).
exists ws;split;[exact Heap|split;[exact Sponge|split;[exact Key|]]].
exists nib;exact(conj Nib(conj Local Space)).
Qed.
End QZU.

Module QjM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZU Qcb Qhe QhY QcJ Qbr Qbb QdU QeG QbN QQ QG Qaf QJ QN QT Qak Qav Qah QeJ Qcz Qau Qao Qac Qaa Qay QaV Qbm Qa1.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example state_init_keeps_nibble_pointer:
keeps_key nibble_key after_mpt_calls(function_body guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_attempt_nibble_origin input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->
FLOOKUP(globals st)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Site.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>discard "state_init" state_setup_args)by(vm_compute;discriminate);exfalso;apply N;exact Bad. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some(
[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))
by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Returned). }
destruct(state_init_cache_workspace_order_with_nibble start _ M (declaration_base _ _ _ D) At)
as(_ & _ & _ & _ & (nib & Startup & Binding & _)).
change(FLOOKUP(globals last)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
pose proof(run_keeps_key _ _ (proj1 nibble_key_checked) (function_body guestFn_state_init,set_locals ls(dec_clock pre))
C state_init_keeps_nibble_pointer _ _ Run)as Keep.
exact(eq_trans Keep(eq_trans Binding(eq_sym Startup))).
Qed.

Theorem initialized_system_nibble_origin input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Root Later.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _
(path_code _ _ C _ _ Visit) Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Visit).
Qed.
End QjM.

Module QqA.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbhe QcJ Qap Qdn Qar Qbj Qad Qcb.

Open Scope N_scope.

Definition registered_witness_layout {F}(start s:state 64 F) ws lo hi:Prop:=
w2n sponge_frontier<=hi /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=hi) /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=hi) /\
(forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=hi) /\
(forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=hi) /\
exists tab arr count,memory s ws=panSem.Word tab /\w2n arr+16*count<=w2n ws /\
protected_registered_database s ws tab arr hi count lo hi.

Theorem registered_witness_layout_frame {F}(start s t:state 64 F) ws lo hi:
registered_witness_layout start s ws lo hi ->
memaddrs t=memaddrs s ->be t=be s ->memory t ws=memory s ws ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory t a=memory s a) ->
registered_witness_layout start t ws lo hi.
Proof.
intros(Sp & Key & Digits & Nibbles & Hash & tab & arr & count & Pointer & Extent & Registry) Dom Byte Saved Words.
split;[exact Sp|split;[exact Key|split;[exact Digits|split;[exact Nibbles|split;[exact Hash|]]]]].
exists tab,arr,count;split;[now rewrite Saved|split;[exact Extent|]].
exact(protected_registered_database_frame s t ws tab arr hi count lo hi Registry Dom Byte Words).
Qed.

Lemma witness_cache_record_before_heap {F}(s:state 64 F) hp ws item:
witness_storage_cache s hp ws item ->w2n ws+8<=w2n hp.
Proof.
intros(_ & _ & _ & Earlier & Ready).
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header));lia.
Qed.
End QqA.

Module QvF.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QjM QcJ Qcb Qb6 Qe3 Qff QaN Qai QaP QG Qaf QJ QN QT Qad Qae Qap Qaa.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Definition older_witness_word {F}(start:state 64 F) (ceiling a:word 64):=
w2n sponge_frontier<=w2n a /\ w2n a+8<=w2n ceiling /\
exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n a.

Lemma older_witness_word_min {F}(start:state 64 F)ceiling a:
older_witness_word start ceiling a ->88<=w2n a.
Proof.
intros(Sponge & _);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia.
Qed.

Theorem returning_witness_keeps_older_word input ctxt s0 k sys en last lower base ceiling a ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n ceiling<=w2n base ->
older_witness_word start ceiling a ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
memory last a=memory en a.
Proof.
intros D start Sys Visit Prior Saved H Max Fit (Sponge & Low & (nib & Startup & Room)) Run Cut.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(path_code _ _ C _ _ At)as Ce.
assert(Ptr:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(initialized_system_nibble_origin input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
apply(witness_word_kept en last a ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib a lower ret
D At H Max ltac:(lia) Ptr Room Sponge Prior Saved Run Cut).
Qed.

Import Qac QqA.

Definition witness_older_frame {F}(start s t:state 64 F) ceiling:Prop:=
memaddrs t=memaddrs s /\be t=be s /\
forall a,older_witness_word start ceiling a ->memory t a=memory s a.

Lemma witness_older_frame_trans {F}(start s t u:state 64 F) ceiling:
witness_older_frame start s t ceiling ->witness_older_frame start t u ceiling ->
witness_older_frame start s u ceiling.
Proof.
intros(D1 & B1 & W1)(D2 & B2 & W2);split;[now rewrite D2|split;[now rewrite B2|]].
intros a Guard;now rewrite W2,W1 by exact Guard.
Qed.

Lemma witness_older_frame_state {F}(start s t:state 64 F) ceiling:
state_frame t=state_frame s ->witness_older_frame start s t ceiling.
Proof.
intros E;split;[exact(f_equal (@memaddrs _ _)E)|split;[exact(f_equal (@be _ _)E)|]].
intros a _;exact(f_equal(fun x=>memory x a)E).
Qed.

Lemma witness_older_frame_words {F}(start s t:state 64 F) ceiling:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n ceiling ->memory t a=memory s a) ->
witness_older_frame start s t ceiling.
Proof.
intros Dom Byte Words;split;[exact Dom|split;[exact Byte|]].
intros a Guard;exact(Words a (older_witness_word_min start ceiling a Guard)(proj1(proj2 Guard))).
Qed.

Theorem witness_older_frame_preserves_layout {F}(start s t:state 64 F) ceiling ws lo hi:
witness_older_frame start s t ceiling ->registered_witness_layout start s ws lo hi ->
w2n ws+8<=w2n ceiling ->hi<=w2n ws ->
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib)) ->
registered_witness_layout start t ws lo hi.
Proof.
intros(Dom & Byte & Words)Layout Space Upper(nib & Binding).
pose proof Layout as(Sponge & _ & _ & Nibble & _).
pose proof(Nibble nib Binding)as Room.
refine(registered_witness_layout_frame start s t ws lo hi Layout Dom Byte _ _).
- apply Words;split;[lia|split;[exact Space|exists nib;split;[exact Binding|lia]]].
- intros a Above Below;apply Words;split;[lia|split;[lia|exists nib;split;[exact Binding|lia]]].
Qed.
End QvF.

Module QI1.
Import Qas.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import Qcm.
Import QES Qyy Qe3 Qff Q4b QhD Qe2 Qam.
Definition dispatch_recipient_word {F}(en:state 64 F)(msg a:word 64):=contained_word msg 176 a \/(scratchStart<=w2n a /\dispatch_order en a).
Lemma forget_recipient_order {F}(en:state 64 F)msg a:dispatch_recipient_word en msg a ->message_external_word msg a.
Proof. intros[O|(H & _)];[now left|now right]. Qed.
Lemma dispatch_witness_table_word input ctxt s0 k sys dispatch en last lower bs tx msg fence first owns rv a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
message_tables_owning en bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->dispatch_recipient_word dispatch msg a ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last a=memory en a.
Proof.
intros D start Sys Active Site U P (hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & _) Floor Obs Run Time.
pose proof(reached_trans _ _ _ _ _ _ Active Site)as W;pose proof(reached_trans _ _ _ _ _ _ Sys W)as Root.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys W)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Obs as[(L & End)|(High & Order)].
- apply(witness_word_kept en last a rv (path_code _ _ C _ _ Root));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D Root Hp Hi ltac:(lia) Nib);try assumption;lia.
- apply(dispatch_witness_mark_cell input ctxt s0 k dispatch en last rv nib a D (reached_trans _ _ _ _ _ _ Sys Active) Site High Order Nib);[change(w2n hp<=scratchStart)in Hi;lia|exact Run].
Qed.
Import QvF Qbd.
Theorem dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning last bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory last a=memory st a) /\
(forall a,older_witness_word start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv LocalSite (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[|split;intros a _;change(memory(state_frame last)a=memory st a);now rewrite Eq].
change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:message_tables_owning en bs tx msg fence first owns)by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(owned_mark_message_block_read_words en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
assert(Gw:message_tables_owning before bs tx msg fence first owns)by(change(message_tables_owning(state_frame before) bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(reached_return_time _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(owned_message_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,framed_table_word owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(state_frame last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(state_frame before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(state_frame en)a=memory st a);now rewrite Entry. }
split.
+ intros a Obs;apply Chain.
* exact(proj1(message_external_region en bs tx msg fence first owns a MarkG
(Cover _ _ (or_intror(conj eq_refl eq_refl))) (forget_recipient_order _ _ _ Obs))).
* exact(dispatch_witness_table_word input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a
D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+ intros a Older;apply Chain.
* left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
-- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ Older);pose proof(proj1(proj2 Older));lia.
* pose proof Gw as(hp & old & fresh & warm & Hp & _ & Max & BsFit & TxFit & Fence & Message & Header & _).
exact(returning_witness_keeps_older_word input ctxt s0 k sys before done_ lower hp bs a rv
D Sys SysW U P Hp Max ltac:(lia) Older Read ltac:(lia)).
Qed.
Theorem dispatch_block_lookup_words input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning last bs tx msg fence first owns /\forall a,dispatch_recipient_word dispatch msg a ->memory last a=memory st a.
Proof.
intros D start Sys At Visit U P Group Floor Addr Fit Query Run Time.
destruct(dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv
D Sys At Visit U P Group Floor Addr Fit Query Run Time)as(Post & Keep & _).
exact(conj Post Keep).
Qed.
End QI1.

Module QUO.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaL QJ Qat QN Qaf Qdp QaA Ql6 Qhk Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import QafU QdP Qfx Qae Qw0 QaN Qad Qan Qaf.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Import Qajw Qakc QAn.
Local Opaque guestAst guest_table tx_heap_env.
Import Qakd.
Definition matched_account_return {F} root(start result lookup:state 64 F):=exists get final acc args ls value,
reached root start (function_body guestFn_get_account)get /\evaluate(function_body guestFn_get_account,get)=(Some(panSem.Return acc),final) /\
extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock get))=(Some(panSem.Return value),result) /\state_frame lookup=state_frame final.
Lemma ext_return_code_link {F} root (start ex ef:state 64 F) target ev:
reached root start ext ex ->code ex=guest_table ->has_word ex(strlit "addr")target ->
evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->
exists mark after result val lookup codefin cv,has_word mark(strlit "addr")target /\state_frame mark=state_frame ex /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\reached root start opttail after /\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup /\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
has_word lookup(strlit "addr")target /\state_frame ef=state_frame codefin /\matched_account_return root start result lookup /\
(forall low,mapped ex ->allocated_through low(globals ex) ->allocated_through low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->
code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & acc & endget & endext & A & L & GetAt & Get & Post & Tail & ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in * end.
assert(B:has_word get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(function_body guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args & pc & ls & rt & v & z & last & Args & Lk & OptAt & Body & _).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in * end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(after & Mark & OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
assert(Ac:has_word caller(strlit "addr")target)by(unfold caller,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual & f & locs & sh & cv & fin & lastc & Ar & Look & CodeAt & Code & TailAt & TailEnd & TailExit).
assert(Cc:code caller=guest_table)by(change(code endget=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller (panLang.Load One(panLang.Op asm.Add [Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as <-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(direct_return_frame _ _ _ _ TailEnd);reflexivity. }
split.
{ exists get,endget,acc,[ValWord target];eexists;exists v;split;[exact GetAt|split;[exact Get|split;[exact Original|split;[exact Lookup|split;[exact OptBody|reflexivity]]]]]. }
split.
{ intros low M Floor;exact(tx_heap_env_sound low (strlit "get_account") account_heap_checked _ _ _ _ FirstLookup (dec_clock ex) endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(optional_return_block_slice get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(optional_return_memory_frame get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(code_row_from_account_return get endget hp acc M H Fit Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry owner tab stop O T Row).
Qed.
End QUO.

Module Qa8b.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QYk.
Import QmH QhP QaK.
Import QG6 QagD Qs6 QaFs.
Definition guarded_delegation(p:prog 64):=match p with
|If _ (Seq (Call _ f _) _) Skip=>bool_decide(f=strlit "set_delegation")|_=>false end.
Example empty_depth_plan:invariant_check(fun p=>pure_statement p||guarded_delegation p)
(fun f=>bool_decide(f=strlit "prepare_dispatch"))depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delegation_arm_preserves {F}(en:state 64 F) (P:state 64 F->Prop)p:
(forall s site,reached depth_prepare en site s ->delegation_site site=false) ->
guarded_delegation p=true ->preserves_phrase depth_prepare en P p.
Proof.
intros Never Checked;unfold guarded_delegation in Checked;solve_mark_match Checked;apply bool_decide_spec in Checked;subst.
intros s r t At Prior Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
match type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[w]| |]|]eqn:G end;try solve[injection Run as _ <-;exact Prior].
destruct(negb(bool_decide(w=n2w 0)))eqn:Choice in Run.
- exfalso;lazymatch type of At with reached _ _ (If ?g ?yes ?no) _=>pose proof(branch_run g yes no s w G)as Step end;rewrite Choice in Step;cbn in Step.
pose proof(reached_child _ _ _ _ _ _ At Step)as Arm.
lazymatch type of Arm with reached _ _ (Seq ?a ?b) ?u=>pose proof(reached_child _ _ _ _ _ _ Arm (seq_left_run a b u))as Call end.
pose proof(Never _ _ Call)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as _ <-;exact Prior.
Qed.
Theorem empty_depth_preserves {F}(en:state 64 F) ev msg te (P:state 64 F->Prop) r t:
(forall s t,memory_globals t=memory_globals s ->P s ->P t) ->
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word(n2w 0) ->
(forall entry,reached depth_prepare en dispatch_body entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->
gas_cell entry ev 112=panSem.Word msg ->P entry ->forall out fin,evaluate(dispatch_body,entry)=(out,fin) ->
finish_or_error out ->P fin) ->
evaluate(depth_prepare,en)=(r,t) ->finish_or_error r ->P en ->P t.
Proof.
intros Same M Ev Fr Cells V Ext Link Zero Data Run Flow Init.
assert(De:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(fun s site=>empty_depth_no_delegation en s ev msg te site (proj1 M) Ev De V Link Zero)as Never.
assert(Auth:dispatch_prefix_frame en(ev+n2w 112)%w depth_authorizations).
{ apply(authorization_message_cell en ev msg M Ev Cells V Ext (proj1 Fr)).
intros p s args b ls rt At Here;pose proof(Never _ _ At)as N.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate N. }
assert(Keep:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound _ _ P Same _ _ _ _ _ empty_depth_plan).
- intros p Q;apply orb_true_iff in Q as[Pure|Arm];[|exact(delegation_arm_preserves en P p Never Arm)].
intros s out z At Prior E _;exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z out (path_code _ _ (proj1 M) _ _ At) E) Prior).
- intros site f args Q Here;apply bool_decide_spec in Q;subst f.
intros s b ls rt o z At Prior Enter E Good;pose proof Enter as(vs & Args & L & _).
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(path_code _ _ (proj1 M) _ _ At)Fn L)as ->.
assert(Root:reached depth_prepare en dispatch_body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[apply(called_run _ _ _ _ _ _ _ Enter)|apply(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 M) depth_keeps_active At))as G.
exact(Data _ Root (eq_trans G Ev) (original_dispatch_message en s ev msg site args (proj1 M) V Auth At Here)(Same s (set_locals ls(dec_clock s)) eq_refl Prior)o z E Good). }
apply(Keep _ r _ (reached_root _ _) Init Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
End Qa8b.

Module QKw.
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
Import QG QT QN QJ Qaf Qab QQ Qak Qav QbS QeQ Qu0 QUl Qrj Qai QbN Qax Qih Qv5 Qc7 QeC QR0 Qjo QbL QY Qbm Qcv Qyr QU QZ QaS Qbn QkN Qev.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qaq Qg8.
Import QasT QaK Qac QaDH Qao Qcy QgH.
Lemma preparation_open_field_path {F}(start s:state 64 F):code start=guest_table ->
reached QG.entry_call start preparation s ->
exists en z msg ret,reached QG.entry_call start frame_open_body en /\
has_word en(strlit "msg")msg /\has_word en(strlit "kind")(n2w 0) /\has_word s(strlit "msg")msg /\
evaluate(frame_open_body,en)=(Some(panSem.Return ret),z) /\state_frame s=state_frame z /\clock s=clock z.
Proof.
intros C R.
destruct preparation_origins as(_ & B & D).
destruct checked_child_restore_parents as(_ & _ & _ & _ & _ & _ & _ & _ & A).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl)as(u & Ready & Step).
unfold Qbm.after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
match goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>exists en,z,m,rv end.
split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|].
split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|auto]]].
Qed.
Import Qi7 QdT QbE.
Theorem initialized_preparation_heap input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->active_child s child ->
exists en msg,reached QG.entry_call start frame_open_body en /\has_word en(strlit "msg")msg /\
gas_cell s child 112=panSem.Word msg /\w2n msg+176<=scratchStart /\
(forall a,w2n a<scratchStart ->memory s a=memory en a).
Proof.
intros D start U P At Time Active.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(preparation_open_field_path start s C At)as(en & z & msg & ret & Open & Msg & Kind & Arg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P At Time)as(m & Arg' & Ext);unfold has_word in Arg,Arg';rewrite Arg in Arg';injection Arg' as <-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(opening_uses_clock en z _ Run)as Tick.
destruct(opening_entry_arenas start en (lower+1) M B U P Open ltac:(lia))as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L;destruct(gas_cell en msg 40)as[g]eqn:G;destruct(gas_cell en msg 48)as[bank]eqn:Bank.
pose proof(returned_frame_open_length en z parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Len.
destruct(frame_open_disjoint_memory en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap) Room L Len G Bank Run)as(f & _ & _ & Ef & _ & Field & _).
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "evm_empty") D Open ltac:(cbn;auto))as Empty.
destruct(opening_heap_frame en z parent(n2w 0)msg hp fp sp ret Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Len Ev Cur Kind Msg Run)as(_ & Keep & _).
unfold active_child in Active;rewrite(f_equal (@globals _ _) End:globals s=globals z),Ef in Active;injection Active as <-.
exists en,msg;split;[exact Open|split;[exact Msg|]].
rewrite(f_equal (@memory _ _) End:memory s=memory z);split;[unfold gas_cell;now rewrite(f_equal (@memory _ _) End:memory s=memory z)|auto].
Qed.
Theorem initialized_preparation_field input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->active_child s child ->
exists msg,gas_cell s child 112=panSem.Word msg /\w2n msg+176<=scratchStart.
Proof.
intros D start U P At Time Active.
destruct(initialized_preparation_heap input ctxt s0 k s child lower D U P At Time Active)as(en & msg & _ & _ & V & Ext & _).
exists msg;auto.
Qed.
End QKw.

Module Qam3.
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
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.

Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Local Opaque evaluate.
Import Qmy.


Import QhG.

Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import QcY QP6 Qk1 QQ Qkc QJj Qzo.
Import Qca Qg8 Qd6 QbL.
Import QP7 QbV Qat QaB.
Import Qaqc Q4H.
Theorem heap_message_record_layout {F} (s t:state 64 F) parent kind msg ret :
mapped s ->guest_arenas s ->w2n msg+176<=scratchStart -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\gas_cell t child 112=panSem.Word msg /\scratchStart<=w2n rec /\(rec+n2w 16)%w<>(msg+n2w 48)%w.
Proof.
intros Map Arenas Range Ev Cont K Msg E.
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_publishes_message entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:guest_arenas v) by exact(frame_new_keeps_arenas entry u _ Map Arenas New Logic.I).
destruct(frame_open_tail_record_floor v z child parent kind msg ret Cv Av Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New))
as(ptr & Cur & Floor);try exact Ch;try exact Tail;try solve[unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
destruct(frame_open_publishes_message s _ parent kind msg ret Map Ev Cont K Msg E) as(actual & record & Eq & Act & Active & Gap & Geom & Stored).
rewrite Result in Eq;injection Eq as <-;change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord record)) in Active;
rewrite Cur in Active;injection Active as <-.
exists child,ptr;split;[exact Result|split;[exact Act|split;[exact Cur|split;[exact Gap|split;[exact Geom|split;[exact Stored|]]]]]].
split;[exact Floor|].
intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by(unfold scratchStart in Range,Floor;pose proof(proj1 Geom);change(dimword 64) with 18446744073709551616 in *;lia);lia.
Qed.
End Qam3.

Module Qbma.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.




Import QaaW.

Import QaK QhP QhD QavT.
Import Qayd QMp Qh1.


Import Qqz QvA Qb5 QeQ QrM.
Import QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL.
Import QpP QoB.
Import Qak Qao.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import Qe2 QPi QKS.
Import Qly.
Import QtR Qnh Qo8.
Import QBN QBO.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QPj QaFs Q4T Qanf QagD.
Import QG6 Q3S Qj8 QN5 QaHK Qax.
Import QabQ Qjw Qp8 Qm2.
Import Qai QbN Qeq Q9F Qd6 QcX Qcc.
Import Qa8b Qca QaG Qs6 QH7.
Import QaP Qco QaA Qem QaL Qyr QRH Qv5 QKw QasT Qam3 QgC Qb7 QgN Qaa.
Theorem reached_preparation_record_floor input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
destruct(heap_message_record_layout op z parent(n2w 0)msg ret (path_mapped _ _ _ _ M Open) Arena Ext Ev Cur K Arg Run)as(ch & rec & _ & _ & R & _ & _ & _ & Low & _).
exists rec;rewrite(f_equal (@globals _ _) End:globals s=globals z);auto.
Qed.
End Qbma.

Module QaSI.
Import Base.
Import panLang.
Import panSem panProps.
Import Qbc QcR QJ Qbt Qag.

Open Scope N_scope.

Theorem reached_ordinary_while_entries {F}(root:prog 64)(start:state 64 F)
(P:state 64 F->Prop) g b:
(forall s t,memory_globals t=memory_globals s ->P s ->P t) ->
ordinary_with_bytes b=true ->preserves_phrase root start P b ->
forall s q t,reached root start (While g b)s ->P s ->reached(While g b)s q t ->
exists head,reached root start (While g b)head /\P head /\
((q=While g b /\t=head) \/
(reached root start b(dec_clock head) /\P(dec_clock head) /\reached b(dec_clock head)q t)).
Proof.
intros Same Ordinary Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> q t Head Live At.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & u & Edge & Within)].
- exists s;repeat first[assumption|reflexivity|left|split].
- inversion Edge;subst.
+ exists s;split;[exact Head|split;[exact Live|right]].
exact(conj(reached_child _ _ _ _ _ _ Head Edge)
(conj(Same s (dec_clock s) eq_refl Live) Within)).
+ assert(StepBody:reached root start b(dec_clock s)).
{ eapply reached_child;[exact Head|eapply while_body_run;eassumption]. }
assert(Initial:P(dec_clock s))by exact(Same s (dec_clock s)eq_refl Live).
assert(Iteration:evaluate(b,dec_clock s)=(None,u)).
{ match goal with Run:evaluate(b,dec_clock s)=(?result,u),
Next:?result=None \/?result=Some Continue|-_ =>
pose proof(byte_flow_sound b Ordinary _ _ _ Run)as Outcome;
destruct Next as[-> | ->];[exact Run|contradiction]
end. }
assert(Decrease:clock u<clock s).
{ pose proof(evaluate_clock _ _ _ _ Iteration)as Le;change(clock u<=clock s-1)in Le;lia. }
exact(IH (clock u) Decrease u eq_refl q t (reached_child _ _ _ _ _ _ Head Edge)
(Body _ _ _ StepBody Initial Iteration Logic.I)Within).
Qed.
End QaSI.

Module QasV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaM Qay Qbc Qbq.
Import QcR Qbt QaSI QeY Qag Qan Qa5.
Section Prefix.
Variables (mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint reached_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else match p with
|Dec _ _ _ b=>reached_prefix_check b
|Seq a b=>reached_prefix_check a &&reached_prefix_check b &&(excludes_site mark allow b ||invariant_check leaf callee a)
|If _ a b=>reached_prefix_check a &&reached_prefix_check b
|While _ b=>reached_prefix_check b &&ordinary_with_bytes b &&invariant_check leaf callee b
|DecCall _ _ f _ b=>allow f &&(excludes_site mark allow b ||callee f) &&reached_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Theorem reached_prefix_sound p:reached_prefix_check p=true ->forall s q t,code s=guest_table ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[reached_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try exact Init;
pose proof(child_code _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st (set_var m val st) eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(excluded_reach mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(invariant_check_sound root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix & Ordinary) & Body).
destruct(reached_ordinary_while_entries root start P e p same Ordinary
(invariant_check_sound root start P same leaf callee leaves calls _ Body) st site fin Root Init At)
as(head & AtHead & Live & [(_ & ->)|(BodyAt & BodyLive & InBody)]).
+ exact Live.
+ assert(StartCode:code start=guest_table)by(rewrite <-(reached_code _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _ (path_code _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst [handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Effect) & Rest);inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(excluded_reach mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls (DecCall m (shape_of val) m0 l x) m0 l Paid (conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End QasV.

Module Qaer.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD.
Import QasV QaFs Qbh Qae Qad.




Definition warm_prefix_queries:=List.map strlit ["get_pre_state_account";"is_account_alive";"ext_code_of"].
End Qaer.

Module QaxQ.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.




Import QaaW.

Import QaK QhP QhD QavT.
Import Qayd QMp.


Import Qqz QvA Qb5 QeQ QrM.
Import QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL.
Import QpP QoB.
Import Qak Qao.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QhG QGR Q2e Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import Qe2 QPi QKS.
Import Qly.
Import QtR Qnh Qo8.
Import QBN QBO.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 Qn4.
Import QPj QaFs Q4T Qanf QagD.
Import QG6 Q3S Qj8 QN5 QaHK Qax.
Import QabQ Qjw Qp8 Qm2.
Import Qai QbN Qeq Q9F Qd6 QcX Qcc.
Import Qa8b Qca QaG Qs6 QH7.
Import QaP Qco QaA Qem QaL Qyr QRH Qv5 QKw QasT Qam3 QgC Qb7 QgN Qaa.
Import Qbma QaoB Qcr Qe8 Qqk QcU Qh1 Qap.
Import Qbh Qae Qad Qqv QGk Qcb Qnq.
Import Qaer Qh8.
Definition warm_set_site(p:prog 64):=match p with
|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "htab_set")&&matches_table warm_addresses xs
|_=>false end.
Definition prior_query_members:=Eval vm_compute in grow_preparation 16 warm_prefix_queries.
Definition prior_query_name(f:funname):=existsb(fun g=>bool_decide(f=g)) prior_query_members.
Definition prior_query_check f:=prior_query_name f &&match FLOOKUP guest_table f with
|Some(_,(p,_))=>invariant_check pure_statement (call_frame_check heap_query fixed_buffer 16 15)p
|None=>false end.
Example prior_query_writers:forallb prior_query_check warm_prefix_queries=true /\
forallb(excluded_entry warm_set_site prior_query_name)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End QaxQ.

Module QazQ.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.




Import QaaW.

Import QaK QhP QhD QavT.
Import Qayd QMp.


Import Qqz QvA Qb5 QeQ QrM.
Import QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL.
Import QpP QoB.
Import Qak Qao.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QhG QGR Q2e Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import Qe2 QPi QKS.
Import Qly.
Import QtR Qnh Qo8.
Import QBN QBO.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 Qn4.
Import QPj QaFs Q4T Qanf QagD.
Import QG6 Q3S Qj8 QN5 QaHK Qax.
Import QabQ Qjw Qp8 Qm2.
Import Qai QbN Qeq Q9F Qd6 QcX Qcc.
Import Qa8b Qca QaG Qs6 QH7.
Import QaP Qco QaA Qem QaL Qyr QRH Qv5 QKw QasT Qam3 QgC Qb7 QgN Qaa.
Import Qbma QaoB Qcr Qe8 Qqk QcU Qh1 Qap.
Import Qbh Qae Qad Qqv QGk Qcb Qnq.
Import Qaer Qh8.
Import QaxQ.
Section Prewarm.
Context {F:Type}(en:state 64 F)(a:word 64)(initial:word_lab 64).
Hypothesis C:code en=guest_table.
Hypothesis Spatial:forall site st leaf ys b l sh,reached dispatch_body en site st ->
calls_here site leaf ys ->fixed_buffer leaf=true ->QJ.entry_call st leaf ys b l sh ->
table_writes_separate b(set_locals l(dec_clock st))a.
Hypothesis Semantic:forall site name ys,heap_query name=true ->calls_here site name ys ->warm_set_site site=false ->
preserves_invocation dispatch_body en (tracked_word a initial)site name ys.


End Prewarm.
End QazQ.

Module QayG.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD.
Import QasV QaFs Qbh Qae Qad.
Import Qaer QZ.
Lemma fee_outside_offsets {F}(s:state 64 F) f args b ls rt ev addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->fee_entry f=true ->
QJ.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true) by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(excluded_body foreign_fee_store fee_member fee_store_table s f args b ls rt C Enter Member) as Region.
assert(NoChange:keeps_key(strlit "ev")leaves_active b=true).
{ apply(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ C Enter).
unfold fee_entry in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s)) in *;split.
- intros a e q dst v At D V;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Check.
change(negb(fee_store_ok a e)=false) in Check;apply Bool.negb_false_iff in Check.
destruct(actual_fee_store a e Check) as(i & I & -> & Sc);destruct(scalar_rhs_value _ _ _ Sc V) as(w & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C NoChange At)) as G.
rewrite(gas_address_eval q _ ev i (eq_trans G Ev)) in D;injection D as <-;split;[|exact Logic.I].
exact(Below i I).
- intros a e q dst At;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Bad;discriminate Bad.
Qed.
End QayG.

Module Qarb.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD Qcr Qe8 Qqk Qal5 Qa5 Qbs Qab6 QpH QaoQ QhD Qaou.
Import QaoB QazQ QaxQ Qaer QayG.
Import Qez Qmw Qbx Qfx QaT.
Theorem reached_empty_sender_high input ctxt s0 k s t addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start empty_sender_call s ->scratchStart<=w2n addr ->evaluate(empty_sender_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start Root Floor Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
destruct(returning_local_call s t (Some(strlit "a")) _ _ Run)as(p & l & sh & v & z & Enter & Body & Exit & _).
pose proof Enter as(args & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals l(dec_clock s))in *.
assert(At:reached QG.entry_call start(function_body guestFn_acct_empty)en)by(eapply reached_child;[exact Root|eapply called_run;exact Enter]).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Body)as(vs & b & ls & rt & val & mid & last & A & L & Re & Make & _ & Tail & Close).
lazymatch type of A with extra.OPT_MMAP _ ?xs = _=>assert(Site:calls_here (function_body guestFn_acct_empty)(strlit "acct_new")xs)by(split;reflexivity) end.
lazymatch type of Site with calls_here _ _ ?xs=>assert(Entry:QJ.entry_call en(strlit "acct_new")xs b ls rt)end.
{ exists vs;split;[exact A|split;[exact L|eapply returned_bind_has_clock;exact Body]]. }
assert(G:global_word start(strlit "empty_trie_root"))by(change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
pose proof(account_constructor_writes start en _ _ b ls rt addr M (declaration_base _ _ _ D) G At Site Entry Floor)as Foot.
assert(Ce:code en=guest_table)by exact C.
pose proof(run_memory_cell _ (set_locals ls(dec_clock en))addr Ce Foot (_,_) (reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ Ce Entry) _ _ Make)as Keep.
change(memory(state_frame t)addr=memory s addr);rewrite Exit,Close,(direct_return_frame _ _ _ _ Tail);exact Keep.
Qed.
End Qarb.

Module QIu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qba Quy Qpi Qes Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qq5 Qw0 Qcy QbQ QaA QaN.
Import Qah Qmw QAn QU9 QTX Qek QdS.
Import Qqg.
Import SourceSemantics Parameters.
Import Qaf QG Qav QJ QQ Qac Qarb Qfx Qbt.
Theorem reached_optional_return_high input ctxt s0 k s t ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall a,scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros D start Site Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Site)as Cs;rewrite get_account_shape in Site,Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Run)as(args & pc & ls & rt & val & z & last & A & L & _ & Get & Post & Tail & Final).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite Cs in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]];intros a High.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
change(memory(state_frame t)a=memory z a);rewrite Final,(direct_return_frame _ _ _ _ End).
destruct(if_or_skip _ _ _ _ Test)as[(flag & V & Nonzero & Call)| ->];[|reflexivity].
assert(Guard:reached QG.entry_call start(If empty_sender_test empty_sender_call panLang.Skip)b)by(eapply reached_child;[exact Post|apply seq_left_run]).
assert(Active:reached QG.entry_call start empty_sender_call b).
{ eapply reached_child;[exact Guard|];pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b flag V)as Choice.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Choice]. }
exact(reached_empty_sender_high input ctxt s0 k b u a D Active High Call).
Qed.
End QIu.

Module QTb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq Qax.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qit Qkr QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe9 QgY Qoi Qbh.
Import QN QJ QbH Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qnd QaP Ql4 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgg QuT Qn2.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe2 QrI Qbm QaV Qat.
Import panLang.
Import QhN Qao5 QnX Qa3 QgH Qbn.
Import Qaw4.
Import QaAH QtR.
Import SourceSemantics.
Import Qao QY Qce Qbv QaS QaoB QMp QdU Qbb Qcb Qhe Qpg Qab QIz Qqv QcU.
Import Qai.

Import Qb6 Qe3 QdP Qb8y QaBE QaBD Qs2 Qah.

Local Opaque guestAst guest_table.
Import Qia QAn QU9 QTX Qff Qcg Qbb Qdc.
Import Qqg.
Import QaOT QIR Qe4 QWA QEk Qxp.
Import Qac QaY.
Import QUO QIu QhD.
Lemma matched_account_return_mark input ctxt s0 k root rootst result lookup addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root rootst ->matched_account_return root rootst result lookup ->scratchStart<=w2n addr ->memory lookup addr=memory result addr.
Proof.
intros D start Root (get & final & acc & args & ls & value & Visit & Get & Args & Lookup & Body & Frame) Floor.
destruct(reached_optional_return_high input ctxt s0 k get final acc D (reached_trans _ _ _ _ _ _ Root Visit) Get)as(ys & ls' & v & z & A & L & E & High).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in A;rewrite Args in A;injection A as <-.
rewrite Lookup in L;injection L as <-;rewrite Body in E;injection E as <- <-.
change(memory(state_frame lookup)addr=memory result addr);rewrite Frame;exact(High addr Floor).
Qed.
End QTb.

Module Q8f.
Import Qas.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import QzE QbT Qbe.
Import Qxc Qbl Qa2 QbJ.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Import Qaw Qcm.
Lemma message_group_block_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->active_block_transaction_tables s bs pl rows n bo arr tx log builder.
Proof.
intros Cover(hp & old & fresh & warm & Hp & Al & Hi & BG & TG & MG & Top & End & Bs & Ts & Block & Tx & Warm & Group & Names & Bounds).
exists hp,old,fresh;split;[exact Hp|split;[exact Al|split;[exact Hi|split;[exact BG|split;[lia|split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|]]]]]]]]].
assert(RowIncluded:forall b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->owns b len)by(intros b l O;apply Cover;now left).
split.
- rewrite map_app in Names;revert Names;generalize(map table_address warm);generalize(map table_address(old++fresh));intros xs ys;induction xs as[|a xs IH];intros Clean;[constructor|inversion Clean as[|? ? No Tail];subst;constructor;[intro I;apply No;apply in_or_app;now left|exact(IH Tail)]].
- split;[|intros b len O;exact(Bounds _ _ (RowIncluded _ _ O))].
destruct(same_table_members s hp owns ((old++fresh)++warm) (old++fresh) ltac:(intros;apply in_or_app;now left) Group)as(Has & Separated).
split;[|exact Separated];intros r R;destruct(Has r R)as(Ready & Apart);split;[exact Ready|];intros b len c k O Seg;exact(Apart _ _ _ _ (RowIncluded _ _ O) Seg).
Qed.
End Q8f.

Module QNB.
Import Qas.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 QES Qul Qa7 QGg Qr4 QvU Qcd QsV QfB.
Import Qbx.
Import Qcm.
Import QI1 Qyy QUO QTb Qe2.
Import QvF Qbd Qvy Q8f.
Theorem dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a) /\
(forall a,older_witness_word start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(owned_mark_message_transaction_words mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & Wa).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>dispatch_recipient_word dispatch msg a \/older_witness_word start bs a).
assert(Obs:forall a,protected a ->framed_table_word owns a).
{ intros a [Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G
(Cover _ _ (or_intror(conj eq_refl eq_refl))) (forget_recipient_order _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+ apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:message_tables_owning result bs tx msg fence first owns /\forall a,protected a ->memory result a=memory after a).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|intros a _;change(memory(state_frame result)a=memory after a);now rewrite Hit].
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
destruct(owned_mark_message_transaction_words m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & Wz).
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
destruct(dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active (reached_trans _ _ _ _ _ _ LocalSite Where) U P G3 Floor K3 Fit Query Read Time)as(End & Wb & Earlier).
split;[change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(state_frame result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(state_frame m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr & Wr).
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & MsgBase & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(owned_message_code_return_words lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order) Code)as(End & Wc).
pose proof(proj2(active_code_return_with_older_words lookup codefin bs pl rows n bo arr tx log builder cv
(path_mapped _ _ _ _ M Root) (message_group_block_rows lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)
Buf (proj1 Order)(proj2 Order) Code))as CodeOlder.
split;[change(message_tables_owning(state_frame ef) bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->
memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(state_frame ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(state_frame mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(forget_recipient_order _ _ _ O))|].
destruct O as[(_ & Limit)|(High & _)];[apply Old;lia|].
exact(matched_account_return_mark input ctxt s0 k (function_body guestFn_ext_code_of) ex result lookup a
D (reached_trans _ _ _ _ _ _ Sys Site) Matched High).
- intros a Earlier;apply Chain;[now right| |].
+ exact(CodeOlder a (older_witness_word_min _ _ _ Earlier) (proj1(proj2 Earlier))).
+ apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
Theorem dispatch_ext_code_words input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns /\forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover
D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final & Keep & _).
exact(conj Final Keep).
Qed.
End QNB.

Module Q9M.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 QES Qul Qa7 QGg Qr4 QvU Qcd QsV QfB.
Import Qbx.
Import Qcm Qbl Qaxs QNP QajU QuJ QgW QapF.
Import Qe2 QzI QZ QbA QiI Qara QWB Qaqd QaxP Qat3 Qahi Qca Qaq Qh0 QQ6.
Import QaE2 QNB QI1 QYv QGr Qxk QER Q2K Qcn QtR Qayd QpB QhD.
Theorem system_dispatch_message_tables input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome raised rv,ended) ->active_message_tables ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site raised _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome raised rv,last))in Eval.
destruct(unary_finished_with_continuation raised dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,z) /\state_frame end_post=state_frame z).
{ destruct raised;[exact(exceptional_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)|exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)]. }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(delegation_guard_tables input ctxt s0 k sys en gate z raised rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor (fun _=>Handle) R)as End.
change(active_message_tables(state_frame ended)bs pl rows n bo arr tx log builder msg fence first);now rewrite Final,Exit,Z.
Qed.
End Q9M.

Module Qkq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN Q4H QbV.
Open Scope N_scope.
Example open_preserves_arenas_check:arena_check(add_arena_routine opening_routines(strlit "frame_new"))(function_body guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem open_preserves_arenas {F}:@arena_effect F (function_body guestFn_frame_open).
Proof. apply(arena_check_sound _ (extend_arena_env _ _ opening_routines_arenas) _ open_preserves_arenas_check). Qed.
End Qkq.

Module QtC.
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
Import QG QT QN QJ Qaf Qab QQ Qak Qav QbS QeQ Qu0 QUl Qrj Qai QbN Qax Qih Qv5 Qc7 QeC QR0 Qjo QbL QY Qbm Qcv Qyr QU QZ QaS Qbn QkN Qev.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qaq Qg8.
Import QasT QaK Qac QaDH Qao Qcy QgH.
Import QKw Qaa Qkq QaHK QN5 Qd6 Q3S Qj8 QhD Qe2 QhP Qeq Qag Qd3.
Theorem opened_slot_order_at_dispatch {F}(start x en entry:state 64 F) lower child a:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->
reached preparation x depth_prepare en ->memory_globals en=memory_globals x ->
reached depth_prepare en dispatch_body entry ->w2n child<=w2n a ->dispatch_order entry a.
Proof.
intros M B U P Rx T (Fr & Ev & rec & Cur & Gap) Re Eq Visit Above;pose proof(proj1 M)as C.
destruct(preparation_open_field_path start x C Rx)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick.
pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
destruct(open_preserves_arenas op z _ (path_mapped _ _ _ _ M Open) Arena Run Logic.I)as(hp & fp & sp & Ptr & Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:guest_arenas en).
{ exists hp,fp,sp;split;[unfold arena_pointers;rewrite G,(f_equal (@globals _ _) End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(path_code _ _ C _ _ Depth)as Ce.
destruct(reached_depth_record_order start en C Depth)as(_ & other & R & Init);rewrite G,Cur in R;injection R as <-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(depth_observed_arenas start en u q M B Depth A Path Observer)].
destruct(depth_reached_order en u (w2n rec)q Ce Init Path Observer)as(lo & hi & Lo & Hi & Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End QtC.

Module QAi.
Import Qaa QaO QaF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaL Qcv QUX QN QT Qd3 QaS QQ QoP Qeq Qc7 Qag QG Qaf Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaDK Qh0 Qd3 QeC Qajx.
Import QcuQ QuV QPJ.
Definition journal_child_exit {F}(raised:bool)(s finish t:state 64 F)(ret:v 64):Prop:=
if raised then exists h last,reached process_child_tail s prep_handler h /\state_frame h=state_frame finish /\evaluate(prep_handler,h)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->snapshot_matches h)
else child_prepare_exit false s finish t ret.
Lemma journal_child_preparation_path_with_outcome {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(process_child_tail,s)=(Some(panSem.Return ret),t) ->
journal_child_exit false s s t ret \/exists raised depth finish val,reached process_child_tail s preparation s /\reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
evaluate(depth_prepare,depth)=(preparation_outcome raised val,finish) /\journal_child_exit raised s finish t ret /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return ret),t)).
Proof.
intros C Run.
assert(Site:reached process_child_tail s (Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Prep.
change(evaluate(Seq Skip(Seq preparation prepared),s)=(Some(panSem.Return ret),t))in Run.
rewrite skip_before_eval,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,s))as[[r|]mid]eqn:E;[destruct r;try discriminate Run|].
- injection Run as -> ->;destruct(preparation_snapshot_frame s t ret C E)as(caller & last & At & Frame & Snap & Msg & Catch & Mem).
destruct(prepare_snapshot_message_handler caller last ret (path_code _ _ C _ _ At)Catch)as(d & fail & exn & h & Entry & In & Throw & H & J & MsgH & Handler & Back).
right;exists true,d,fail,exn;split;[exact Prep|split;[exact(reached_trans _ _ _ _ _ _ At In)|]].
assert(Fr:state_frame d=state_frame s)by congruence;split;[change(memory_globals(state_frame d)=memory_globals s);rewrite Fr;reflexivity|].
split;[exact Throw|split;[|intros _;reflexivity]].
exists h,last;split;[exact(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ At Handler))|split;[exact H|split;[exact Back|split;[exact Mem|split;[congruence|]]]]].
intros Kept;unfold snapshot_matches in *;rewrite J,Snap,(f_equal (@globals _ _) H:globals h=globals fail),Kept,(f_equal (@globals _ _) Frame:globals caller=globals s);reflexivity.
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as Post.
destruct(source_work_total statement_steps preparation s)as(work & W).
destruct(normal_preparation_mapped_trace s mid work C E W)as[(Data & _)|(d & finish & v & j & _ & Entry & Call & _ & Data & _ & _ & At)].
+ left;exists mid;auto.
+ right;exists false,d,finish,v;split;[exact Prep|split;[exact At|split;[exact Entry|split;[exact Call|]]]].
split;[exists mid;exact(conj Post(conj Data Run))|intros Impossible;discriminate Impossible].
Qed.

Lemma journal_child_preparation_path {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(process_child_tail,s)=(Some(panSem.Return ret),t) ->
journal_child_exit false s s t ret \/exists raised depth finish val,reached process_child_tail s preparation s /\reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
evaluate(depth_prepare,depth)=(preparation_outcome raised val,finish) /\journal_child_exit raised s finish t ret.
Proof.
intros C Run;destruct(journal_child_preparation_path_with_outcome s t ret C Run)
as[Skip|(raised & depth & finish & val & Prep & Path & Frame & Call & Exit & Outcome)].
- now left.
- right;exists raised,depth,finish,val;exact(conj Prep(conj Path(conj Frame(conj Call Exit)))).
Qed.
End QAi.

Module Qpj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa8b Qd3 Qag QY Qe2 Qca QbA Qaq QQ QaW QgC QN QJ Qaf QG Qa4.
Open Scope N_scope.
Definition journal_key:=strlit "journal_n".
Example dispatch_journal_check:call_global_check journal_key(enabled(checked_keys journal_key))dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem empty_depth_keeps_journal {F}(en t:state 64 F)ev msg te r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word(n2w 0) ->evaluate(depth_prepare,en)=(r,t) ->finish_or_error r ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M Ev Fr Cells V Ext L Zero Run Flow.
set(P:=fun s:state 64 F=>FLOOKUP(globals s)journal_key=FLOOKUP(globals en)journal_key).
apply(empty_depth_preserves en ev msg te P r t);[|exact M|exact Ev|exact Fr|exact Cells|exact V|exact Ext|exact L|exact Zero| |exact Run|exact Flow|reflexivity].
- intros x y Eq Px;unfold P in *;now rewrite(f_equal snd Eq:globals y=globals x).
- intros entry Visit Active Value Prior o z E Good;unfold P in *.
rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ dispatch_journal_check entry z _ (path_code _ _ (proj1 M) _ _ Visit) E);exact Prior.
Qed.
End Qpj.

Module QaCG.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD.
Import QaFs QaK QhP QhD QavT QbA.
Import Qayd.

Import asm.
Import QER QbQ QaA.
Import panLang.
Import QNP QuJ QQ6 Qhk.
Import QajU Qazw Qad Qcm Qae QaW Qab QGs Q0A Qaq.
Import Qalk Q4T QabQ Qjw Qai QQ Qat Q9F QhD QaY.
Import Qaqd.
Import QaxP Qe2 QKS QtR QaC Qayd.
Theorem particular_message_store_away {F}(en s:state 64 F) ev msg addr a e dst value:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
(forall i,List.In i [104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_message_write(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(dispatch_message_store_argument en s ev msg (Store a e) C Ev D Cell At Mark) as M.
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad) At Mark value Value) as(w & ->).
destruct(dispatch_message_offset a e Mark) as(i & In & ->).
rewrite(increment_eval s _ msg _ M) in Dest;injection Dest as <-;split;[|exact Logic.I].
exact(Away i In eq_refl).
Qed.
Lemma particular_dispatch_store_away {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(particular_message_store_away en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
Definition final_msg(a:exp 64):=match a with Op Add [Var Local m;Const i]=>bool_decide(m=strlit "msg") &&(bool_decide(i=n2w 112)||bool_decide(i=n2w 120))|_=>false end.
Definition final_store(p:prog 64):=pure_statement p ||match p with Store a e=>
dispatch_direct a e &&(dispatch_frame_write p ||final_msg a)|_=>false end.
Example final_store_check:invariant_check final_store (fun f=>bool_decide(f=strlit "compute_jumpdests")) after_delegation_test=true.
Proof. vm_compute;reflexivity. Qed.
Theorem final_dispatch_heap_word {F}(start en s t:state 64 F)lower child msg rv a:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros M B U P Root Ev Cells Fr Link At Low First Second Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;subst a;rewrite frame_slot_offset in Low by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word a (memory s a)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame a (memory s a)) final_store _ _ _ _ final_store_check).
- intros p H u o z Visit Val E Good;unfold final_store in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;apply Bool.andb_true_iff in Direct as[Q Offset].
match type of Q with dispatch_direct ?dst ?val=true=>assert(Away:forall i,List.In i [104;112;120;168] ->dst=increment(strlit "msg")(n2w i) ->a<>(msg+n2w i)%w) end.
{ intros i Member ->;destruct Member as[<-|[<-|[<-|[<-|[]]]]];first[assumption|discriminate Offset]. }
unfold tracked_word in *;rewrite(particular_dispatch_store_away en u z child msg a _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Q E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|exact Low|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I).
Qed.
End QaCG.

Module QaVo.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD.
Import QaFs QaK QhP QhD QavT QbA.
Import Qayd.

Import asm.
Import QER QbQ QaA.
Import panLang.
Import QNP QuJ QQ6 Qhk.
Import QajU Qazw Qad Qcm Qae QaW Qab QGs Q0A Qaq.
Import Qalk Q4T QabQ Qjw Qai QQ Qat Q9F QhD QaY.
Import Qaqd.
Import QaxP QKS QtR Qayd.
Import QOc Qe2 QaC QaCG.
Definition delegated_flag_store:prog 64:=Store(increment(strlit "msg")(n2w 168))(Const(n2w 1)).
Definition delegated_target_store:prog 64:=Store(increment(strlit "msg")(n2w 104))(Var Local(strlit "daddr")).
Example delegated_result_store_shape:delegated_result_tail=
Seq(Assign Local(strlit "code")(RField 0(Var Local(strlit "dcode"))))
(Seq(Assign Local(strlit "code_n")(RField 1(Var Local(strlit "dcode"))))(Seq delegated_flag_store delegated_target_store)).
Proof. reflexivity. Qed.

Theorem delegated_result_disabled {F}(en s t:state 64 F)child msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
evaluate(delegated_result_tail,s)=(None,t) ->gas_cell t msg 168=Word(n2w 1).
Proof.
intros M Ev Cells Link At Run;rewrite delegated_result_store_shape in At,Run.
destruct(sequence_normal_parts _ _ _ _ Run)as(u & A & B);destruct(sequence_normal_parts _ _ _ _ B)as(v & X & Y);destruct(sequence_normal_parts _ _ _ _ Y)as(z & Flag & Target).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ X))as Both.
pose proof(reached_child _ _ _ _ _ _ Both(seq_left_run _ _ _))as One.
pose proof(reached_child _ _ _ _ _ _ Both(seq_right_run _ _ _ _ Flag))as Two.
assert(Dom:memaddrs en(child+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
pose proof(dispatch_message_store_argument en v child msg delegated_flag_store (proj1 M) Ev Dom Link One eq_refl)as Mv.
pose proof(dispatch_message_store_argument en z child msg delegated_target_store (proj1 M) Ev Dom Link Two eq_refl)as Mz.
destruct(stored_word v z (increment(strlit "msg")(n2w 168))(Const(n2w 1)) _ (n2w 1) (increment_eval v _ msg _ Mv) eq_refl Flag)as(_ & Written & _).
set(e:=(Var Local(strlit "daddr"):exp 64)).
assert(Value:exists w,eval z e=Some(ValWord w)).
{ destruct(eval z e)as[val|]eqn:V.
- destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes en z _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) Two eq_refl val V)as(w & ->);eauto.
- exfalso;unfold delegated_target_store in Target;rewrite evaluate_eqn in Target;cbn[evaluate_body]in Target;rewrite(increment_eval z _ msg _ Mz)in Target;change(eval z e=None)in V;unfold e in V;rewrite V in Target;discriminate. }
destruct Value as(w & V).
destruct(stored_word z t (increment(strlit "msg")(n2w 104)) e _ w (increment_eval z _ msg _ Mz) V Target)as(_ & _ & Keep).
unfold gas_cell;rewrite Keep;[exact Written|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End QaVo.

Module QaTE.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 QES Qul Qa7 QGg Qr4 QvU Qcd QsV QfB.
Import Qbx.
Import Qcm Qbl Qaxs QNP QajU QuJ QgW QapF.
Import Qe2 QzI QZ QbA QiI Qara QWB Qaqd QaxP Qat3 Qahi Qca Qaq Qh0 QQ6 QER.
Import QaVo QaCG.
Theorem delegation_guard_startup input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg 168=Word(n2w 1) \/forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory gate a).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- right;apply(Finish gate (reached_trans _ _ _ _ _ _ At Visit) End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
left.
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_tables copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Entry Site) U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz).
pose proof(delegated_result_disabled en post z child msg Me Ev Cells Link (reached_trans _ _ _ _ _ _ Site Stores) Done)as Disabled.
assert(ArmFlag:gas_cell end_arm msg 168=Word(n2w 1))by(change(gas_cell(state_frame end_arm)msg 168=Word(n2w 1));rewrite Frame,Eq,Back;exact Disabled).
pose proof G as(hp & old & fresh & warm & Ptr & Alh & Hi & _ & _ & _ & MF & FT & _).
unfold gas_cell;rewrite(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End);[exact ArmFlag| | |].
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n heap_limit)with scratchStart in Hi;lia.
+ intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
+ intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
Qed.
End QaTE.

Module QaVp.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import QagD.
Import QaFs QaK QhP QhD QavT QbA.
Import Qayd.

Import asm.
Import QER QbQ QaA.
Import panLang.
Import QNP QuJ QQ6 Qhk.
Import QajU Qazw Qad Qcm Qae QaW Qab QGs Q0A Qaq.
Import Qalk Q4T QabQ Qjw Qai QQ Qat Q9F QhD QaY.

Import QaxP Qe2 QKS QtR QaC Qayd.
Import QaCG Qaqd QaE2.
Lemma dispatch_exact_frame_store {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,List.In i [48;56;80] ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(particular_message_store_away en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
apply Below;exact Inside. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
Lemma dispatch_link_separated child msg:handler_frame_cells child ->frame_record child ->w2n msg+176<=scratchStart ->
(forall i,List.In i [104;112;120;168] ->(child+n2w 112)%w<>(msg+n2w i)%w) /\
(forall i,List.In i [48;56;80] ->(child+n2w 112)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size;split;intros i In Eq;[destruct In as[<-|[<-|[<-|[<-|[]]]]]|destruct In as[<-|[<-|[<-|[]]]]];
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in *;lia);pose proof(proj1 Fr);lia.
Qed.
Lemma dispatch_store_link_leaf {F}(en:state 64 F)child msg:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->
forall initial p,dispatch_final_leaf p=true ->forall s r t,reached dispatch_body en p s ->tracked_word (child+n2w 112)%w initial s ->
evaluate(p,s)=(r,t) ->tracked_word (child+n2w 112)%w initial t.
Proof.
intros M Ev Cells Fr Link Size initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s t r (path_code _ _ (proj1 M) _ _ At) Run) Before).
- destruct p;try discriminate Direct;destruct(dispatch_link_separated child msg Cells Fr Size)as(Msg & Frame).
unfold tracked_word in *;rewrite(dispatch_exact_frame_store en s t child msg (child+n2w 112)%w _ _ r M Ev Cells Link (fun i I _=>Msg i I) Frame At Direct Run);exact Before.
Qed.
Lemma final_dispatch_link {F}(en s t:state 64 F)child msg rv:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->
dispatch_order en(child+n2w 112)%w ->reached dispatch_body en after_delegation_test s ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->gas_cell t child 112=gas_cell s child 112.
Proof.
intros M Ev Cells Fr Link Size Order At Run.
assert(Kept:preserves_phrase dispatch_body en (tracked_word(child+n2w 112)%w(gas_cell s child 112)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame _ _) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(dispatch_store_link_leaf en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(bitmap_order_frames_cell en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma delegated_result_link {F}(en s t:state 64 F)child msg:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->
reached dispatch_body en delegated_result_tail s ->evaluate(delegated_result_tail,s)=(None,t) ->gas_cell t child 112=gas_cell s child 112.
Proof.
intros M Ev Cells Fr Link Size At Run.
assert(Kept:preserves_phrase dispatch_body en (tracked_word(child+n2w 112)%w(gas_cell s child 112)) delegated_result_tail).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame _ _) dispatch_final_leaf _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(dispatch_store_link_leaf en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End QaVp.

Module QbKx.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import Q4J QaD Qcf QhI Qbp Qaj Qag.

Import Qeb QNP QaJ Qb9 QmU Qi2 QaA QhG Qc0.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qcm QgW Qaw QcO QaX QaR QbG Qam.
Import Qaml Qyy Q3p.
Theorem warm_message_words {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->locals t=locals s /\message_tables_owning t bs tx msg fence first owns /\
forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M K Ev (D & Slot) MsgSlot G Bs Tx Fam Fit Q Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq warm_mark (panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(returning_sequence warm_mark _ entry z ret eq_refl Call)as(mid & Write & End).
assert(EndFrame:state_frame z=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call entry mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval entry)[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
set(row:=Build_record_table 152 20 24 4).
destruct(owned_message_record_set setter_entry fin bs tx msg fence first owns warm_fields row tab key (n2w 1) rv Bs Tx Fam G (or_introl eq_refl) MsgSlot M eq_refl eq_refl eq_refl Fit Q SetCall)as(Group & Keep).
split;[exact Names|split].
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Outer,EndFrame,Inner;exact Group.
- intros a [(b & len & O & Cell)|High];change(memory(state_frame t)a=memory s a);rewrite Outer,EndFrame,Inner.
+ exact(Keep b len a O Cell).
+ exact(bounded_setter_word setter_entry fin tab key (n2w 1) rv M eq_refl eq_refl eq_refl (owned_message_row_bound setter_entry bs tx msg fence first owns warm_fields row tab G (or_introl eq_refl) MsgSlot) SetCall a High).
Qed.
End QbKx.

Module QaSJ.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH7 QFk Qs6 QbA Qca QkX QbH Qan QaK QTY Qco Qag QV8 QhP Qlu Qbf Qev Qeq Qd3 Qac QbS Qnh Qe2.
Import QMp QW1.
Import QNo QaJ Qbw QaD Qad Qax QJ2 Qpd QZ.
Import alignment.
Import QNU.
Import QN6 QzI Qe2 QzO QSW Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3o QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGr Ql6 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOy Qac.
Import QQ6 Qo8 QuJ Qbx Qa0 Qae Qad QlC Qa8 QcP.
Import Q4J QaD Qcf QhI Qbp Qaj Qag.

Import Qeb QaJ Qb9 QmU Qi2 QaA QhG Qc0.
Import Qat3 QbKx Qyy.
Import Qcm QgW Qaw QcO QaX QaR QbG Qam.
Import Qul Q3p Qaq.
Import QaMw Q4J QNP.
Theorem finished_warming_words {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\forall a,framed_table_word owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run;pose proof(reached_root dispatch_copy_rest copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ (proj1 M) Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
assert(Km:has_word mid(strlit "daddr")key)by(unfold mid,restored_bindings,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:leaf_table_slot mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold gas_cell;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:gas_cell mid msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:message_tables_owning mid bs tx msg fence first owns).
{ refine(owned_message_tables_frame copied mid bs tx msg fence first owns h h G Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(seq_done _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(paid_message_tables mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold has_word;rewrite Nm;exact Km|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_ & _ & Paid);now rewrite(Paid a X Y),Mem.
- destruct(seq_done _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(paid_message_tables mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:has_word paid(strlit "daddr")key)by(unfold has_word;rewrite Np;exact Km).
destruct(warm_message_words paid warmed child tab key bs tx msg fence first owns (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & Keep).
split;[unfold has_word;rewrite Nw;exact Kp|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_ & _ & Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End QaSJ.

Module QaNX.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 QES Qul Qa7 QGg Qr4 QvU Qcd QsV QfB.
Import Qbx.
Import Qcm Qbl Qaxs QNP QajU QuJ QgW Qat3 QapF.
Import Qahi QNB QI1 Qe2.
Import QvF.
Theorem delegated_message_code_words_with_older input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory post a=memory warmed a) /\
(forall a,older_witness_word start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) D Sys Active (reached_trans _ _ _ _ _ _ At Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as(End & Keep & Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.

Theorem delegated_message_code_words input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns /\forall a,dispatch_recipient_word dispatch msg a ->memory post a=memory warmed a.
Proof.
intros D start Sys At Warm U P Time base owns G Order Floor Key Align Room Run.
destruct(delegated_message_code_words_with_older input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first
D Sys At Warm U P Time G Order Floor Key Align Room Run)as(post & last & Visit & Return & Frame & Ready & Keep & _).
exists post,last;exact(conj Visit(conj Return(conj Frame(conj Ready Keep)))).
Qed.
End QaNX.

Module QaTF.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 Qul Qa7 QGg Qr4 QvU Qcd QsV QfB.
Import Qbx.
Import Qcm Qbl Qaxs QNP QajU QuJ QgW QapF.
Import Qe2 QzI QZ QbA QiI Qara QWB Qaqd QaxP Qat3 Qahi Qca Qaq Qh0 QQ6 QER.
Import QaVo QaCG.
Import QhD Qyy QaK QaVp QaSJ QaNX QES QI1 Qa8.
Theorem delegation_guard_fields input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 112)%w ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg 136=gas_cell gate msg 136 /\gas_cell ended child 112=gas_cell gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n heap_limit)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:dispatch_recipient_word en msg x /\dispatch_recipient_word en msg y).
{ split;[left;unfold contained_word;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a [->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(final_dispatch_link en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_words copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i [104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite frame_slot_offset in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x (memory post x) Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(delegated_result_link en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold heap_ptr_at in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a [->| ->];apply Wcopy;[left;lia|right;change(w2n heap_limit)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp (w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n heap_limit)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:dispatch_recipient_word en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:framed_table_word owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc (or_introl Reg)(forget_recipient_order en msg a O)))).
change(memory(state_frame end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed (proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End QaTF.

Module Q6f.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 QES Qul Qa7 QGg Qr4 QvU Qcd QsV QfB.
Import Qbx.
Import Qcm Qbl Qaxs QNP QajU QuJ QgW QapF.
Import Qe2 QzI QZ QbA QiI Qara QWB Qaqd QaxP Qat3 Qahi Qca Qaq Qh0 QQ6.
Import QaE2 QNB QI1 QYv QGr Qxk QER Q2K Qcn QtR Qayd QpB QhD.
Import QaTE QaTF.
Theorem system_dispatch_startup_words input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
dispatch_order en(child+n2w 112)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended child 112=panSem.Word msg /\gas_cell ended msg 136=gas_cell en msg 136 /\(gas_cell ended msg 168=panSem.Word(n2w 1) \/gas_cell ended msg 104=gas_cell en msg 104).
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(delegation_guard_fields input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor OrdLink Handle R)as(Flag & Child).
destruct(delegation_guard_startup input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor Handle R)as[Disabled|Same].
all:change(gas_cell(state_frame ended)child 112=panSem.Word msg /\gas_cell(state_frame ended)msg 136=gas_cell en msg 136 /\(gas_cell(state_frame ended)msg 168=panSem.Word(n2w 1) \/gas_cell(state_frame ended)msg 104=gas_cell en msg 104));rewrite Final,Exit,Z;change(gas_cell z child 112=panSem.Word msg /\gas_cell z msg 136=gas_cell en msg 136 /\(gas_cell z msg 168=panSem.Word(n2w 1) \/gas_cell z msg 104=gas_cell en msg 104)).
all:rewrite Child,Flag;split;[unfold gas_cell;rewrite Obs;[exact(proj2 Link)|right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink]]|split;[unfold gas_cell;apply Obs;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|]].
- left;exact Disabled.
- right;pose proof G as(h & _o & _f & _w & _ & _ & Hi & _ & _ & _ & Room & Top' & _).
unfold gas_cell;rewrite Same;[apply Obs;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia| | |].
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n heap_limit)with scratchStart in Hi;lia.
+ intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
+ intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
Qed.
End Q6f.

Module Q9N.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx QqO QLt QGs QJV QKY Qvy Qcd QcU QcI.
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QYv QzI Qh0 Qd3 QGr Qe2 Qc7 QbA.
Import QPJ.
Import Q9M QiI QtC QrP Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW Qab QaK.
Import Q6f.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
End Q9N.

Module QRT.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.




Import QaaW.

Import QhP QhD QavT.
Import Qayd QMp Qh1.


Import Qqz QvA Qb5 QeQ QrM.
Import QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL.
Import QpP QoB.
Import Qak Qao.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU QgH QEs QcY Qab.
Import QFs.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import Qe2 QPi QKS.
Import Qly.
Import QtR Qnh Qo8.
Import QBN QBO.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QPj QaFs Q4T Qanf QagD.
Import QG6 Q3S Qj8 QN5 QaHK Qax.
Import QabQ Qjw Qp8 Qm2.
Import Qai QbN Qeq Q9F Qd6 QcX Qcc.
Import Qa8b Qca QaG Qs6 QH7.
Import QaP Qco QaA Qem QaL Qyr QRH Qv5 QKw QasT Qam3 QgC Qb7 QgN Qaa.
Import Qad Qbs Qae Qul Qaw Qbg Qu0 Qbm QaK.
Theorem preparation_record_bounds input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=dimword 64.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
destruct(heap_message_record_layout op z parent(n2w 0)msg ret (path_mapped _ _ _ _ M Open) Arena Ext Ev Cur K Arg Run)as(ch & rec & _ & _ & R & Gap & (Room & _) & _ & Low & _).
exists rec;rewrite(f_equal (@globals _ _) End:globals s=globals z);split;[exact R|split;lia].
Qed.

Theorem snapshot_launch_tables input ctxt s0 k lower s u bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
globals u=globals s /\active_message_tables u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U P Site Time Path Group.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_preparation_origin start s C Site)as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D U P At ltac:(lia))as(rec & Cur & Floor & Room).
pose proof(normal_preparation_keys en s (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & E & Data).
destruct(snapshot_effect s last rec (path_code _ _ C _ _ Site) Key E)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence;split;[exact Gl|].
pose proof Group as(hp & old & fresh & warm & Hp & Al & Hi & _).
apply(message_tables_frame s u bs pl rows n bo arr tx log builder msg fence first hp hp Group Hp).
- unfold heap_ptr_at in *;now rewrite Gl.
- exact Al.
- split;[lia|exact Hi].
- now rewrite Gl.
- now rewrite Gl.
- exact(reached_domain _ _ _ _ (path_visits _ _ _ _ _ Path _ _ (reached_root prepared s))).
- exact(Qbg.reached_byte_order _ _ _ _ (path_visits _ _ _ _ _ Path _ _ (reached_root prepared s))).
- intros a Bound;rewrite <-Mt;apply Keep;intro Eq;subst a.
rewrite frame_slot_offset in Bound by lia;change(w2n heap_limit)with scratchStart in Hi;lia.
Qed.
End QRT.

Module Qmz.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.




Import QaaW.

Import QhP QhD QavT.
Import Qayd QMp Qh1.


Import Qqz QvA Qb5 QeQ QrM.
Import QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL.
Import QpP QoB.
Import Qak Qao.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU QgH QEs QcY Qab.
Import QFs.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QnT Q4H.
Import Qe2 QPi QKS.
Import Qly.
Import QtR Qnh Qo8.
Import QBN QBO.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QPj QaFs Q4T Qanf QagD.
Import QG6 Q3S Qj8 QN5 QaHK Qax.
Import QabQ Qjw Qp8 Qm2.
Import Qai QbN Q9F Qd6 QcX Qcc.
Import Qa8b Qca QaG Qs6 QH7.
Import QaP Qco QaA Qem QaL QRH Qv5 QKw QasT Qam3 QgC Qb7 Qaa.
Import Qad Qbs Qae Qul Qaw Qbg Qu0 Qbm QaK.
Import QeC QaI QRT Qaq Qyr Qeq QZ Qg8 QgN.
Theorem preparation_record_layout input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,active_child s child /\frame_record child /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & Top & _ & Af & As_).
assert(A:frame_arena op)by(exists fp,sp;auto 7).
destruct(open_returns_record op z ret (path_code _ _ (proj1 M) _ _ Open) A Run)as(c & Ret & Fr).
destruct(heap_message_record_layout op z parent(n2w 0)msg ret (path_mapped _ _ _ _ M Open) Arena Ext Ev Cur K Arg Run)as(ch & rec & Ret' & Ev' & Rc & Gap & _ & _ & Low & _).
rewrite Ret in Ret';injection Ret' as <-.
exists c,rec;unfold active_child;rewrite(f_equal (@globals _ _) End:globals s=globals z);auto.
Qed.

Theorem initialized_launch_record input ctxt s0 k lower u child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_launch_tail u ->lower<=clock u ->active_child u child ->
exists rec,frame_record child /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time Ev.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_snapshot start u C Site)as(post & z & T & Ready & Store & Eq & _).
destruct(timed_preparation_origin start post C Ready)as(x & en & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(preparation_record_layout input ctxt s0 k lower en D U P At ltac:(lia))as(c & rec & E & Fr & R & Low & Gap).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
pose proof(f_equal snd Eq:globals z=globals post)as Gz.
pose proof(normal_preparation_keys en post(path_code _ _ C _ _ At)Run)as Keys.
unfold active_child in Ev,E;rewrite G,Gz,Keys in Ev by auto;rewrite E in Ev;injection Ev as <-.
exists rec;rewrite G,Gz,Keys by auto;auto.
Qed.
End Qmz.

Module QaiK.
Import Qxk.
Import Qaw.
Import Qc7 QaS Qbz.
Import Qvy Qcd.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqO QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx Qad5 Qb2 QdY QcV Qc4 Qb1.
Import QeC Qeq QoP Qk3.

Import QPJ QGr Qh0 Qa7 QER Q2K.
Import QiI.
Import QaS.
Import Qjn.
Import Q9N Qmz QgN Qco QRT Qaq QaK Qb7.
Theorem snapshot_startup_fields {F}(prior post u:state 64 F) child msg rec:
code post=guest_table ->globals u=globals post ->frame_record child ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n msg+176<=scratchStart ->
caller_path(before_call "frame_start") process_launch_tail u prepared post ->
dispatch_startup_fields prior post child msg ->dispatch_startup_fields prior u child msg.
Proof.
intros C G Fr Cur Low Gap Size Path (Link & Flag & Code).
rewrite G in Cur;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
destruct(snapshot_effect post last rec C Cur Snap)as(_ & Keep);injection Same as Mt _.
assert(Upper:w2n child+280<=dimword 64)by(destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Msg:forall i,i<=168 ->gas_cell u msg i=gas_cell post msg i).
{ intros i I;unfold gas_cell;rewrite <-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by lia;lia. }
assert(K:gas_cell u child 112=gas_cell post child 112).
{ unfold gas_cell;rewrite <-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by lia;lia. }
unfold dispatch_startup_fields;rewrite K,!Msg by lia;auto.
Qed.
End QaiK.

Module QbuV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import QT QN QU QaT Qaj Qat Qev QUW Qag QaM.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition transfer_value:=panLang.Load(Comb [One;One;One;One])(increment(strlit "msg")(n2w 56)):exp 64.
Definition transfer_guard:=match prologue_prefix with If g _ _=>g|_=>Const(n2w 0) end.
Lemma zero_test_run {F}(s:state 64 F):
FLOOKUP(locals s)(strlit "a")=Some zero_value ->
evaluate(function_body guestFn_u256_is_zero,s)=(Some(panSem.Return(ValWord(n2w 1))),empty_locals s).
Proof.
intro V;unfold function_body;cbn [guestFn_u256_is_zero body].
lazymatch goal with |-evaluate(Seq (If ?g _ _) _,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn [eval extra.OPT_MMAP];rewrite !V;reflexivity)end.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G.

rewrite(evaluate_eqn(panLang.Return _));reflexivity.
Qed.
Theorem zero_value_transfer_prefix {F}(s:state 64 F):
code s=guest_table ->eval s transfer_guard=Some(ValWord(n2w 1)) ->
eval s transfer_value=Some zero_value ->
exists t,evaluate(prologue_prefix,s)=((if clock s=?0 then Some TimeOut else None),t) /\
memory_globals t=memory_globals s.
Proof.
intros C G V.
rewrite evaluate_eqn;cbn [prologue_prefix prologue function_body guestFn_frame_prologue body evaluate_body].
change (eval s _) with (eval s transfer_guard);rewrite G;cbn [word_cmp ValWord].
rewrite (evaluate_eqn(Dec _ _ _ _));cbn [evaluate_body];unfold transfer_value,increment in V;rewrite V.
assert(Shape:bool_decide(Comb [One;One;One;One]=shape_of zero_value)=true)by(apply bool_decide_spec;reflexivity).
rewrite Shape;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota.
rewrite(evaluate_eqn(DecCall _ _ _ _ _));cbn [evaluate_body extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"))as[_|Bad];[|contradiction];cbn [option.OPTION_BIND].
unfold lookup_code;cbn [code set_var set_locals];rewrite C.
assert(Fn:FLOOKUP guest_table(strlit "u256_is_zero")=Some([(strlit "a",Comb [One;One;One;One])],(function_body guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
rewrite Fn;cbn [option.OPTION_BIND].
lazymatch goal with |-context[if ?test then Some (function_body guestFn_u256_is_zero,_) else None]=>assert(H:test=true)by(apply andb_true_iff;split;[reflexivity|apply bool_decide_spec;repeat constructor]);rewrite H end.
cbn[set_var set_locals clock];destruct(clock s=?0);[eexists;split;reflexivity|];cbn iota;rewrite ?fix_clock_evaluate.
lazymatch goal with |-context[evaluate(function_body guestFn_u256_is_zero,?en)]=>rewrite(zero_test_run en eq_refl)end.
cbn iota;rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(OneShape:bool_decide(shape_of(ValWord(n2w 1:word 64))=One)=true)by(apply bool_decide_spec;reflexivity).
rewrite OneShape;destruct(decide(strlit "z"=strlit "z"))as[_|Bad];[|contradiction].
cbn [ValWord word_cmp];rewrite(evaluate_eqn panLang.Skip);eexists;split;reflexivity.
Qed.
End QbuV.

Module QqP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import QbuV QT QN QU QaT Qaj Qat Qev QUW Qag QaM Qe6 QaWm QQ QY Qbl2 Qhb Qg8 Qac.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition quiet_transfer {F}(s:state 64 F) msg:=
exists flag,gas_cell s msg 136=panSem.Word flag /\
(flag=n2w 0 \/mem_load (Comb [One;One;One;One]) (msg+n2w 56)%w (memaddrs s)(memory s)(structs s)=Some zero_value).
Lemma quiet_transfer_prefix {F}(s:state 64 F) msg:
code s=guest_table ->memaddrs s(msg+n2w 136)%w ->quiet_transfer s msg ->
exists r t,evaluate(prologue_prefix,prologue_entry s msg)=(r,t) /\
(r=None \/r=Some TimeOut) /\memory_globals t=memory_globals s.
Proof.
intros C D (flag & Cell & Choice).
destruct(classical_dec(flag=n2w 0))as[->|Nz].
- exists None,(prologue_entry s msg);split;[exact(no_transfer_prefix s msg D Cell)|auto].
- destruct Choice as[Bad|Value];[contradiction|].
set(st:=prologue_entry s msg).
pose proof(read_stored_scalar st _ _ flag (increment_eval st (strlit "msg") msg (n2w 136) eq_refl) D Cell)as Read.
assert(G:eval st transfer_guard=Some(ValWord(n2w 1))).
{ change(match eval st (panLang.Load One(increment(strlit "msg")(n2w 136)))with
|Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 1:word 64))).
rewrite Read;cbn [ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
assert(V:eval st transfer_value=Some zero_value).
{ unfold transfer_value;cbn [eval];rewrite(increment_eval st (strlit "msg")msg(n2w 56)eq_refl);exact Value. }
destruct(zero_value_transfer_prefix st C G V)as(t & E & Mem).
eexists _,t;split;[exact E|split;[destruct(clock st=?0);auto|exact Mem]].
Qed.
Theorem quiet_prologue_dispatch {F}(s t:state 64 F) ev msg r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->quiet_transfer s msg ->r<>Some Error ->
evaluate(prologue,s)=(r,t) ->
(r=Some TimeOut /\memory_globals t=memory_globals s) \/ exists mid last,evaluate(prologue_prefix,prologue_entry s msg)=(None,mid) /\
has_word mid(strlit "msg")msg /\memory_globals mid=memory_globals s /\
evaluate(prologue_dispatch,mid)=(r,last) /\memory_globals t=memory_globals last.
Proof.
intros C Ev Ptr Quiet Good E.
destruct(prologue_domains s t ev msg r Ev Ptr E Good)as(D & T).
destruct(quiet_transfer_prefix s msg C T Quiet)as(out & mid & Prefix & Choice & Same).
pose proof(prologue_loads_message s ev msg Ev D Ptr)as Read.
rewrite evaluate_eqn in E;cbn [prologue function_body guestFn_frame_prologue body evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold gas_load,gas_addr in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq prologue_prefix prologue_dispatch,prologue_entry s msg)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate,Prefix in E.
destruct Choice as[->| ->];[right|left;injection E as <- <-;auto].
destruct(evaluate(prologue_dispatch,mid))as[o last]eqn:Run;injection E as -> <-.
exists mid,last;split;[exact Prefix|split;[|auto]].
exact(framed_sound (strlit "msg") prologue_prefix eq_refl _ _ _ Prefix Logic.I).
Qed.
Theorem quiet_missed_prologue_memory {F}(s t:state 64 F) ev msg addr r:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 112=panSem.Word msg ->
quiet_transfer s msg ->gas_cell s msg 104=panSem.Word addr ->(addr=n2w 0 \/ index_misses s addr) ->
r<>Some Error ->evaluate(prologue,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Ev Ptr Quiet Code Miss Good Run.
destruct(quiet_prologue_dispatch s t ev msg r (proj1 M) Ev Ptr Quiet Good Run)
as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)];[exact Same|].
assert(Mem:memory mid=memory s)by exact(f_equal fst Same).
assert(Ca:gas_cell mid msg 104=panSem.Word addr)by(unfold gas_cell;rewrite Mem;exact Code).
rewrite End,<-Same;destruct Miss as[->|Miss].
- exact(no_code_dispatch_memory mid last msg r Msg Ca Dispatch).
- apply(missed_dispatch_memory mid last msg addr r (mapped_preserved _ _ _ _ Prefix M) Msg Ca);[|exact Dispatch].
intros en final v Data;exact(Miss en final v(eq_trans Data Same)).
Qed.
End QqP.

Module Qbmb.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbA QbD.
Lemma zero_address_dispatch {F} (s t:state 64 F) msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word(n2w 0) ->
evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s /\ (r=Some Error \/r=Some(panSem.Return(ValWord(n2w 0)))).
Proof.
intros Msg Zero Run.
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in Run;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold QU.increment in Bad;rewrite Bad in Run;injection Run as <- <-;auto. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Zero) as Read;unfold QU.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st) in Run;rewrite(evaluate_eqn(Seq x y)) in Run end.
cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body eval] in Run.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord(n2w 0:word 64))) in Run.
cbn in Run.
repeat first [rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run
|rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run
|rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run].
destruct(_<=?_) in Run;injection Run as <- <-;auto.
Qed.
Import Qvd QsO Qee.
Theorem frame_start_done_path {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists (entry z before last:state 64 F),state_frame entry=state_frame s /\code entry=guest_table /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\memory_globals before=memory_globals z /\FLOOKUP(locals before)(strlit "done")=Some v) \/
(exists err (handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception (strlit "EvmErr") err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\state_frame handler=state_frame z /\code handler=guest_table /\evaluate(startup_catch,handler)=(None,before))) /\
evaluate(startup_tail,before)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st) in B2 end.
cbn [evaluate_body extra.OPT_MMAP] in B2;unfold lookup_code in B2;cbn [set_var set_locals code] in B2.
assert(Fn:FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One))) by (vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0) in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st) in B2 end.
destruct(evaluate(prologue,entry)) as [r z] eqn:Run in B2.
destruct r as [res|];[destruct res|];try discriminate B2.
all:try (lazymatch type of B2 with context[if bool_decide (?tag=strlit "EvmErr") then _ else _] => destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2] end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k) in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;split;[exact Run|split;[reflexivity|unfold set_kvar;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]|auto]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.
Lemma zero_done_tail {F}(s t:state 64 F) ret:has_word s(strlit "done")(n2w 0) ->
evaluate(startup_tail,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros Done E;cbv[startup_tail function_body guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite Done in E;cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;
cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;injection E as _ <-;reflexivity.
Qed.
End Qbmb.

Module QboD.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbA QbD.
Import QatI QN3 QOz Qee.
Import Qa0f.
Import QaWm Qm4 QQA Qa3Q Qbmb.
Lemma nonthrowing_index {F}(s t:state 64 F) tag err:code s=guest_table ->
evaluate(function_body guestFn_precompile_index,s)<>(Some(Exception tag err),t).
Proof.
intros C E.
lazymatch type of E with evaluate(?body,s)=_=>let form:=eval cbv [function_body guestFn_precompile_index panLang.body] in body in change body with form in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|discriminate E].
unfold lookup_code in E;rewrite C,zero_lookup_args in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(zero_bytes,_))as[[res|]u]eqn:Call in E;[destruct res|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[o z]eqn:Tail in E;injection E as -> _;exact(nonthrowing_loop_sound(q,st)eq_refl tag err z Tail)end.
- injection E as -> -> <-;lazymatch type of Call with evaluate(?x)=_=>exact(nonthrowing_loop_sound x eq_refl tag err _ Call)end.
Qed.
Definition lookup_falls_through(r:option(result 64)):=match r with
|Some(panSem.Return _)|Some(Exception _ _)=>False|_=>True end.
Lemma missed_lookup_outcome {F} (s t:state 64 F) addr r:
mapped s ->has_word s(strlit "ca")addr ->index_misses s addr ->
evaluate(lookup_branch,s)=(r,t) ->lookup_falls_through r.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn [lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval] in E.
rewrite Ca in E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite(proj1 M),index_declaration in E.
destruct(_ && _)%bool in E;[|injection E as <- _;exact Logic.I].
destruct(clock s=?0) in E;[injection E as <- _;exact Logic.I|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_precompile_index,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_precompile_index,entry)) as [out last] eqn:Run in E.
destruct out as [res|];[destruct res|];try solve[injection E as <- _;exact Logic.I].
- rewrite(Miss entry last v eq_refl eq_refl Run) in E.
destruct(_ && _)%bool in E;[|injection E as <- _;exact Logic.I].
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
lazymatch type of E with context[FLOOKUP (locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi")) with (Some(ValWord(n2w 0:word 64))) in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;injection E as <- _;exact Logic.I.
- exfalso;eapply nonthrowing_index;[exact(proj1 M:code entry=guest_table)|exact Run].
Qed.
End QboD.

Module QaY5.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbA QbD.
Import QatI QN3 QOz Qee.
Import Qa0f.
Import QboD QaWm Qbmb QqP.
Definition ordinary_dispatch_exit(r:option(result 64)):=match r with
|Some(panSem.Return v)=>v=ValWord(n2w 0)|Some(Exception _ _)=>False|_=>True end.
Lemma missed_dispatch_exit {F} (s t:state 64 F) msg addr r:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
index_misses s addr ->evaluate(prologue_dispatch,s)=(r,t) ->ordinary_dispatch_exit r.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0)) as [->|Nz].
{ destruct(proj2(zero_address_dispatch s t msg r Msg Ca E))as[->| ->];exact Logic.I || reflexivity. }
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in E;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as <- _;exact Logic.I. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca) as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st) in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord addr)) in E.
assert(Guard:bool_decide(addr=n2w 0)=false) by (destruct(bool_decide(addr=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn [word_cmp ValWord] in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry)) as [o u] eqn:P in E.
pose proof(missed_lookup_outcome entry u addr o M eq_refl Miss P) as Choice.
destruct o as[res|].
- injection E as <- _;destruct res;exact Logic.I || contradiction.
- change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn lookup_suffix)in E;cbn [lookup_suffix prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as <- _;reflexivity || exact Logic.I.
Qed.
Definition quiet_start_case {F}(s:state 64 F) msg:=
quiet_transfer s msg /\exists addr,gas_cell s msg 104=panSem.Word addr /\(addr=n2w 0 \/index_misses s addr).


Theorem quiet_start_memory {F}(s t:state 64 F) child msg addr ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=panSem.Word msg ->
quiet_transfer s msg ->gas_cell s msg 104=panSem.Word addr ->(addr=n2w 0 \/index_misses s addr) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros M Ev Ptr Quiet Code Miss Run.
destruct(frame_start_done_path s t ret (proj1 M) Run)as(en & z & before & last & Frame & Ce & Path & Tail & End).
assert(Data:memory_globals en=memory_globals s)by exact(f_equal (@memory_globals F) Frame).
assert(Map:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
assert(V:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(P:gas_cell en child 112=panSem.Word msg)by(change(gas_cell(state_frame en) child 112=panSem.Word msg);rewrite Frame;exact Ptr).
assert(Q:quiet_transfer en msg)by(change(quiet_transfer(state_frame en)msg);rewrite Frame;exact Quiet).
assert(Ca:gas_cell en msg 104=panSem.Word addr)by(change(gas_cell(state_frame en) msg 104=panSem.Word addr);rewrite Frame;exact Code).
assert(H:forall r,r<>Some Error ->evaluate(prologue,en)=(r,z) ->memory_globals z=memory_globals s /\ordinary_dispatch_exit r).
{ intros r Good Body;destruct(quiet_prologue_dispatch en z child msg r Ce V P Q Good Body)
as[(-> & Pure)|(mid & out & Pre & Msg & Pure & Dispatch & Post)].
- split;[exact(eq_trans Pure Data)|exact Logic.I].
- assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Pre Map).
assert(Mem:memory mid=memory en)by exact(f_equal fst Pure).
assert(Z:gas_cell mid msg 104=panSem.Word addr)by(unfold gas_cell;rewrite Mem;exact Ca).
destruct Miss as[->|Miss].
+ destruct(zero_address_dispatch mid out msg r Msg Z Dispatch)as(Keep & Choice).
split;[exact(eq_trans Post(eq_trans Keep(eq_trans Pure Data)))|destruct Choice as[->| ->];exact Logic.I || reflexivity].
+ assert(MissMid:index_misses mid addr)by(intros entry final v Same;apply(Miss entry final v(eq_trans Same(eq_trans Pure Data)))).
split;[exact(eq_trans Post(eq_trans(missed_dispatch_memory mid out msg addr r Mid Msg Z MissMid Dispatch)(eq_trans Pure Data)))|exact(missed_dispatch_exit mid out msg addr r Mid Msg Z MissMid Dispatch)]. }
destruct Path as[(v & B & Same & Done)|(err & handler & B & _)].
- destruct(H (Some(panSem.Return v)) ltac:(discriminate) B)as(Pure & Ret);change(v=ValWord(n2w 0))in Ret;subst v.
exact(eq_trans End(eq_trans(zero_done_tail before last ret Done Tail)(eq_trans Same Pure))).
- exact(False_rect _ (proj2(H (Some(Exception(strlit "EvmErr")err)) ltac:(discriminate) B))).
Qed.
End QaY5.

Module Qjy.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import Qaq QaC.
Local Opaque guestAst guest_table evaluate.
Import QBb QfC Q2g ProtectedGlobal Qah QqP QaY5 QU Qab Qae Qad Qul Qaw Qaj QQ.
Import Parameters.

Definition startup_table_keys:=map strlit ["bs";"ts";"heap_ptr"].
Example handler_table_keys:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)startup_table_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma exception_frame_keys {F}(s t:state 64 F) ev rec err rv keys:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)keys=true ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside ev rec a ->memory t a=memory s a).
Proof.
intros Checked M [empty Empty] Ev Rec Frame Sep Err Run.
assert(Room:w2n ev+280<=dimword 64) by(destruct Frame as (_ & R & _);change(w2n ev+280<=2965299200) in R;change(dimword 64) with 18446744073709551616;lia).
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 192) as [spill] eqn:S;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
split.
- intros k H;rewrite forallb_forall in Checked;exact(full_globals_sound k _ (preserves_key_sound k 5) exception_fn (Checked k H) s t _ (proj1 M) Run).
- exact(handler_writes_only s t ev rec empty err reg spill spent rv (proj1 M) Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run).
Qed.
Lemma exception_table_frame {F}(s t:state 64 F) ev rec err rv:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside ev rec a ->memory t a=memory s a).
Proof. exact(exception_frame_keys s t ev rec err rv startup_table_keys handler_table_keys). Qed.
Import Qa0f QaWm QaU Qa2F Qbl2 QfC Qev.
Lemma quiet_prologue_data {F}(s entry z:state 64 F) child r:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->quiet_system_message s child ->
state_frame entry=state_frame s ->r<>Some Error ->evaluate(prologue,entry)=(r,z) ->memory_globals z=memory_globals s.
Proof.
intros M Ev (msg & addr & Ptr & Transfer & Code & Miss) Eq Good Body.
pose proof(f_equal (@memory_globals F) Eq) as Mem;change(memory_globals entry=memory_globals s) in Mem.
assert(G:globals entry=globals s) by exact(f_equal snd Mem).
assert(MemEq:memory entry=memory s) by exact(f_equal fst Mem).
assert(V:FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child)) by(rewrite G;exact Ev).
assert(P:gas_cell entry child 112=panSem.Word msg) by(unfold gas_cell;rewrite MemEq;exact Ptr).
destruct(prologue_domains entry z child msg r V P Body Good) as (D & A).
assert(T:gas_cell entry msg 136=panSem.Word(n2w 0)) by(unfold gas_cell;rewrite MemEq;exact Transfer).
destruct(ordinary_prologue_dispatch entry z child msg r V D P A T Body) as (last & Dispatch & End).
assert(Z:gas_cell (prologue_entry entry msg) msg 104=panSem.Word addr) by(change(memory entry (msg+n2w 104)%w=panSem.Word addr);rewrite MemEq;exact Code).
assert(Map:mapped(prologue_entry entry msg)) by(change(mapped(state_frame entry));rewrite Eq;exact M).
assert(Last:memory_globals last=memory_globals(prologue_entry entry msg)).
{ destruct Miss as [->|[Miss|Flag]].
- exact(no_code_dispatch_memory (prologue_entry entry msg) last msg r eq_refl Z Dispatch).
- apply(guarded_dispatch_memory (prologue_entry entry msg) last msg addr r Map eq_refl Z);[left|exact Dispatch].
intros u fin rv Data;apply(Miss u fin rv(eq_trans Data Eq)).
- apply(guarded_dispatch_memory (prologue_entry entry msg) last msg addr r Map eq_refl Z);[right|exact Dispatch].
unfold gas_cell in *;change(memory entry(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite MemEq;exact Flag. }
exact(eq_trans End(eq_trans Last Mem)).
Qed.

Theorem quiet_start_keys {F}(s t:state 64 F) child rec ret keys:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)keys=true ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside child rec a ->memory t a=memory s a).
Proof.
intros Checked M Empty Ev Cur Fr Gap Quiet Run.
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
(forall k,List.In k keys ->FLOOKUP(globals before)k=FLOOKUP(globals s)k) /\
forall a,handler_outside child rec a ->memory before a=memory s a).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z child (Some(panSem.Return v)) M Ev Quiet Entry ltac:(discriminate) Body))as Same.
injection Same as Mt Gt;rewrite Mt,Gt;auto.
- pose proof(quiet_prologue_data s en z child (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Quiet Entry ltac:(discriminate) Body)as Same.
destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst) Same)as St;pose proof(f_equal fst St:memory st=memory s)as Mt;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(Em:empty_word st)by(unfold empty_word in *;now rewrite Gt).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(exception_frame_keys st u child rec err rv keys Checked Mst Em V R Fr Gap Loc Hand)as(Keys & Keep).
destruct(handler_stops_pc st u child rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
pose proof(f_equal (@memory_globals F) Res)as Before;change(memory_globals before=memory_globals u)in Before;injection Before as Bm Bg.
rewrite Bg,Bm;split;[exact Cu|split];[intros k H;rewrite(Keys k H),Gt|intros a H;rewrite(Keep a H),Mt];reflexivity. }
destruct Pre as(R & K & W);destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Writes).
injection End as Mt Gt;rewrite Mt,Gt,Gl;split;[exact K|intros a Away].
destruct Writes as[E|(_ & Safe)];[rewrite E|rewrite Safe by exact(proj2 Away)];exact(W a Away).
Qed.

Theorem quiet_start_table_words {F}(s t:state 64 F) child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside child rec a ->memory t a=memory s a).
Proof. exact(quiet_start_keys s t child rec ret startup_table_keys handler_table_keys). Qed.

Theorem quiet_start_owns_tables {F}(s t:state 64 F) child rec ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q G Run.
destruct(quiet_start_table_words s t child rec ret M Empty Ev Cur Fr Gap Q Run)as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
apply(message_tables_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp G Hp);try assumption.
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp.
- lia.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
change(w2n heap_limit)with scratchStart in Hi;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qjy.

Module QUw.
Import Qxk.
Import Qaw.
Import Qc7 QaS Qbz.
Import Qvy Qcd.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0.
Import QqO QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx Qad5 Qb2 QdY QcV Qc4 Qb1.
Import QeC Qeq QoP Qk3.

Import QPJ QGr Qh0 QER Q2K.
Import QiI.

Import QRT Qjn.
Import QbL Qjy Qmz QfC Qbx QZ Qco QaS Qvd Qg8 QbS Qa7 QaK.
Theorem launch_driver_table_path input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_launch_tail s ->lower<=clock s ->active_child s child ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached process_launch_tail s (function_body guestFn_frame_start)en /\state_frame en=state_frame s /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail s driver head /\state_frame head=state_frame mid /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
(quiet_system_message s child ->active_message_tables head bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start U P Site Time Ev G Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower s child D U P Site Time Ev)as(rec & Fr & Cur & Floor & Gap).
destruct(returning_sequence start_call driver_tail s t _ eq_refl Run)as(next & Call & Tail).
destruct(returning_local_call s next None _ _ Call)as(p & ls & sh & rv & mid & Ent & Body & End & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ren:reached process_launch_tail s (function_body guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached process_launch_tail s driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out & last & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:state_frame t=state_frame back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet;change(active_message_tables(state_frame head)bs pl rows n bo arr tx log builder msg fence first);change(state_frame head)with(state_frame next);rewrite End.
assert(Empty:empty_word en)by(exact(installed_frame_words input ctxt s0 k QG.entry_call (function_body guestFn_frame_start)en(strlit "evm_empty") D (reached_trans _ _ _ _ _ _ Site Ren) ltac:(cbn;auto))).
exact(quiet_start_owns_tables en mid child rec rv bs pl rows n bo arr tx log builder msg fence first Ms Empty Ev Cur Fr Floor Gap Quiet G Body).
Qed.
End QUw.

Module Qjf.
Import QRH.
Import Qxk.
Import Qaw.
Import Qc7 QaS Qbz.
Import Qvy Qcd.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqO QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx Qad5 Qb2 QdY QcV Qc4 Qb1.
Import QeC Qeq QoP Qk3.

Import QPJ QGr Qh0 Qa7 QER Q2K.
Import QiI.
Import QaS.
Import Q9N Qmz QaiK QRT Qco Qjn Q2g QfC QUw QaD.
Import QbA Qfd Qaq Qlu QfH Qca QbL Qe6 Qbk Qah QaK.
Lemma exception_table_frame {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k (List.map strlit ["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Member;refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(frame_message_tables s t bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor.
- exact Hp.
- unfold heap_ptr_at;rewrite Keys by(left;reflexivity);exact Hp.
- exact Al.
- lia.
- apply Keys;right;left;reflexivity.
- apply Keys;right;right;left;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- intros a Bound;assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:handler_outside ev rec a).
{ change(w2n heap_limit)with scratchStart in Hi;destruct Fr as(Lo & Top & _);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(mapped_handler_cell s t ev rec err rv a (memory s a) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run))).
Qed.
End Qjf.

Module Qiw.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbD.
Import QatI QN3 QOz Qee.
Import QaqL.
Import QaA6 QaAg Q09 QaA7 QjF.
Import QBY QeB QOB QazN Qaq9 QbA QsZ Qayb Qo7 Qcc QhS Qc0.
Import Qej QaBz.
Import QAv.
Import QBf.
Lemma returning_push_tail_frame {F}(s t:state 64 F) ev base sp ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(gas_load(strlit "ev")8)=Some(ValWord base) ->
has_word s(strlit "sp")sp ->w2n base+32*w2n sp+32<dimword 64 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(push_tail,s)=(Some(panSem.Return ret),t) ->
forall a,outside_interval(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros Ev Base Sp Room Width Run a Gap Slot.
assert(A:=push_slot_address s base sp Base Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply frame_slot_offset;lia).
rewrite push_tail_shape in Run;destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & Tail).
destruct(bounded_store_effect push_address (Var Local(strlit "v")) s u None _ 32 A ltac:(lia) ltac:(intros v V;pose proof(Width v V);lia) Put)as(G & Write).
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & _).
assert(SpU:has_word u(strlit "sp")sp)by(unfold has_word;rewrite Loc;exact Sp).
assert(EvU:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(return_after_store _ _ _ _ _ _ Tail)as(z & Inc & End).
destruct(stored_word u z _ _ _ _ (gas_address_eval u _ ev 16 EvU)
(QU.increment_eval u _ sp (n2w 1) SpU) Inc)as(_ & _ & Fr).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
change(memory z a=memory s a);rewrite(Fr a Slot);apply Write;rewrite Addr;exact Gap.
Qed.
Theorem returning_stack_push_frame {F}(s t:state 64 F) ev base capacity sp ret:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n sp+32<dimword 64 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
forall a,outside_interval(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Frame Ev Base Sp Cap Room Limit Bound Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp (Some(panSem.Return ret)) (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity (Some(panSem.Return ret)) (frame_slot_read x ev 232 capacity Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x) in Body.
assert(S:has_word y(strlit "sp")sp /\has_word y(strlit "cap")capacity) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as (S & C).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
rewrite S,C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true) by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body;rewrite S in Body;cbn [ValWord word_cmp] in Body.
destruct(bool_decide(sp=n2w 1024)) eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity) in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
assert(LoadedValue:eval y(gas_load(strlit "ev")8)=Some(ValWord base)).
{ apply(frame_slot_read y ev 8 base Ev);[apply(scalar_frame_access s ev 8 M Frame);vm_compute;congruence|exact Base]. }
intros a Gap Slot;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
exact(returning_push_tail_frame y v ev base sp ret Ev LoadedValue S Bound Wid Body a Gap Slot).
Qed.
End Qiw.

Module Qf2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qjf Qee QbL Qfd QaF QaO.
Import Qaj QeB Qim Qa4 Qiw QiD Qej QY QZ.


Lemma scratch_frame_slot_disjoint ev i a:frame_record ev ->i<280 ->w2n a<scratchStart ->a<>(ev+n2w i)%w.
Proof.
intros(L & H & _) I Low E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Example push_table_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(function_body guestFn_stack_push))table_global_keys=true.
Proof. vm_compute;reflexivity. Qed.
End Qf2.

Module QbPb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import Qbp Qag Qcc QeY Qbt Qyn QbC Qa4 Qbg Qa7 Qan Qab Qaf.
Import QbO QaF.
Lemma selected_opcode_reached {F}(root:prog 64)(start s:state 64 F) op:
has_word s(strlit "op")op ->forall p depth leaf,dispatch_route op p=Some(depth,Some leaf) ->
reached root start p s ->reached root start leaf s.
Proof.
intros Arg p;induction p;intros depth leaf R At;cbn[dispatch_route]in R;try discriminate R.
- destruct(call_return p1 p2)eqn:Cut;[injection R as _ <-;exact At|].
destruct(dispatch_route op p1)as[[n[q|]]|]eqn:Left;[| |discriminate R].
+ injection R as _ <-;apply(IHp1 n q eq_refl);eapply reached_child;[exact At|constructor].
+ destruct(dispatch_route op p2)as[[j[l|]]|]eqn:Right;[|discriminate R|discriminate R].
injection R as _ <-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|apply seq_right_run;exact(proj1(dispatch_route_sound _ _ _ Left s Arg))].
- destruct(dispatch_guard op e)as[b|]eqn:Test;[|discriminate R].
pose proof(dispatch_guard_sound _ _ _ s Arg Test)as Guard;destruct b.
+ destruct(dispatch_route op p1)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _ <-;apply(IHp1 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s (n2w 1) Guard)].
+ destruct(dispatch_route op p2)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _ <-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s (n2w 0) Guard)].
- injection R as _ <-;exact At.
- injection R as _ <-;exact At.
Qed.
End QbPb.

Module Qea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import Qbp Qag Qcc QeY Qbt Qyn QbC Qa4 Qbg Qa7 Qan Qab Qaf.
Import Qel QbPb Qao QbO.
Fixpoint effect_function(boundary:funname->bool)(fuel:nat)(f:funname):bool:=
if boundary f then true else match fuel with O=>false|S n=>
match FLOOKUP guest_table f with Some(_,(body,_))=>checked_effects(effect_function boundary n)body|None=>false end end.
Definition opcode_effect_check boundary fuel op:=match dispatch_route op dispatcher with
| Some(_,Some p)=>checked_effects(effect_function boundary fuel)p|_=>false end.
Local Opaque guest_table guestAst dispatcher arithmetic_reader arithmetic_read_only invariant_check evaluate.
Section opcode_effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis M:mapped start.
Lemma checked_function_invocation fuel:forall site f args,effect_function boundary fuel f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Proof using Type*.
induction fuel as[|n IH];intros site f args Check Here;cbn[effect_function]in Check;destruct(boundary f)eqn:Action.
1,3:exact(writers site f args Action Here).
1:discriminate Check.
intros x p ls rt r t At Px Enter Run Flow;destruct(FLOOKUP guest_table f)as[[params[b sh]]|]eqn:Fn in Check;[|discriminate Check].
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Inside:reached root start b(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
apply(checked_effects_sound root start P transfer _ IH M b Check _ r t Inside (transfer x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Px) Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
Theorem checked_opcode_effects fuel op s t r:
opcode_effect_check boundary fuel op=true ->has_word s(strlit "op")op ->reached root start dispatcher s ->P s ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof using Type*.
intros Check Arg At Prior Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[j[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
pose proof(selected_opcode_reached root start s op Arg dispatcher j p R At)as Site.
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Route & _);rewrite Route in Run.
apply(checked_effects_sound root start P transfer _ (checked_function_invocation fuel) M p Check s r t Site Prior Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End opcode_effects.
End Qea.

Module QdV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qjf Qee QbL Qfd QaF QaO.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Definition stack_effect f:=member_name mark_slot_helpers f || bool_decide(f=strlit "stack_pop") || bool_decide(f=strlit "stack_push").
Definition writable_stack {F}(s:state 64 F)ev:=exists base sp cap fp top,
gas_cell s ev 8=panSem.Word base /\gas_cell s ev 16=panSem.Word sp /\gas_cell s ev 232=panSem.Word cap /\w2n sp<=w2n cap /\0<w2n cap<=1024 /\
scratchStart<=w2n base /\w2n base+32*w2n cap<dimword 64 /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp /\w2n fp<=w2n top.
Lemma stack_push_entry_width {F}(s:state 64 F) args b ls rt:
code s=guest_table ->QJ.entry_call s(strlit "stack_push")args b ls rt ->
b=function_body guestFn_stack_push /\forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
intros C(vs & _ & L & _).
assert(D:FLOOKUP guest_table(strlit "stack_push")=Some([(strlit "v",quad_shape)],(function_body guestFn_stack_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool eqn:Accept in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|]. apply andb_true_iff in Accept as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|? v ? tl Shape Tail];subst;inversion Tail;subst.
destruct(shape_is_quad v(eq_sym Shape))as(a & b & c & d & ->).
intros val V;injection V as <-;reflexivity.
Qed.
End QdV.

Module Qir.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qjf Qee QbL Qfd QaF QaO.
Definition handler_global_keys:=List.map strlit ["ev";"cur_cont";"evm_empty"].




Local Opaque dispatcher evaluate guest_table.
End Qir.

Module QAM.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbD.
Import QatI QN3 QOz Qee.
Import QaqL.
Import QaA6 QaAg Q09 QaA7 QjF.
Import QBY QeB QOB Qaq9 QbA QsZ Qayb Qo7 Qcc QhS Qc0.
Import Qej QaBz.
Import QAv.
Import Qfj QcP Qha QrS Qa0 Qa8 QaC QazN.
Import QaUk QgP QaB.
Import Parameters.
Import QaK Qf2 QJx QHs Qqj.
Definition scratch_heap_frame {F}(s t:state 64 F):=forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Lemma growth_install_heap {F}(s t:state 64 F)ev ns sp cap:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "ns")ns ->has_word s(strlit "sp")sp ->has_word s(strlit "ncap")cap ->
scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=dimword 64 ->evaluate(grow_install,s)=(None,t) ->scratch_heap_frame s t /\active_child t ev /\gas_cell t ev 8=panSem.Word ns /\locals t=locals s /\gas_cell t ev 232=panSem.Word cap /\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(seq_done _ _ _ _ Run)as(u & Copy & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & Base & Size).
destruct(Qfj.copy_call_range s u (Var Local(strlit "ns")) (gas_load(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]) ns (32*w2n sp) (proj1 M) Ns (times_slot_bytes _ _ _ Sp)
ltac:(change(dimword 64)with 18446744073709551616;lia) Fit Copy)as(Loc & Around).
pose proof(globals_check_sound _ copy_globals_env grow_copy eq_refl s u _ (proj1 M) Copy)as Gu.
assert(Eu:active_child u ev)by(unfold active_child;rewrite Gu;exact Ev).
assert(Nu:has_word u(strlit "ns")ns)by(unfold has_word;rewrite Loc;exact Ns).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns)) Base)as(_ & New & B).
destruct(store_keeps_bindings _ _ _ _ Base)as(Lv & Gv).
assert(Ev':active_child v ev)by(unfold active_child;now rewrite Gv,Gu).
assert(Cv:has_word v(strlit "ncap")cap)by(unfold has_word;rewrite Lv,Loc;exact Cap).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap)) Size)as(_ & NewCap & Z).
destruct(store_keeps_bindings _ _ _ _ Size)as(Lt & Gt).
split;[intros a Small;rewrite Z,B by(apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]);apply Around;left;lia|].
split;[unfold active_child;now rewrite Gt,Gv,Gu|split;[unfold gas_cell;rewrite Z;[exact New|intro E;apply offset_equal in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem growth_alloc_heap {F}(s t:state 64 F)ev sp capacity fp top:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "sp")sp ->has_word s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(grow_alloc,s)=(None,t) ->scratch_heap_frame s t /\active_child t ev /\locals t=locals s /\exists base,gas_cell t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*w2n capacity<=w2n top /\gas_cell t ev 232=panSem.Word capacity /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(bind_done_state _ _ _ _ _ s t E) as (vs & b & ls & rt & val & u & z & A & L & B & Install & ->).
pose proof(times_slot_bytes _ _ _ Cap) as Bytes.
cbn [extra.OPT_MMAP] in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),scratch_lookup_sized in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64) in *.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in B end.
destruct(scratch_sized_return bytes entry u val (proj1 M) eq_refl B) as (p & low & H & Fp & Lower & Fits & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in H;rewrite Hi in H;injection H as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Fp;rewrite Lo in Fp;injection Fp as <-.
set(ns:=scratch_base bytes top) in *;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity) by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(mapped_preserved _ _ _ _ B M).
assert(Ex:active_child x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:has_word x(strlit "sp")sp /\has_word x(strlit "ncap")capacity)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(growth_install_heap x z ev ns sp capacity Map Fr Ex eq_refl (proj1 K)(proj2 K) ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt top);lia) Install)as(Copy & Active & Ptr & Loc & NewCap & Gl).
split;[|split;[exact Active|split;[unfold leave_local;cbn[locals set_locals];rewrite Loc;apply restore_single|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(leave_local s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Small;change(memory z a=memory s a);rewrite(Copy a Small);exact(f_equal(fun mem=>mem a) Mem).
Qed.
End QAM.

Module Qwm.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbD.
Import QatI QN3 QOz Qee.
Import QaqL.
Import QaA6 QaAg Q09 QaA7 QjF.
Import QBY QeB QOB Qaq9 QbA QsZ Qayb Qo7 Qcc QhS Qc0.
Import Qej QaBz.
Import QAv.
Import Qfj QcP Qha QrS Qa0 Qa8 QaC QazN.
Import QaUk QgP QaB.
Import Parameters.
Import QaK Qf2 QJx QHs Qqj.
Import QNA QAM QBf Qiw Qcs QeP Qah QbH.
Lemma growth_body_heap {F} (s t:state 64 F) ev sp cap fp top:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(grow_body,s)=(None,t) ->scratch_heap_frame s t /\active_child t ev /\locals t=locals s /\exists base,gas_cell t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*increase_capacity cap<=w2n top /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64) by(unfold size;change(dimword 64) with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul [Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn [eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite <-(n2w_w2n cap) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn [grow_body evaluate_body] in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq clamp_operand grow_alloc,x) with (o,u)=>(o,leave_local s u (strlit "ncap")) end=(None,t)) in E.
destruct(evaluate(Seq clamp_operand grow_alloc,x)) as [r u] eqn:B in E;injection E as -> <-.
destruct(seq_done _ _ _ _ B) as (y & Clamp & Alloc).
pose proof(clamp_result x y size eq_refl Fit Clamp) as Y.
set(n:=increase_capacity cap).
assert(Ncap:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,increase_capacity;change(dimword 64) with 18446744073709551616;lia]).
assert(Env:memory_globals y=memory_globals s /\ mapped y /\locals y=locals s |+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,increase_capacity;fold size;destruct(N.ltb_spec 1024 size) as [Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn [set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as (Eq & My & Loc);pose proof(f_equal snd Eq) as G;change(globals y=globals s) in G.
assert(Keys:has_word y(strlit "sp")sp /\has_word y(strlit "ncap")(n2w n))by(unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:active_child y ev)by(unfold active_child;now rewrite G).
destruct(growth_alloc_heap y u ev sp (n2w n) fp top My Fr Ey (proj1 Keys)(proj2 Keys)
ltac:(rewrite G;exact Hi) ltac:(rewrite G;exact Lo) Floor O ltac:(rewrite Ncap;unfold n,increase_capacity;lia) ltac:(rewrite Ncap;apply N.le_min_l) Alloc)as(Keep & Eu & Lu & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
split;[intros a Small;change(memory u a=memory s a);rewrite(Keep a Small);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold leave_local;cbn[set_locals locals];rewrite Lu,Loc;apply restore_single|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem grown_push_heap_and_fields {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->scratch_heap_frame s t /\(w2n top<=w2n ev ->exists base,gas_cell t ev 8=panSem.Word base /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)) /\scratchStart<=w2n base /\w2n base+32*increase_capacity cap<=w2n top /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x) in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return ret),v)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(stack_growth_test,y)) as [[out|] mid] eqn:Test.
{ injection Body as -> ->;pose proof(growth_test_normal y v sp cap _ (proj1 K) (proj2 K) At (proj2 Range) Test) as R.
exfalso;exact(falls_through_sound grow_body eq_refl y v _ R). }
rename Body into After.
destruct(growth_body_heap y mid ev sp cap fp top M Fr Ev (proj1 K)(proj2 K) Hi Lo Floor Ordered At Range (growth_test_normal y mid sp cap _ (proj1 K)(proj2 K) At (proj2 Range) Test))as(Keep & Em & Loc & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
assert(Sm:has_word mid(strlit "sp")sp) by(unfold has_word;rewrite Loc;apply K).
pose proof(below_limit_tail mid v sp _ Sm ltac:(lia) After) as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(mapped_preserved _ _ _ _ Test (M:mapped y))as Mm.
assert(Read:eval mid(gas_load(strlit "ev")8)=Some(ValWord ns))by(apply(frame_slot_read mid ev 8 ns Em);[apply(scalar_frame_access mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a Small;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(returning_push_tail_frame mid v ev ns sp ret Em Read Sm ltac:(unfold increase_capacity in Span;pose proof(w2n_lt top);lia) Wid Tail a)as W.
rewrite W;[exact(Keep a Small)|left;lia|exact(scratch_frame_slot_disjoint ev 16 a Fr ltac:(lia) ltac:(lia))].
- intro Top;assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
destruct(push_tail_updates_height mid v ev ns sp (n2w(increase_capacity cap)) ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia) ltac:(rewrite Sz;unfold increase_capacity;lia) Wid Tail)as(Gl & Ptr & CapV & Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold gas_cell in *;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
Theorem returning_grown_push_heap {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->scratch_heap_frame s t.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
exact(proj1(grown_push_heap_and_fields s t ev sp cap fp top ret M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E)).
Qed.
End Qwm.

Module QdN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qjf Qee QbL Qfd QaF QaO.
Import Qaj QeB Qim Qiw QiD QY.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV QI7 QOi QcY Qej Qax Qk1 QZ.
Import Qag Qg0 QNA QAv QAM Qwm Qqj QHs QBf QaC QaI QbA Qc0.
Definition placed_stack {F}(s:state 64 F)ev:=exists base sp cap fp top,
gas_cell s ev 8=panSem.Word base /\gas_cell s ev 16=panSem.Word sp /\gas_cell s ev 232=panSem.Word cap /\
w2n sp<=w2n cap /\0<w2n cap<=1024 /\scratchStart<=w2n base /\w2n base+32*w2n cap<=w2n ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n fp /\w2n fp<=w2n top /\w2n top<=w2n ev.
Lemma placed_stack_writable {F}(s:state 64 F)ev:placed_stack s ev ->writable_stack s ev.
Proof.
intros(b & h & cap & fp & top & B & H & C & Size & Limit & Floor & Gap & T & Fp & Low & Order & _).
exists b,h,cap,fp,top;repeat first[assumption|split|pose proof(w2n_lt ev);lia].
Qed.
Lemma placed_stack_same_data {F}(s t:state 64 F)ev:memory_globals t=memory_globals s ->placed_stack s ev ->placed_stack t ev.
Proof.
intros E(b & h & cap & fp & top & Facts);exists b,h,cap,fp,top;unfold gas_cell in *;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);exact Facts.
Qed.
Lemma room_push_placed {F}(s t:state 64 F)ev base sp cap fp top rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->placed_stack t ev.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap)by(unfold y,x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(room_growth_skipped y sp cap (proj1 K)(proj2 K) Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(push_tail_updates_height y v ev base sp cap rv M Fr Ev Base Cap (proj1 K) Gap Room Wid (below_limit_tail y v sp _ (proj1 K) ltac:(lia) Body))as(Gl & New & Capacity & Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
exists base,(sp+n2w 1)%w,cap,fp,top;unfold gas_cell in *;rewrite Mem,Globals,Gl.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
repeat first[assumption|split|lia].
Qed.
End QdN.

Module QJ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import asm.
Import panLang.
Import Qaj QaI Qu4 Qtz QbM Qe6 QDI QZ QaC QpT QaF QaO QdL Qc5 Qfs.
Import lemmas.
Import Qba Qty QaM QbQ QaB QgT.
Definition no_continuation (r:option(result 64)):=match r with None|Some(panSem.Return _)=>False|_=>True end.
Definition rejects_empty_stack (p:prog 64):=forall F(s:state 64 F),
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
let '(r,t):=evaluate(p,s)in no_continuation r /\state_frame t=state_frame s.
Local Opaque guest_table evaluate.
Lemma empty_stack_pop_rejects:rejects_empty_stack(function_body guestFn_stack_pop).
Proof.
intros F s C Empty;rewrite evaluate_eqn;cbn[function_body guestFn_stack_pop body evaluate_body].
lazymatch goal with |-context[eval s ?e]=>change(eval s e)with(eval s(gas_load(strlit "ev")16))end;rewrite Empty.
destruct(bool_decide _);[|split;exact I || reflexivity].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with |-context[eval ?st ?g]=>assert(On:eval st g=Some(ValWord(n2w 1)))by reflexivity;rewrite On end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbn iota;rewrite(evaluate_eqn(Raise _ _));cbn[evaluate_body eval].
destruct(FLOOKUP _ _);[destruct(_ && _)%bool|];split;exact I || reflexivity.
Qed.
Definition starts_stack_pop(p:prog 64):=match p with DecCall _ _ f [] _=>bool_decide(f=strlit "stack_pop")|_=>false end.
Lemma starts_pop_rejects p:starts_stack_pop p=true ->rejects_empty_stack p.
Proof.
unfold starts_stack_pop;destruct p;try (intro Bad;discriminate Bad).
lazymatch goal with |-context[DecCall _ _ _ ?args _]=>destruct args as[|x xs]end;[|intro Bad;discriminate Bad].
intro Name;apply bool_decide_spec in Name;subst.
intros F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP];rewrite C.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(function_body guestFn_stack_pop,?en0)]=>set(en:=en0)end;pose proof(empty_stack_pop_rejects F en C Empty)as Out.
destruct(evaluate(function_body guestFn_stack_pop,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.
Definition pop_leaf(p:prog 64):=match p with Seq(Call(Some(None,None))f _) _=>
match FLOOKUP guest_table f with Some(_,(b,_))=>starts_stack_pop b|_=>false end|_=>false end.
Lemma pop_leaf_rejects p:pop_leaf p=true ->rejects_empty_stack p.
Proof.
unfold pop_leaf;destruct p;try(intro Bad;discriminate Bad);destruct p1;try(intro Bad;discriminate Bad).
match goal with k:option(option _ * option _) |- _=>destruct k as[[[d|][h|]]|]end.
all:try solve [intro B;change(false=true)in B;discriminate B].
intro Check;cbn iota in Check.
lazymatch type of Check with context[FLOOKUP guest_table ?fn]=>destruct(FLOOKUP guest_table fn)as[[params[b rt]]|]eqn:Fn in Check end;[|discriminate Check].
intros F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I || reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(starts_pop_rejects b Check F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.
Definition pop_opcode op:=match dispatch_route op dispatcher with Some(_,Some leaf)=>pop_leaf leaf|_=>false end.
Local Opaque dispatcher.
Theorem empty_pop_dispatch {F}(s t:state 64 F) op r:
pop_opcode op=true ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->
no_continuation r /\state_frame t=state_frame s.
Proof.
intros Check Arg C Empty Run;unfold pop_opcode in Check;destruct(dispatch_route op dispatcher)as[[depth[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Route & _);rewrite Route in Run.
pose proof(pop_leaf_rejects p Check F s C Empty)as Out;rewrite Run in Out;exact Out.
Qed.
End QJ3.

Module Qhp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Definition effect_helpers:=mark_slot_helpers++List.map strlit ["stack_pop";"stack_push"].
Example effect_handler_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)handler_global_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma effect_member f:stack_effect f=true ->List.In f effect_helpers.
Proof.
unfold stack_effect,effect_helpers;repeat rewrite orb_true_iff;intros[[Slot|Pop]|Push];apply in_or_app.
- left;exact(member_name_in _ _ Slot).
- right;apply bool_decide_spec in Pop;subst;now left.
- right;apply bool_decide_spec in Push;subst;right;now left.
Qed.
End Qhp.

Module Qii.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qjf Qee QbL Qfd QaF QaO.
Import Qaj QeB Qim Qiw QiD QY.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV QI7 QOi QcY Qej Qax Qk1 QZ.
Import Qag Qg0 QNA QAv QAM Qwm Qqj QHs QBf QaC QaI QbA Qc0.
Import lemmas.
Import QdN Qa6 QJ3 Qb5 QiH Qah Qhp Qel.
Lemma stack_push_placed {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->placed_stack t ev.
Proof.
intros M Fr Ev Live Width Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top).
destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ exact(room_push_placed s t ev base sp cap fp top rv M Fr Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(proj2(grown_push_heap_and_fields s t ev sp cap fp top rv M Fr Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia) Width Run)Top)as(ns & Ptr & Height & Cap & Low' & Span & Lo' & Hi' & Order').
exists ns,(sp+n2w 1)%w,(n2w(increase_capacity cap)),fp,ns.
split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia).
unfold increase_capacity in *;repeat first[assumption|split|lia].
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Live as(base & sp & cap & fp & top & _ & S & C & Size & Limit & _).
destruct(caught_stack_push s t ev sp cap ex M Fr Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
exact(placed_stack_same_data s t ev Eq Live).
Qed.
Lemma stack_pop_placed {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->placed_stack t ev.
Proof.
intros M Fr Ev Live Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top).
assert(Read:eval s(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read s ev 16 sp Ev);[apply(scalar_frame_access s ev 16 M Fr);[lia|reflexivity]|exact S]).
assert(Nonzero:sp<>n2w 0)by(intro E;rewrite E in Read;pose proof(empty_stack_pop_rejects F s (proj1 M) Read)as Bad;rewrite Run in Bad;exact(proj1 Bad)).
assert(Pos:0<w2n sp)by(destruct(N.eq_dec(w2n sp)0);[exfalso;apply Nonzero;rewrite <-(n2w_w2n sp)at 1;now f_equal|lia]).
destruct(stack_pop_frame s t ev sp rv Ev Read Run)as(Gl & Height & Rest).
exists base,(sp-n2w 1)%w,cap,fp,top.
assert(H:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
split;[unfold gas_cell;rewrite Rest;[exact B|intro E;apply offset_equal in E;[discriminate|reflexivity|reflexivity]]|split;[exact Height|split;[unfold gas_cell;rewrite Rest;[exact C|intro E;apply offset_equal in E;[discriminate|reflexivity|reflexivity]]|]]].
rewrite Gl,H;repeat first[assumption|split|lia].
- exact(placed_stack_same_data s t ev (pop_exception_memory s t tag ex (proj1 M) Run) Live).
Qed.
End Qii.

Module QiR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qhp QdN Qa6.
Example placed_slot_keys:forallb(fun k=>forallb(preserves_key k 5)mark_slot_helpers)(List.map strlit ["scratch_ptr";"frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slot_helper_placed {F}(s t:state 64 F)f args p ls rt ev r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->placed_stack s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->placed_stack t ev.
Proof.
intros Name M Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top) Enter Run.
destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *;pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i In;assert(Away:forall j,List.In j mark_safe_slots ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(frame_slots_separate p en ev _ _ _ (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en _ (proj1 M) Safe (p,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run). }
assert(Keys:forall k,List.In k (List.map strlit ["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(preserves_key_sound k 5 f ((proj1(forallb_forall _ _))Q f (member_name_in _ _ Name)) vs p ls rt L en t r (proj1 M) Run). }
exists base,sp,cap,fp,top;rewrite !Keep by(cbn;auto);rewrite !Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End QiR.

Module Qr7.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM.
Import QlO QaW QkI Qhb QQ Qca QnT QcY Qfg Qah Qcn Qag.
Example prelude_active_pointers:keeps_key(strlit "ev")leaves_active child_prelude=true /\keeps_key(strlit "cur_cont")leaves_active child_prelude=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QJ QqR.
Lemma returning_discard_normal {F} fn args p (s t:state 64 F) out vs pc ls sh value u :
evaluate(Seq(Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->
extra.OPT_MMAP (eval s) args=Some vs -> lookup_code(code s)fn vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),u) ->
evaluate(Call(Some(None,None))fn args,s)=(None,set_locals(locals s)u).
Proof.
intros Run A L Body;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (Call _ _ _)) in Run |- *; cbn [evaluate_body] in Run |- *;rewrite A,L in Run |- *.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Body in Run |- *.
destruct(negb _);[discriminate Run|reflexivity].
Qed.
End Qr7.
