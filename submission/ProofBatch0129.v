From Candidate Require Import ProofBatch0055 ProofBatch0056 ProofBatch0054 ProofBatch0047 ProofBatch0042 ProofBatch0049 ProofBatch0004 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0043 ProofBatch0063 ProofBatch0116 ProofBatch0128 ProofBatch0046 ProofBatch0006 ProofBatch0015 ProofBatch0005 ProofBatch0037 ProofBatch0036 ProofBatch0013 ProofBatch0024 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0022 ProofBatch0016 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0045 ProofBatch0027 ProofBatch0028 ProofBatch0061 ProofBatch0012 ProofBatch0030 ProofBatch0003 ProofBatch0007 ProofBatch0020 ProofBatch0070 ProofBatch0069 ProofBatch0074 ProofBatch0059 ProofBatch0064 ProofBatch0058 ProofBatch0071 ProofBatch0073 ProofBatch0057 ProofBatch0041 ProofBatch0062 ProofBatch0025 ProofBatch0019 ProofBatch0008 ProofBatch0011 ProofBatch0118 ProofBatch0103 ProofBatch0111 ProofBatch0067 ProofBatch0089 ProofBatch0084 ProofBatch0065 ProofBatch0125 ProofBatch0120 ProofBatch0080 ProofBatch0076 ProofBatch0077 ProofBatch0072 ProofBatch0124 ProofBatch0068 ProofBatch0087 ProofBatch0114 ProofBatch0079 ProofBatch0078 ProofBatch0102 ProofBatch0066 ProofBatch0126 ProofBatch0082 ProofBatch0083 ProofBatch0094 ProofBatch0127 ProofBatch0092 ProofBatch0123 ProofBatch0121 ProofBatch0090 ProofBatch0105 ProofBatch0112 ProofBatch0095 ProofBatch0010 ProofBatch0093 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0075 ProofBatch0104 ProofBatch0060 ProofBatch0097 ProofBatch0091 ProofBatch0108 ProofBatch0088 ProofBatch0086 ProofBatch0100 ProofBatch0081 ProofBatch0109 ProofBatch0101 ProofBatch0106 ProofBatch0099 ProofBatch0098 ProofBatch0113 ProofBatch0122 ProofBatch0096.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qdzd.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import QbQN Qbg2 Qdzc.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 QGz Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco Qbn Qax6 QOF Qakp QuU Qg0 QapW.
Import Qfa QAf QZ Qbz QiQ QarA QXO Qaqt Qayz QauC QahV Qca Qaq Qh7 QR1.
Import QaFP QOq QJs QZp QGO QxF QFa Q3k Qcm Quc QayM Qpy QhK.
Import QaUA QaUB.
Import QcaB.
 
Theorem system_dispatch_recipient_local input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,en))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
dispatch_order en(child+n2w 112)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended msg 32=gas_cell en msg 32.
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
destruct(dispatch_ext_code_words_lt input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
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
destruct(delegation_guard_recipient_local input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor OrdLink Handle R)as(Recipient & _).
change(gas_cell(state_frame ended)msg 32=gas_cell en msg 32);rewrite Final,Exit,Z;change(gas_cell z msg 32=gas_cell en msg 32);rewrite Recipient;unfold gas_cell;apply Obs;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qdzd.

Module Qdze.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QbI Qb7 QxF QY QT Qah Qca QiQ QU QahV QaOX Qaqt QJs QOq QR1 Qpy QaSw Quc Qav Qbn QaDI Qcm QarA QZp QaTw Qap QZ Qaq Qak QaD QQ QFh QyR Qa6 Qab Qai Qbz Qh7 Qfa Qaf QJ QaY Qac QFa Qaa QN Qam QhK QG QGO Qad Qbe Qae.
Import QcfC Qbg2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
 
Theorem history_guard_access_words_local input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,en))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
(j=168 \/j=176) ->dispatch_order en(child+n2w j)%w ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg (j-16)=gas_cell gate msg (j-16) /\gas_cell ended child j=gas_cell gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Range:168<=j<=176)by lia.
assert(Safe:untouched_dispatch_slot j /\ j<>64 /\ j<>184)by(destruct J as[->| ->];unfold untouched_dispatch_slot;cbn;intuition lia).
destruct Safe as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n heap_limit)with scratchStart in Hi;lia).
set(x:=(msg+n2w (j-16))%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+(j-16))by(unfold x;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:dispatch_recipient_word en msg x /\dispatch_recipient_word en msg y).
{ split;[left;unfold contained_word;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a [->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad].
- exact(final_dispatch_slot en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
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
destruct(delegated_message_code_words_lt input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i [104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];destruct J as[->| ->];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite frame_slot_offset in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x (memory post x) Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(delegated_result_slot en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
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

Theorem history_dispatch_access_words_local input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,en))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
(j=168 \/j=176) ->dispatch_order en(child+n2w j)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended msg (j-16)=gas_cell en msg (j-16) /\gas_cell ended child j=gas_cell en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord J OrdLink Run.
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
destruct(dispatch_ext_code_words_lt input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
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
destruct(history_guard_access_words_local input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor J OrdLink Handle R)as(MsgKeep & Held).
split.
{ change(gas_cell(state_frame ended)msg (j-16)=gas_cell en msg (j-16));rewrite Final,Exit,Z.
change(gas_cell z msg (j-16)=gas_cell en msg (j-16));rewrite MsgKeep;unfold gas_cell;apply Obs.
left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(gas_cell(state_frame ended)child j=gas_cell en child j);rewrite Final,Exit,Z;change(gas_cell z child j=gas_cell en child j).
rewrite Held;unfold gas_cell;apply Obs;right;split;[assert(j<=232)by(destruct J as[->| ->];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qdze.

Module Qb6v.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 QG Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH Qbc Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp.
Import QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qay Qgs Qgp Qgq Qfr QaA Qej.
Import Qgt Qgj Qc0 Qf0 QcW.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC.
Import Qgy Qb3.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import Qq4 QqR Qsq Qb7.
Import QZA QZu QfF Qtb.
Import QZ6 QL6 QGP QKn QLA QvX QcZ.
Import Qk0 QFG Q9U Q2M Qso QmM QuQ.
Import QaaX Q07 QeO Qet Qpb QIE.
Import Qsd QZp QAf Qh7 Qd2 QGO Qfa Qbz.
Import QQn.
Import Qaau QiQ QtW Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW QaK.
Import extra.
Import option.
Import QaF QaN QgH QmY Qcy.
Import Qaq QaG QbK Qbo.
Import Q8k Qco Qbn Q42 QSA QbX QdK Qas Qh5 Qey QpB.
Import QoF.
Import Q0N Q7m Qac9.
Import Qaes Qxr Qcg.
Import Qaej.
Import Qa7 QaI QgT Qcn QhJ Q9l QaC.
Import asm.
Import list.
Import alist.
Import Qdo Qc8 QdM Qvp Qjt Qee QfD Qs2 Qff QbM Qsf QVi.
Import Qeh.
Import Qb2 Qd4 Qh6 Qhw Qtk Qaei Q15.
Import Qaek Q1w.

Import Qd7.
Import QN QT QJ Qaf QaL Qdz Qcd Qem Qch QcN Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qe7 QbJ QeD Qa1 QQ.
Import Qaa QcA QeA Qfb QdY Qbq Qa0 Qae QbR.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qav QY QU Qat Qaj QdU.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qaz QeG.
Import QaX.
Import Qdi.
Import QZ6 Qq4 QL6 QGP QKn QLA QcI.
Import Q9U Q2M Qso QbB Qbi Qd8.
Import QZp.
Import Qaau QtW Qsd.
Import QAE Qps QgK QaW Qab.

Import Qcm Qdc.

Import Q5W QaF QaN QaaZ QdP Qaa9 Qab3.
Import Q8j Q68.
Import Qas.
Import Qan Qcf.
Import QfF.
Import Qys QoA Qhy.
Import Q5f Qhc Qnl Qa5.


Import Qcb.

Import Qbn Qax6 QOF Qakp QuU QapW.


Import Qg2 Qa5n.


Import QWF QXl QPp QUy QWG.
Import QOq.
Import Qa7V Qad Quc.
Import QvZ.
Import QZ QauC.
Import Qbil Qbgk QqM Qgh Qc5 QbE Qbg QdR Qa7S QzU QaH Qqq.
Import Qbim Qbin QaFP Qbio Qbip.
Import QaWh QaDI.
Import QaWi QaTw QaOX.
Import QaSw.
Import Qx8 Qa5q.
Import Qbd Q12 Qaw Qam.
Import QeE QgC QbI.
Import QbU QeS.
Import Qiq Qe6 Qcv QcC Qc2 Qe4 Qfk Qcc Qb7 Qic.
Import Qei.
Import Qe9 Qft Qe8 Qgi QcF QhE Quq.
Import QcV QaC QmH QeQ.
Import Qbx QeY Qqc.
Import QqC.
Import Qfi Qtn QcZ.
Import Qba QPQ QER QqR.
Import QFS Qi1.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QXb.

Import QyR.
Import QGJ.
Import Q4I QhK.

Import QJs QVQ QT0.
Import QvX Q80.

Import QamG.
Import QbL Qar Qco Qg0 Qdu Qj3 Qbj Qbe.
Import Q6R.
Import QN0 QFh QuC Qa6 QGz Qsq Qwa Qtb Qfy.
Import Qfa QAf Qbz QiQ QarA QXO Qaqt Qayz QahV Qca Qaq Qh7 QR1 QFa.
Import QjM QiO QS5 QaG Qf3 Qio QeP QHe Qga Qdj QTB.
Import Qh2 Qfd Qie QTS.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX.
Import QU6 QmM QAr Qpb Qh5 Qdd QeO.
Import Qqm.
Import QfA Qk0 QIE QFG Qtt Qk9 QbK QaK QUW Qcn QXk QhQ Qlt Qbf Qex Qet Qd2 QbS Qns.
Import QNf QX6.
Import QOg QKs Qpo.
Import QOO.
Import QO3 QTz Qeu.
Import Q3T Qbp Qc7.
Import QaU QGO QlX Qhp.
Import QfB.
Import QOZ.
Import Qpl QaZ QlJ Qa9 QcS.
Import Q5d Qcg QhH Qbl.
Import Qeb Qm2 Qi8 QhI.
Import Q3U.
Import QaNl.
Import Qa6M.
Import ffi.
Import QqK QvW Qb5 QeW Qr3.
Import Qfc Qpx Qta QcY QaT Qec QbO QaF QaB.
Import QCp Qi2.
Import Qc6 Qp4.
Import Qa8 QbD QjJ Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS.
Import QaW QeN QBH QA2 QhV.
Import Qff QfD Qks.
Import Qdl QCd Qkk QbM.
Import QEa Qvp Qs2 Qee.
Import QpW QoN.
Import Qcl Qow QeV Qbs.
Import Qbo Qbt Qa4.
Import QeB Qr4 Qyv QmZ.
Import Qox QgN QEU.
Import QnJ QFQ.
Import QPx QcD Q1Z Qjv Q3R QeR Qt5 Qce Q8Z QbC QaC QaI.
Import QHg Q2z Qid QaM.
Import Q5b.
Import QP9 QLm.
Import QlB.

Import QCe QCf.
Import QI4 QqD Qs4 QhR.
Import Q7F.
Import Qpq.
Import QC9 QmU.
Import QvJ QGu QGI Qoj.
Import QHA Qabs.
Import Qag9.
Import QaGj QavI.


Import QbQ.
Import QaAD QGP Q07.
Import QalH Q5t Qacs QjC Qaap.


Import Qb2 Qd4 Qh6 Qhw QbL Qbj QcF.
Import Qf2 QgR Qcf QaP Qbn Qyi.
Import Q6R.
Import Qbgv.
Import QZp QGO QFa Q3k Qcm Quc QayM Qpy.
Import Qgh Qqq.



Import Qa5q QN0 Qax6 QahV QJs QWF QOq Qa7V QaOX QaUB Qa2M QaUA QaFP Qbey Qaek Q1w Qaau Q8j Q68.
Import Qbg2 Q5W QcP.
Import QcfC QbE Qc5 QbQN Qaw QxF QY QT Qca QiQ Qsd Qav Qap QZ Qak QAE QaD QQ QaR Qa6 Qet QtW Qk0 Qab Qai Qbz Qaqj Qaf Q9M QJ QaY QaYX Qac QeO Qaa QN QhK QG Qaa9 Qad Qbk QPk.
Import QaX0 Qcqm Qdzd Qdze.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem prefix_system_message_words input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
evaluate(preparation,s)=(None,t) ->
child_message_links s child msg ->
gas_cell t child 16=Word(n2w 0) /\gas_cell t msg 32=gas_cell s msg 32 /\child_message_links t child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Links.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(initialized_preparation_height input ctxt s0 k s child D
(reached_trans _ _ _ _ _ _ Root (child_tail_preparation_site s))(proj1(proj2 Layout)))as Height.
destruct(source_work_total statement_steps preparation s)as(work & Wk).
destruct(normal_preparation_mapped_trace s t work (proj1 M) Run Wk)
as[(Same & _)|(depth & finish & rv & i & Cde & Eq & PrepRun & _ & EndPrep & _ & Dd & Visit)].
{ pose proof(f_equal fst Same:memory t=memory s)as Mem.
split;[unfold gas_cell in *;rewrite Mem;exact Height|split;[unfold gas_cell;now rewrite Mem|exact(child_message_links_frame s t child msg Mem Links)]]. }
pose proof(preparation_is_reached s)as Prep.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold heap_ptr_at;rewrite Gl;exact H|now rewrite(proj2 Md),(proj2 M)|
exact(Qbg.reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Prep Visit))|intros;now rewrite Mem]. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch false depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(dispatch_body,dispatch))))by(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Visit At) Run Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w).
{ intros f Choice;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
assert(O:dispatch_order dispatch(child+n2w 112)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
assert(MEnd:memory t=memory finish)by exact(f_equal fst EndPrep).
assert(EndMem:memory finish=memory ended)by exact(f_equal (@memory _ _) End).
assert(DispatchMem:memory dispatch=memory depth)by exact(f_equal (@memory _ _) Frame).
assert(Slot:forall j,j<=232 ->dispatch_order dispatch(child+n2w j)%w).
{ intros j Fit;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))as Here.
assert(Words:forall base off,gas_cell ended base off=gas_cell dispatch base off ->gas_cell t base off=gas_cell s base off).
{ intros base off Same;unfold gas_cell in *;now rewrite MEnd,EndMem,Same,DispatchMem,Mem. }
split;[|split].
- rewrite(Words child 16);[exact Height|].
exact(system_dispatch_stack_word_lt input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first 16 D Sys Here
U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor (Slot 168 ltac:(lia)) ltac:(cbn;auto) (Slot 16 ltac:(lia)) Eval).
- apply Words.
exact(system_dispatch_recipient_local input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Here
U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor (Slot 168 ltac:(lia)) (Slot 112 ltac:(lia)) Eval).
- assert(Pair:forall j,j=168 \/j=176 ->gas_cell t msg (j-16)=gas_cell s msg (j-16) /\gas_cell t child j=gas_cell s child j).
{ intros j J;destruct(history_dispatch_access_words_local input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Here
U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor (Slot 168 ltac:(lia)) J (Slot j ltac:(destruct J as[->| ->];lia)) Eval)as(Wm & Wc).
split;apply Words;assumption. }
destruct(Pair 168 (or_introl eq_refl))as(MA & CA).
destruct(Pair 176 (or_intror eq_refl))as(MK & CK).
change(168-16)with 152 in MA;change(176-16)with 160 in MK.
unfold child_message_links,load_table;unfold gas_cell in MA,CA,MK,CK.
rewrite MA,CA,MK,CK;exact Links.
Qed.
End Qb6v.

Module Qdzf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaeC Qkr Q12 QbpT Qam Qco Qaw QpB Qas QyN ProtectedGlobal Qah QaW Qad Qae QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcoV QkL QaQ Qr2 Qang.
Theorem wrapper_results_keep_runtime_catalog {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns bytes:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns packet bytes ->96<=bytes ->
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
runtime_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Cover Owned End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align (conj(N.le_refl _)High) AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+ refine(packet_frame_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)hp hp msg fence first owns packet bytes M Catalog Ptr Top (N.le_refl _)Tables Owned AfterMsg ltac:(lia) _ _ Domain Byte Same);apply Keys;cbn;tauto.
+ intros a Small;apply Keep;[lia|now left].
Qed.
End Qdzf.

Module QcFr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QauR Qang Qfi Qa0 QaR Qbi Qh5 Qas Qbk Qco Qbn Q80 Qaw Qog QpB Qx2 Qby QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.

Import QuV Qdzf.
Theorem ordinary_wrapper_runtime_packet_bounds {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\table_heap_frame s en packet stop /\
message_tables_owning en bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\(let Inv:=runtime_catalog_message bs pl rows n bo arr tx log buf cell directory msg fence first floor(add_interval owns packet stop) in
Inv mid ->Inv t /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(ordinary_wrapper_result_path s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(active_catalog_older_frame_before s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Catalog Heap Top Align Span Dom Byte (fun a _=>Keep a) Keys))as Retained.
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia) Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
split;[exact Room|split;[exact Span96|]]. intros Inv Mid.
destruct(runtime_catalog_message_frame mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post Mid)as(Pt & Pc).
destruct(wrapper_results_keep_runtime_catalog post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns packet stop) (w2n stop-w2n packet)(fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt) Out Room Pt Pc Result)as(Lt & Lc & Words).
split;[exact(runtime_catalog_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj Lt Lc))|].
intros a Small;rewrite(f_equal(fun x=>memory x a)Final:memory t a=memory last a),(Words a Small).
exact(f_equal(fun x=>memory x a)Post).
Qed.
End QcFr.

Module QaYc.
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
Import Q8k Qco Qbn Q42 QSA QbX QdK Qaw QbN Qas QmM QFG Qk0 QxF Qa6 Qso QbB QcZ Qbi QaR Qh5 Qd8 Qcz Qey Qba Qap QbG Qai QaA Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qak Qav QY Qbk QZ Qbp QaY QpB QaD.
Import QoF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import QcFr QuV.
Theorem returning_system_runtime_result_path input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\(let Inv:=runtime_catalog_message bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in
Inv mid ->Inv returned /\forall a,w2n a+8<=w2n packet ->memory returned a=memory mid a).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_before_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_runtime_packet_bounds wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) R)
as(process & mid & frame & top & Process & Body & Name & Prefix & Reservation & Pc & Finish).
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exact JournalName|].
assert(ExitFrame:state_frame fin=state_frame last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(bind_same _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End QaYc.

Module Qc0r.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjr Qc5 QY QU QaL Qcz QaR Qkr Q1S Qbi Qai Qeo Qbp Qaf QcN QJ QbE QyM Qey QeO Qaa QN QG QIE Qao QhW.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Parameters SourceSemantics.
Lemma history_open_links input ctxt s0 k lower s t frame msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart ->

evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
((forall i,i=152 \/ i=160 ->exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart) ->
child_message_links after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
exists after,last;split;[exact TailSite|split;[exact Exec|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
destruct(opened_message_access_handles input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab Sized Bm Slot Tabs)as((tb & _ & H168 & H152) & L176 & _).
split;[|exact L176].
unfold load_table;unfold gas_cell in H168,H152;change(memory after)with(memory mid);rewrite H168,H152;reflexivity.
Qed.
End Qc0r.

Module Qcqn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbN Qaw QbG QxF Qas QY Qaav QT QU QbX Qbn Qap QaK QaD QaR Qa6 Qk0 Qbi Qai Qbwf QaUD Qaf Q9M QJ QaYX Qac Qco QeO Qaa QN QG QoF QbB QaYc QPk QpB.
Import Qc0r Qafb Qc5 Qcqm QXO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem history_prepared_tables input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->
exists after before last packet tx log buf dir floor msg fence first stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\has_word after(strlit "msg")msg /\
reached process_child_tail after prepared ready /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
message_tables_owning ready bs tx msg fence first owns /\
withdrawal_catalog_before ready bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\gas_cell ready child 16=Word(n2w 0) /\
gas_cell ready child 112=Word msg /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell ready msg 32=Word ptr) /\child_message_links ready child msg.
Proof.
intros D start Out Sys U P Time Run Prior Cell Scope Call.
set(Pub:=fun (tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
forall y f z,reached body sys process_child_tail y ->
evaluate(process_child_tail,y)=(Some(panSem.Return(ValWord f)),z) ->
has_word y(strlit "msg")msg /\gas_cell ready f 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell ready msg 32=Word ptr) /\child_message_links ready f msg).
assert(Data: (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
Pub tx log buf directory msg fence first floor packet stop mid returned)).
{ pose proof(returning_system_runtime_result_path input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as ProcessData.
destruct ProcessData as(process & mid & opened0 & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Tmid & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
exists process,mid,opened0,msg,te,wrapper,returned,before,last,packet,tx,log,buf,directory,floor,fence,first.
do 26(split;[assumption|]).
split;[exists target;auto|].
exists stop;split;[exact Reservation|].
destruct Results as(Room & Ext & _).
split;[exact Room|split;[exact Ext|]].
intros y f z Hit Eval.
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x callee args b ls sh C0 S0 A E B Arenas;exact(U p x callee args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_before input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Root Body) Name Empty Reservation Inputs C Process Tmid)
as(other & last0 & TailAt & Tail0 & _ & _ & _ & Msg & Layout & _ & Link & Env & Handle & Recipient & _ & Wa & _).
assert(other=y).
{ apply(unique_system_preparation sys other y (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Root)).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Body TailAt)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Hit(child_tail_preparation_site y)). }
subst other;rewrite Eval in Tail0;injection Tail0 as Eq _;subst opened0.
split;[exact Msg|].
destruct(history_open_links input ctxt s0 k lower process mid f msg D Un Pn
(reached_trans _ _ _ _ _ _ Root Body) Name (proj1 Empty) Process Tmid)as(a & z0 & Open & _ & Links).
assert(a=y).
{ apply(unique_system_preparation sys a y (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Root)).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Body Open)(child_tail_preparation_site a)).
- exact(reached_trans _ _ _ _ _ _ Hit(child_tail_preparation_site y)). }
subst a.
exact(history_preparation_height input ctxt s0 k sys y z ready lower f msg te bs pl rows n bo arr tx log (builder buf) fence first
D Root Hit U P ltac:(rewrite Run;exact Time) Layout Link Env Recipient
(narrow_message_tables y bs tx msg fence first _ _ Cover Wa) Order Front Handle Eval Scope (Links(message_access_handles process bs tx msg fence first _ Warm))). }
destruct(preparation_catalog_from_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv Pub D Out Sys U P Time Run Prior Cell Data)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_system_preparation_succeeded sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\active_child launch opened /\
message_tables_owning launch bs tx msg fence first (Qbn.add_interval
(message_table_regions bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first) packet stop) /\withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg /\(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_ & _ & _ & Normal)|(raised & dis & en & val & finish & post & end_ & code_value & Outcome & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- destruct Normal as(l & R & E & A & G & Bnd & F & O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_ & _ & l & R & E & A & G & Bnd & F & O);exists l;auto 8. }
destruct Ready as(launch & R & E & A & G & Bnd & (Link & Flag & Code) & O).
assert(ready=launch)by(exact(unique_system_prepared sys ready launch C Scope (reached_trans _ _ _ _ _ _ At R)));subst launch.
destruct Publish as(_ & _ & _ & _ & Room & Ext & Msg).
exists after,before,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
destruct(Msg after opened tailfin At Tail)as(LocalMsg & Height & Recipient).
rewrite Call in E;injection E as Eq _;subst opened.
do 12(split;[assumption|]);exact(conj Height(conj Link Recipient)).
Qed.
End Qcqn.

Module QcFs.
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
Import lemmas.
Import alignment.
Import QbN Qaw Q2M QaA Q1I QkM QhU QxF Qas QT Qah QU QbX Qba Qd8 Qav Qax Qak QaO QaE QQ Qcz QaR Qk0 Qbi Qab Qai Qbp QJ QFG QmM Qc9 Qac QW2 Qkf Qew QakE QfB Qaa QN Qam Qar QG QkW Qaz Qso QbB Qad Qbk Qdo.
Import Qcx.
Import QY QZ Qr0 Qrw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example wrapper_ws_check:keeps_key(strlit "ws")outside_state_init message_wrapper=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_cache_process input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en mid frame msg te fence first,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\has_word en(strlit "msg")msg /\empty_message en msg te /\
gas_cell en msg 40=panSem.Word(n2w 30000000) /\system_recipient_inputs en msg bs /\
(exists before returned out entry,
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache en tx world item /\cache_placed en world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
cache_prefix en world item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(system_cache_wrapper input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)
as(wrapper & last & msg & fence & first & Site & Wrap & Exit & Time & Msg & tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Pl & Gap0 & Warm & Gaps & PrefixCache).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(message_block_projection wrapper bs pl rows n bo arr tx log builder msg fence first Warm)as G.
pose proof(path_clock_bound _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:gas_cell wrapper msg 40=panSem.Word(n2w 30000000)).
{ refine(proj2(local_system_message_funded start wrapper msg (proj1 M) Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(paired_earlier_constructors start lower M (declaration_base _ _ _ D) U P _ x (or_introl eq_refl) Rx ltac:(lia)). }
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
assert(Ws:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws")).
{ exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Mw:code entry=guest_table) wrapper_ws_check E)). }
pose proof G0 as(hp & _ & _ & Ptr & _ & _ & BT & Th & _).
pose proof(table_heap_before _ _ _ _ Prefix)as H;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(placed_cache_frame entry en h stop tx bs world item Prefix ltac:(lia) Ws Cached Pl ltac:(lia))as(Cen & Pen).
assert(PaidEn:gas_cell en msg 40=panSem.Word(n2w 30000000)).
{ pose proof(message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)as Room.
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold gas_cell;rewrite Keep;[exact Paid|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,fence,first.
split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact PaidEn|split;[exact ArgsEn|]]]]]].
split.
- exists (set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,entry.
split;[exact I|split;[apply bind_same|split;[reflexivity|exact(conj In(conj E R))]]].
- exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cen|split;[exact Pen|split;[exact Gap0|split;[exact WarmE|split;[exact Gaps|]]]]]].
intros kb LowKb;exact(prefix_table_heap_frame entry en world item kb bs pl rows n bo arr tx log builder msg fence first h stop (cache_prefix_data world item kb bs pl rows n bo arr tx log builder msg fence first wrapper entry (fun _ _=>eq_refl) eq_refl eq_refl eq_refl (fun _ _=>eq_refl) (PrefixCache kb LowKb)) Prefix Ws).
Qed.
End QcFs.

Module QcfD.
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
Import lemmas.
Import alignment.
Import Qaw Q07 QkM QhU QxF Qas QY QT Qah QiQ QU QbX Qax QaE QaR Qet Qk0 Qbi Qai Qaf QJ QaY Qc9 Qac QW2 Qkf Qew QcFs QeO Qaa QN Qam Qar QG QkW Qaz QbB Qdd Qad Qbk Qdo.
Import Qcx.
Import QZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")outside_state_init process_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_cache_open input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en after last frame msg te fence first,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
reached process_body en process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\
opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\
gas_cell after msg 40=panSem.Word(n2w 30000000) /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
(exists before returned out entry,
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache after tx world item /\cache_placed after world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
cache_prefix after world item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Sys)as Cs.
destruct(system_cache_process input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & mid & frame & msg & te & fence & first & Visit & Body & Name & Empty & Paid & Inputs & Cont &
tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Pl & Gap & Warm & Gaps & Prefix).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(message_block_projection en bs pl rows n bo arr tx log builder msg fence first Warm)as Active.
assert(U:unpaired_releases_from QG.entry_call start (lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words QG.entry_call start (lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(active_process_open input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder
D U P (reached_trans _ _ _ _ _ _ Sys Visit) Name Empty Active Body ltac:(lia))
as(after & last & At & Ret & Names & Layout & Packet & Link & EmptyAfter & G & h & Fr & Handle).
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ Cs _ _ Visit) open_process_keeps_cache_pointer At))as WsAfter.

pose proof Active as(h0 & old & fresh & Ptr & _ & _ & Before & After & _).
unfold heap_ptr_at in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as <-.
destruct(placed_cache_frame en after h h tx bs world item Fr ltac:(lia) WsAfter Cached Pl ltac:(lia))as(Ca & Pa).
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Body,Ret in T;cbn[snd]in T.
exists en,after,last,frame,msg,te,fence,first;split;[exact Visit|split;[exact At|split;[exact Ret|split;[lia|]]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split.
{ pose proof(message_before_frame en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)as Room.
destruct Fr as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold gas_cell;rewrite Keep;[exact Paid|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]. }
split;[exact(Handle fence first Warm)|split].
- exact(system_recipient_inputs_frame en after msg bs h h Inputs Fr
(message_before_frame en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split;[exact Cont|].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Ca|split;[exact Pa|split;[exact Gap|]]]].
split;[exact(frame_message_tables en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)|].
split;[exact Gaps|intros kb Low].
exact(prefix_table_heap_frame en after world item kb bs pl rows n bo arr tx log builder msg fence first h h (Prefix kb Low) Fr WsAfter).
Qed.
End QcfD.

Module Qb6w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas QY QT QU QbX Qap Qaq Qb2O QaR Qai QFQ QJ QaY Qew QcfD Qaa QN QG QbD QhV Qaz QcaD Qox.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem history_prepared_credit input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
w2n sponge_frontier<=w2n bs ->
exists post frame rec fee,
reached (function_body guestFn_process_unchecked_system_transaction)sys prepared post /\
(exists last,evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last)) /\
frame_record frame /\w2n rec+104<=w2n frame /\singleton_root post frame rec /\
spendable post frame+fee=30000000.
Proof.
intros D start At U P Cut Run Prior Cache Lo Sponge.
destruct(system_cache_open input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Prior Cache Lo)
as(en & after & last & frame & msg & te & fence & first & Site & Tail & Exec & Time & Names & Layout & Packet &
Link & Env & PaidA & Handle & ArgsA & Caller & tx & log & buf & Bound & J & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Wa & Records & Prefix).
set(builder:=BuilderKeyBuffer buf)in *.
assert(Un:unpaired_releases_from QG.entry_call start (lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:saved_pair_words QG.entry_call start (lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Site Tail)as Child.
assert(Prep:reached(function_body guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_return_time _ _ _ _ Child)as End;rewrite Run,Exec in End;cbn[snd]in End.
destruct(initialized_preparation_meter input ctxt s0 k after frame lower D Un Pn (reached_trans _ _ _ _ _ _ At Prep) ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) (proj1(proj2 Layout)))
as(m & rec & g & Fund & Msg & Root & Zero & Left & Spill & Iff & value & Pot & Rate).
rewrite Link in Msg;injection Msg as <-;change(gas_cell after msg 40=Word g)in Fund;rewrite PaidA in Fund;injection Fund as <-.
destruct(system_child_preparation_fields_gas input ctxt s0 k sys after last lower frame msg te bs pl rows n bo arr tx log builder fence first D At Child U P ltac:(rewrite Run;exact Cut) Layout Link Env ArgsA Wa (conj Lo Bound) Sponge Handle Exec)as(raised & finish & Exit & Normal).
destruct raised.
{ change(cell_nat after frame 64<3000)in Normal;unfold cell_nat in Normal;rewrite Left in Normal;vm_compute in Normal;discriminate. }
destruct Normal as(Startup & Preserved & fee & F & Pay & S).
pose proof(Preserved rec Root)as Rt.
assert(Balance:spendable finish frame+fee=30000000).
{ unfold spendable;unfold cell_nat in *;rewrite Left in Pay;rewrite S,Spill;change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 30000000:word 64))with 30000000 in Pay;lia. }
destruct Exit as(post & Path & Same & Up).
destruct Layout as(Fr & _ & r & Cur & Gap).
rewrite(proj1(proj2 Root))in Cur;injection Cur as <-.
exists post,frame,rec,fee.
split;[exact(reached_trans _ _ _ _ _ _ Child Path)|split;[now exists last|]].
split;[exact Fr|split;[exact Gap|split;[exact(singleton_root_frame finish post frame rec Same Rt)|]]].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Same:memory post=memory finish);exact Balance.
Qed.
End Qb6w.

Module Qc0s.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbQ1 QbHr QfA QpB Qaw Qco Qas Qaq QaK Qai Qcn QaL Qjr Qaa Qac Qag QaY QaR QaA QaT QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qbgq Qbgr.
Import Qb27 QbHs Qmn Qals QbB QaO Qb0 QU Qjq Qaq QaK QY Qav.
Theorem system_prepared_driver_words input ctxt s0 k sys s t child lower msg target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
system_launch_operand sys ->has_word sys(strlit "target")target ->
reached (function_body guestFn_process_unchecked_system_transaction)sys prepared s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->active_child s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
gas_cell s child 112=Word msg ->gas_cell s msg 136=Word(n2w 0) ->
(gas_cell s msg 168=Word(n2w 1) \/gas_cell s msg 104=Word target) ->
(gas_cell s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->
w2n msg+176<=scratchStart ->w2n target<scratchStart ->
exists head last rv,reached prepared s driver head /\evaluate(driver,head)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\(exists u,caller_path(before_call "frame_start")process_launch_tail u prepared s /\quiet_system_message u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Sys Miss Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(prepared_driver_older_words input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)
as(launch & head & last & rv & Path & Visit & At & Drive & End & Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(snapshot_older_words input ctxt s0 k lower s launch D Un Pn Root ltac:(lia) Path)as(Names & _).
assert(A:active_child launch child)by(unfold active_child;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(reached_return_time _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(process_launch_tail,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(initialized_launch_record input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia) A)as(rec & Fr & Cur & Floor & Gap).
rewrite Names in Cur.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:quiet_system_message launch child).
{ refine(snapshot_system_recipient_quiet s launch child rec msg target (path_code _ _ C _ _ Root) Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(Miss target Target launch (reached_trans _ _ _ _ _ _ Scope Visit) (eq_trans Held Saved)). }
destruct(frame_record_room child Fr)as(H & _);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(reached_trans _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj (ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End Qc0s.

Module Qcqo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbQ1 QbHr QfA QpB Qaw Qco Qas Qaq QaK Qai Qcn QaL Qjr Qaa Qac Qag QaY QaR QaA QaT QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qbgq Qbgr.
Import Qb27 QbHs Qmn Q1C QbB QaO Qb0 QU Qjq Qaq QaK QY Qav.
Import QbQ2 QaYX Qc0s Qals QPk QbX QbG Qbi QeO Qaav Q68 QAE Qa9p Qaw Qad QbQ3 QaAe QSY QpB.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem system_prepared_driver_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
system_launch_operand sys ->
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->active_child ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head /\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=Qbn.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
message_tables_owning head bs tx msg fence first owns /\withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(before_call "frame_start")process_launch_tail u prepared ready /\quiet_system_message u child.
Proof.
intros D start Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(returning_system_catalog_preparation_outcome input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_system_preparation_succeeded sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\active_child launch opened /\
message_tables_owning launch bs tx msg fence first (Qbn.add_interval
(message_table_regions bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first) packet stop) /\withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg /\(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_ & _ & _ & Normal)|(raised & dis & en & val & finish & post & end_ & code_value & Outcome & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- destruct Normal as(l & R & E & A & G & Bnd & F & O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_ & _ & l & R & E & A & G & Bnd & F & O);exists l;auto 8. }
destruct Ready as(launch & R & E & A & G & Bnd & (Link & Flag & Code) & O).
assert(ready=launch)by(exact(unique_system_prepared sys ready launch C Scope (reached_trans _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as <- <-.
pose proof G as(h & os & fs & ws & _ & _ & Max & BsEnd & TxEnd & Gap & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Choices:gas_cell ready msg 168=Word(n2w 1) \/gas_cell ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:gas_cell ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(system_prepared_driver_words input ctxt s0 k sys ready t child lower msg target D (reached_trans _ _ _ _ _ _ Out Sys) Miss Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia) ltac:(lia))
as(head & z & ret & Head & Drive & Back & (launch & Path & Quiet) & Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia) Arenas)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope))as Global.
set(owns:=Qbn.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(prepared_owned_catalog_driver input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn Global Cut Ev (fun b len Own=>or_introl Own) G Bnd Call)as(u & uend & actual & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(launch=u)by(exact(caller_path_deterministic _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(unique_system_driver sys actual head C (reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ Visit Site))(reached_trans _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End Qcqo.

Module Qdzg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QaGY QPr Qa3 QIA Qby Qas QiJ Qds QOG Qb8 QY QT QU Qbn QZ QbU Qaet QQ QqW Qbd Qdw QceB QaET Qael QkL QaH Qam Qar QeS QaJ Qad QaX Qbe QaS Qb2 QZw.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
 
Theorem history_resident_set (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->resident_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\truncate_row t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(resident_tx_tables s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(resident_tx_key_at s dst key hp item Supported H ltac:(congruence) RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(linked_insert_preserves_directory_resident s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & _ & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(table_address item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(mutable_field_apart s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold gas_cell in Same|-*;rewrite (proj2 Tframe) in Same.
+ change(memory s(tx+n2w i)%w=Word(table_address item))in Same;congruence.
+ unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.

Lemma history_tx_undo {F}(en fin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) (owns:word 64->N->Prop) tab key rv:
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped en ->registered_heap en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) ->
undo_key en tab key ->has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists old,has_word en(strlit "value")old /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
registered_heap fin bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Proof.
intros Cover M Init (off & I & Slot) Undo T K [Delete|(old & V & Put)];
destruct(journal_mutable_spec off I)as(spec & Tin & Mut & Eq);rewrite <-Eq in Slot.
- destruct(registered_mutable_delete en fin bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns spec tab rv
(fun b len B=>Cover b len(or_introl B)) (proj1 Init)(proj2 Init) Tin Mut Slot M T Delete)
as(G & C & _);[|exact(conj G C)].
intros _ hp row H ((_ & Field) & _) Ready.
exact(proj2(proj1(undo_key_at en tab key hp row Undo H ltac:(congruence) Ready))).
- exact(proj1(proj2(history_resident_set false en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key old rv owns
Cover M Init Tin Mut (resident_from_undo en tab key Undo) Slot T K V Put))).
Qed.
End Qdzg.

Module QaQ2.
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
Import Qaw Qit QaeW QmL QaGY QPr Qas QY QU Qv6 Qre QoG QiL Qdh QQ Qahd Qac Qb3p Qwm QbHI QbMi QaGZ QCl QaQ QN Qar Qad Qdp.
Import QT Quz Qhw Qia Qi4 Qam QaW Qg4.
Import Qc1 QbWZ Qcyt QaE.
Import QbHJ Qdzg Qdw Qhg Qbn Qbk QoW QgZ.
Import QaJ.
Import QaEj.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet).
Let Cat:=fun x:state 64 F=>runtime_registered_packet x bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet).

Definition history_inner_undo (w:state 64 F) prior :=
forall count en fin tab key old rv items r,
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
state_frame en=state_frame(set_global journal_key (ValWord(count-n2w 1)%w)(dec_clock w)) ->
registered_storage_table prior tab ->inner_extended en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first items ->
List.In r items ->table_address r=tab ->undo_key en tab key ->
mapped en ->Reg en ->has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(has_word en(strlit "value")old /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
Cat fin.

Theorem history_journal_packet (w u:state 64 F)address prior wv:
let builder:=BuilderKeyBuffer buf in
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped w ->caller_table_links w ->Reg w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->history_inner_undo w prior ->Reg u.
Proof.
intros builder Cover Room Mw Links Init LiveW Guard Nz B Inner.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & (h & os & fs & ws & Lay) & _ & Ext & Cv).
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
pose proof Lay as(H & Al & Lim & _).
assert(Floor:pointer_floor(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q & Iq & <-).
destruct(inner_extended_sep w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low & _) & _).
change(0+96<=w2n(table_address q));unfold sourceBase in Low;lia. }
pose proof(selected_undo_target w bs pl rows n bo arr tx log buf buf buf msg fence first 0 (n2w 0) (n2w 0) address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal (@memory _ _) FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal (@memaddrs _ _) FrEn).
assert(Byte:be en=be w)by exact(f_equal (@be _ _) FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(ExtEn:inner_extended en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top & Alt & Max & _).
assert(Eq:top=h)by(unfold heap_ptr_at in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm (runtime_lookup_layout_frame en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm
E H Al (conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G & Ne).
exact(conj(group_data w en _ _ _ Mem Dom Byte G)Ne). }
assert(RegEn:Reg en).
{ refine(registered_table_heap_frame w en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _ h h
Mw Init (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room _ _ _).
- constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem].
- rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
apply(registered_message_frame fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FrU).
destruct Target as(h0 & row & Hp & Addr & Row & Zone & Which).
assert(Undo:undo_key en tab key)by(exists h0,row;auto).
assert(Write:evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(has_word en(strlit "value")old /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(_ & Ev)|(_ & Ev & Value)];[now left|right;split;[|exact Ev]].
unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
destruct Which as[Slot|(Registered & _)].
- refine(history_tx_undo en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns tab key rv
Cover Men RegEn Slot Undo T K _).
destruct Write as[Del|Put];[now left|right;now exists old].
- destruct(Cv tab Registered)as(r & Ir & E).
split.
+ pose proof(payment_journal_iteration w u bs pl rows n bo arr tx log buf address msg fence first prior wv)as Move.
exact(preserve_reservations_frame u fin bs tx msg fence first (eq_sym FrU) owns
(proj1(proj2(Move Mw Links LiveW Guard Nz B)) owns (proj1 Init))).
+ exact(Inner count en fin tab key old rv Lw r Count FrEn Registered ExtEn Ir E Undo Men RegEn T K Write).
Qed.

Import Q5B Qr7 QKR Qd5 QcM QkA.
Theorem history_journal_packets (en last:state 64 F) address prior:
let builder:=BuilderKeyBuffer buf in
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
witer journal_guard journal_body en last ->Reg en ->
(forall w,witer journal_guard journal_body en w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
history_inner_undo w prior) ->
Reg last.
Proof.
intros builder Cover Room M Links Bounds (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) W Init Inner.
pose proof Bounds as(Before & After & Bo & Arr & _).
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & RegBounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(RegBounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact Init.
- assert(Live0:rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ exists rn,prior,L;exact(conj N(conj Cap(conj Dir(conj Hist(conj Rt(conj O(conj Ext Cv))))))). }
destruct(payment_restore_iterations en w bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds Live0 Wi)as(Mw & Lw & _).
pose proof(restore_head_live_p en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
exact(history_journal_packet w u address prior wv Cover Room Mw Lw IH Live Guard Nz B (Inner w Wi Live)).
Qed.

Import QgU QpP Qit.
Definition history_inner_replays (a ep:state 64 F) :=
forall e last,
state_frame e=state_frame a ->state_frame ep=state_frame last ->
witer journal_guard journal_body e last ->
exists address prior,
rollback_live_p e bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
forall w,witer journal_guard journal_body e w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
history_inner_undo w prior.

Theorem history_epilogue_packet (a ep:state 64 F) frames:
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(QgU.epilogue_call,a)=(None,ep) ->
history_inner_replays a ep ->Reg a ->Reg ep.
Proof.
intros Cover Room Ma Links Bounds Head Epi Replay Init.
destruct(epilogue_exit a ep (proj1 Ma) Epi)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(registered_message_frame a ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq Init). }
destruct(Replay e last Fe Fl W)as(address & prior & Live & Steps).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
apply(registered_message_frame last ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fl).
exact(history_journal_packets e last address prior Cover Room Me (caller_table_links_frame a e Fe Links) Bounds
Live W (registered_message_frame a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Init) Steps).
Qed.
End Journal.
End QaQ2.

Module QaT8.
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
Import alignment.
Import Qcw Qaw Qim QPr Qby Qas QhT QfI QT QaW QU Qde Qv6 Qre QgZ QoW QiL QQ QqW QadM Qac QaQ2 QbHI QbMi QHq Qdw Qia QkB QkA QaQ QN Qam Qar Qad QaX.
Import Qds QjV QBp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
 
Definition history_bounded_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling :=
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>catalog_protected_region parts records zones packet bytes /\
catalog_reads_before s hp dir parts records zones ceiling).

Theorem history_peer_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes ceiling:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
mapped s ->runtime_tables_owning s bs tx msg fence first base ->
history_bounded_catalog s bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
payment_peer_words s t bs tx base ->
(forall hp parts records zones index,heap_ptr_at s hp ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->instance_ready s hp index ->
catalog_directory s hp dir parts records zones ->
catalog_reads_before s hp dir parts records zones ceiling ->
forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall x,contained_word b len x ->memory t x=memory s x) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros base M (h & os & fs & ws & Lay) Cat Dom Byte Accounts Index Peer Keep.
refine(transport_packet_catalog_fields s t bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _ Cat Dom Byte Index _).
intros hp parts records zones old fresh index Hp Name Ready Sep Away Block Dir Regions Tx Rows Safe (Protected & Reads).
pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & _ & Group & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Ob:old=os).
{ apply(bound_reusable_rows_unique s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(bound_reusable_rows_unique s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(Peer hp old fresh Hp Block Tx
(reusable_rows_by_membership s hp base _ _ (fun r I=>in_or_app _ _ _ (or_introl I)) Group))as(top & Pt & Grow & Words).
specialize(Keep hp parts records zones index Hp Name Ready Dir Reads).
exists top,parts,records,zones;split;[exact Grow|split;[apply directory_growth_refl|split]].
- refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow (or_introl eq_refl) Accounts _).
intros b len Seg;exact(Keep b len (or_introl Seg)).
- split;[|exact Protected].
intros b len x [(-> & ->)|[(-> & ->)|(r & [->|I] & Seg)]] Within.
+ apply(Words bs 80 x);[left;unfold base;left;left;left;auto|exact Within].
+ apply(Words tx 72 x);[left;unfold base;left;right;auto|exact Within].
+ exact(Keep b len (or_intror Seg)x Within).
+ exact(Words b len x (or_intror(ex_intro _ r(conj I Seg))) Within).
Qed.

Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet).

Definition history_inner_bounds (w:state 64 F) prior :=
forall count en fin tab key old rv items r,
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
state_frame en=state_frame(set_global journal_key (ValWord(count-n2w 1)%w)(dec_clock w)) ->
registered_storage_table prior tab ->inner_extended en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first items ->
List.In r items ->table_address r=tab ->undo_key en tab key ->
mapped en ->Reg en ->has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(has_word en(strlit "value")old /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
history_bounded_catalog en bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) (w2n tab).

Theorem history_inner_from_bounds w prior:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
history_inner_bounds w prior ->
history_inner_undo bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w prior.
Proof.
intros Cover BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run.
pose proof(BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run)as Bounded.
pose proof(runtime_subset en bs tx msg fence first _ owns (proj1 Init) Cover)as R.
pose proof R as(h & os & fs & ws & Lay).
pose proof Lay as(H & Al & Lim & _).
destruct(inner_extended_sep en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first items r Ext I h os fs ws Lay)as(Ready & _).
assert(Arg:has_word en(strlit "t")(table_address r))by(now rewrite Addr).
assert(Names:forall k,k=strlit "bal_accounts" \/k=builder_index_name false ->
FLOOKUP(globals fin)k=FLOOKUP(globals en)k).
{ intros k Cases;destruct Run as[Del|(_ & Put)].
- exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) en fin _ (proj1 M) Del).
- exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) en fin _ (proj1 M) Put). }
assert(Inv:memaddrs fin=memaddrs en /\be fin=be en).
{ destruct Run as[Ev|(_ & Ev)];destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _);auto. }
refine(history_peer_catalog en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ _ M R Bounded
(proj1 Inv)(proj2 Inv)(Names _ (or_introl eq_refl))(Names _ (or_intror eq_refl)) _ _).
- destruct Run as[Del|(V & Put)].
+ refine(payment_peer_write en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M (or_intror eq_refl) _ Del).
exists items,r;split;[exact Ext|split;[exact I|split;[exact Arg|intro Bad;discriminate Bad]]].
+ refine(payment_peer_write en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M (or_introl eq_refl) _ Put).
exists items,r;exact(conj Ext(conj I(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
- intros hp parts records zones index Hp Name Live Dir (Pieces & Index) b len Part x Cell.
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Gap:apart_from (fun d k=>directory_read_piece en hp dir parts records zones d k \/instance_segments index d k) r).
{ intros d k c size P Target;left.
pose proof(reusable_table_start en hp r c size Ready Target)as Start.
rewrite Addr in Start;apply N.le_trans with (w2n tab);[|exact Start].
destruct P as[D|J];[exact(Pieces d k D)|exact(Index index Name Live d k J)]. }
destruct Run as[Del|(V & Put)].
+ apply(runtime_delete_writes en fin r hp rv Ready (proj1 M) Arg Del).
intros(c & size & Target & Within).
pose proof(Gap b len c size Part Target);unfold segment_apart in *;unfold contained_word in *;lia.
+ assert(Fit:88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Part as[Piece|Seg];[exact(directory_piece_bounds en hp dir parts records zones Dir b len Piece)|].
destruct Live as(L & W & Wide & Content);exact(table_contents_segments _ _ _ _ _ _ Content L Wide b len Seg). }
destruct Fit as(Low & Width & Bound).
exact(reusable_set_segment en fin hp r key old rv Ready Hp Lim M Arg K V Put b len x Low Width Bound
(proj1(apart_as_segments _ r)Gap b len Part) Cell).
Qed.
Definition history_replay_separation (a ep:state 64 F) :=
forall e last,
state_frame e=state_frame a ->state_frame ep=state_frame last ->
witer journal_guard journal_body e last ->
exists address prior,
rollback_live_p e bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
forall w,witer journal_guard journal_body e w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
history_inner_bounds w prior.

Lemma history_replays_from_separation a ep:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
history_replay_separation a ep ->
history_inner_replays bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Cover Sep e last Start End Run.
destruct(Sep e last Start End Run)as(address & prior & Seed & Steps).
exists address,prior;split;[exact Seed|intros w Prefix Live].
exact(history_inner_from_bounds w prior Cover (Steps w Prefix Live)).
Qed.
End Journal.
End QaT8.

Module QPM.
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
Import alignment.
Import Qcw Qds QjV Qde Qtj QIW QaT8 QDn Qpi QbiC QN Qam.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma history_limited_lists (s:state 64 HostMemory.HostMemory) hp dir parts records zones (fence:word 64):
catalog_directory s hp dir parts records zones ->
catalog_reads_before s hp dir parts records zones (w2n fence) ->
history_zone_gap s dir fence (dimword 64) ->
let rs:=necessary_record s hp dir in
let zs:=history_zones zones fence (dimword 64) in
catalog_directory s hp dir parts rs zs /\
catalog_reads_before s hp dir parts rs zs (w2n fence) /\
(forall ad k p len,rs ad ->zs ad k p len ->w2n p+len<=w2n fence) /\
forall c k,catalog_protected_region parts records zones c k ->catalog_protected_region parts rs zs c k.
Proof.
intros D (Read & Ix) Gap rs zs.
pose proof(history_zone_buffers s dir fence (dimword 64) Gap hp (proj1 D))as Buff.
assert(Low:forall c k,directory_read_piece s hp dir parts rs zones c k ->w2n c+k<=w2n fence).
{ intros c k J;exact(Read c k (necessary_piece _ _ _ _ _ _ _ _ _ _ D J)). }
destruct(minimize_directory _ _ _ _ _ _ D)as(H & Name & Base & Bounds & Index & Lists).
split.
- refine(conj H(conj Name(conj Base(conj Bounds(conj Index _))))).
destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
* intros ad A k;destruct(At ad A k)as(l & data & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Hd & Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|left;apply Low;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*account_list_width k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
* intros ad A;destruct(Rc ad A)as(c & n & J & B);exists c,n;auto.
* intros ad k c n A ((b & m & J & L & U) & _).
destruct(Cov ad k b m A J)as(q & r & Old & Q & R);exists q,r;split;[exact Old|lia].
* intros ad peer k c n A B ((b & m & J & L & U) & _).
specialize(Sep ad peer k b m A B J);unfold segment_apart in *;lia.
* intros ad peer k j A B Diff c n q r ((b & m & J & L & U) & _) ((v & t & V & X & Y) & _).
specialize(Pair ad peer k j A B Diff b m v t J V);unfold segment_apart in *;lia.
* intros ad k c n A ((b & m & J & L & U) & _);specialize(Fit ad k b m A J);lia.
- split;[exact(conj Low Ix)|split].
+ intros ad k p len A (_ & Clear);unfold segment_apart in Clear;pose proof(w2n_lt p);lia.
+ intros c n (Cover & Ad & Zone);split;[exact Cover|split].
* intros ad A;exact(Ad ad (A _ _ _ D)).
* intros ad k q r A ((v & t & V & X & Y) & _).
specialize(Zone ad k v t (A _ _ _ D) V);unfold segment_apart in *;lia.
Qed.

Theorem history_bounded_scan (s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor (fence:word 64) packet bytes:
history_bounded_catalog s bs pl rows n bo arr tx log buf cell dir floor packet bytes (w2n fence) ->
history_zone_gap s dir fence (dimword 64) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (_ & Reads) & IX) Gap.
destruct(history_limited_lists s hp dir parts records zones fence D Reads Gap)as(New & Limit & Small & Ret).
exists hp,parts,(necessary_record s hp dir),(history_zones zones fence (dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l (Sep r I c l S)).
- intros c l S;exact(Ret c l (Safe c l S)).
- destruct Floor as(L & A & Z);split;[exact L|split].
+ intros ad I;exact(A ad(I _ _ _ D)).
+ intros ad j c l I ((q & n0 & Q & Lo & Hi) & _).
exact(N.le_trans _ _ _ (Z ad j q n0 (I _ _ _ D) Q) Lo).
- destruct Regions as(C & A & E & F & I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.
End QPM.

Module Qavl.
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
Import alignment.
Import Qcw Qds QjV Qde Qtj QIW QaT8 QDn Qpi QbiC QN Qam.
Import QPM Qdw Qr2 QaQ QdI QkC Qco QpB Qar QgZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_bound_entry (s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor (fence:word 64) packet bytes:
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) ->w2n fence<=w2n packet ->
history_zone_gap s dir fence (dimword 64) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros Catalog Room Gap.
destruct(seed_runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) Catalog)as(hp & parts & records & zones & old & fresh & index & H & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
assert(IX:forall b len,instance_segments index b len ->segment_apart b len packet bytes).
{ intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia. }
destruct(history_limited_lists s hp dir parts records zones fence D Reads Gap)as(New & Limit & Small & Ret).
exists hp,parts,(necessary_record s hp dir),(history_zones zones fence (dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l (Sep r I c l S)).
- intros c l S;exact(Ret c l (Safe c l S)).
- destruct Floor as(L & A & Z);split;[exact L|split].
+ intros ad I;exact(A ad(I _ _ _ D)).
+ intros ad j c l I ((q & n0 & Q & Lo & Hi) & _).
exact(N.le_trans _ _ _ (Z ad j q n0 (I _ _ _ D) Q) Lo).
- destruct Regions as(C & A & E & F & I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.

Theorem history_register_entry (s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes:
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
history_zone_gap s dir tx (dimword 64) ->message_warm_order s msg ->
registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M Catalog Own Room (h & ps & rs & zs & D & Gap) (A & K).
pose proof M as(_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _).
assert(Fit:w2n fence<=w2n packet)by lia.
assert(L:history_zone_gap s dir fence (dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(Gap ad j b len R Z);unfold segment_apart in *;left;pose proof(w2n_lt b);lia. }
pose proof(history_bound_entry s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Fit L)as Bounded.
destruct(register_scan_from_warm_order s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(seed_owned_runtime_tables s bs tx msg fence first owns M) Own Fit Bounded A K)
as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & _) & IX).
split;[exact Tables|].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End Qavl.

Module QbYZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbf QbF Qb1 QbA QdF QmD QN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

 
Section Forward.
Context {F:Type}(Live:state 64 F->Prop).
Inductive live_path:state 64 F->state 64 F->Prop:=
| done_path a:live_path a a
| more_path a b c:evaluate(frame_iteration,dec_clock a)=(None,b) ->
Live a ->(enters_loop frame_guard b=true ->Live b) ->live_path b c ->live_path a c.

Lemma forward_history head y:live_history Live head y ->live_path(initial_frames head)y.
Proof.
intros H;induction H as[|a b H P _ _ Step A B];[constructor|].
clear H;induction P as[|x m n St Lx Lm Path IH].
- exact(more_path _ _ _ Step A B(done_path _)).
- exact(more_path _ _ _ St Lx Lm (IH Step A)).
Qed.

Lemma history_suffix head x:Qb1.driver_prefix head x ->
forall y,live_history Live head y ->clock y<clock x ->live_path x y.
Proof.
intros Past;induction Past as[|a b P IH On Step];intros y H Lt.
- exact(forward_history head y H).
- destruct(QdF.frame_loop_enter a On)as(w & _ & _ & Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock b<=clock a-1)in Less.
pose proof(IH y H ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as <-;exact Tail.
Qed.

Lemma history_live_edge head x y:
Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
live_history Live head y ->Live x /\Live y.
Proof.
intros P On Step Again H.
destruct(QdF.frame_loop_enter x On)as(w & _ & _ & Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock y<=clock x-1)in Less.
pose proof(history_suffix head x P y H ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as <-;exact(conj A(B Again)).
Qed.
End Forward.
End QbYZ.

Module QMO.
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
Import Qcx QaDW Qju Qax Qbf QbF Qcv QbR Qcd Qeq Qb1 QbA QaR Qf2 QgR Qan QJ Qbfl QnH QaP QeO Qaa QN Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition history_loop_mark (p:prog 64):bool:=
match p with
|While (Cmp NotEqual (Var Local k) (Const _)) _=>bool_decide(k=strlit "go")
|_=>false end.

Local Example history_loop_checks:
forallb(excluded_entry history_loop_mark writer_family)(functions guestAst)=true /\
check_marks [] process_child_tail=true /\writes_other_heap process_child_tail=true /\
excludes_site mem_init_mark after_memory_init process_child_tail=true /\history_loop_mark frame_loop=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem history_loop_floor {F}(s head x:state 64 F) low:
code s=guest_table ->allocated_through low(globals s) ->reached process_child_tail s driver head ->
Qb1.driver_prefix head x ->allocated_through low(globals x).
Proof.
intros Code Init At Pr.
destruct history_loop_checks as(Table & Marks & Pure & NoInit & Mark).
assert(NoReset:forall p z a,reached process_child_tail s p z ->calls_here p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor process_child_tail s low Code NoReset history_loop_mark Table Marks Pure Init
frame_loop x (reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Pr)) Mark).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition history_relocations (head:S) lower:Prop:=
forall x y,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
forall hp ws item next,heap_ptr_at x hp ->live_cache x ws item ->live_cache y ws next ->
descriptor_change x y ws (table_address item) ->cache_separation_step hp item next.

Lemma packet_growth_from_relocations (s head:S) lower (packet:word 64):
code s=guest_table ->allocated_through (w2n packet+96)(globals s) ->
reached process_child_tail s driver head ->history_relocations head lower ->packet_growth head lower packet.
Proof.
intros Code Init At Carry x y Pr On Step Again Lt hp ws item next H Old New Change.
split;[|exact(Carry x y Pr On Step Again Lt hp ws item next H Old New Change)].
destruct(history_loop_floor s head x _ Code Init At Pr)as(h & Ptr & Bound & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exact Bound.
Qed.
End QMO.

Module Qdzh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QkP Qcx QaDW QY Qh3 Qdm QaT QZ Qfm Qbf QbF QcY Qaj Qeq Qb1 QbA QQ QaR QcQ QdF Qab QaN Qer QrD QJ Qac QMO QnH Qaa QN Qar QG QaF Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma interval_preserves_descriptor (x y:S) hp ws item base:
heap_ptr_at x hp ->live_cache x ws item ->base<=w2n ws ->
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
~descriptor_change x y ws (table_address item).
Proof.
intros Hp (h & Ptr & _ & _ & Low & Ready) Start Keep.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
pose proof Ready as(_ & _ & _ & Room & _).
pose proof(cache_regions_fit x hp ws item Low Ready (table_address item) 88
(or_intror(or_introl(conj eq_refl eq_refl))))as(_ & _ & Bound).
pose proof(w2n_lt hp).
intros[Diff|(i & J & Diff)];apply Diff;unfold gas_cell;apply Keep.
- rewrite frame_slot_offset by lia;lia.
- rewrite frame_slot_offset by lia;lia.
- assert(i<=80)by(cbn in J;intuition lia).
rewrite frame_slot_offset by lia;lia.
- assert(i<=80)by(cbn in J;intuition lia).
rewrite frame_slot_offset by lia;lia.
Qed.

Definition relocation_cases (start head:S) lower:Prop:=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_launch_head start x ->
forall hp ws item next,heap_ptr_at x hp ->live_cache x ws item ->live_cache y ws next ->
descriptor_change x y ws (table_address item) ->
let Goal:=cache_separation_step hp item next in
(cleanup_step(dec_clock x)y j ->Goal) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->Goal).

Theorem history_relocation_cases (start head:S) lower:
mapped start ->reached QG.entry_call start driver head ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
banked_launch_head start x) ->
relocation_cases start head lower ->history_relocations head lower.
Proof.
intros M At Heads Cases x y Past Enabled Run On Time hp ws item next Hp Old New Change.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Past Enabled ltac:(lia))as Head.
destruct(QdF.frame_loop_enter x Enabled)as(w & Guard & NZ & Cl).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(source_work_total statement_steps frame_iteration (dec_clock x))as(j & W).
destruct(Cases x y j Past Enabled Run On Time W Head hp ws item next Hp Old New Change)as(Clean & Other).
destruct(classic(cleanup_step(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
apply(Other pc u op NC Pc Site Fetch Call End).
intros Price.
destruct Head as(ev & rec & tail & root & stack & Exec & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Exec)as Ea.
pose proof Old as(h & Ptr & _ & Hi & _).
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
destruct(priced_dispatch_footprint a u ev rec hp op Price Fetch (path_mapped _ _ _ _ M Site)
Fe (executing_stack_floor a ev rec Ea) Gap (proj1 Ea) Hp Hi Call)as(_ & _ & Keep).
refine(interval_preserves_descriptor x y hp ws item 0 Hp Old (N.le_0_l _) _ Change).
intros addr _ Fit;rewrite(f_equal (@memory 64 HostMemory.HostMemory) End:memory y=memory u).
exact(Keep addr Fit).
Qed.
End Qdzh.

Module QbY0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qcx QhY QaDW Qav Qap QaT Qfm Qbf QbF QcY Qaj Qak Qeq QaE Qb1 QbA QQ QaR Qai Qdv QaN Qer QJ Qac QMO Qdzh Qqi QnH Q8R Qaa QN Qar QG QaF Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition workspace_relocations (start head:S) lower bs pl rows n bo arr tx log buf msg fence first:Prop:=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
forall hp ws item next,heap_ptr_at x hp ->live_cache x ws item ->live_cache y ws next ->
descriptor_change x y ws (table_address item) ->
let Goal:=cache_separation_step hp item next in
(cleanup_step(dec_clock x)y j ->Goal) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->~placed_workspace a op ->Goal).

Theorem history_after_workspace input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x) ->
workspace_relocations start head lower bs pl rows n bo arr tx log buf msg fence first ->
history_relocations head lower.
Proof.
intros D start At U P Front Before After Heads Cases.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
apply(history_relocation_cases start head lower M At).
- intros x Past On Lt;exact(proj1(proj1(Heads x Past On Lt))).
- intros x y j Past On Run Next Low W _ hp ws item next Hp Old New Change.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Past On ltac:(lia))as Inv.
destruct(Cases x y j Past On Run Next Low W Inv hp ws item next Hp Old New Change)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(placed_workspace a op))as[Placed|R];[|exact(Other pc u op NC Pc Site Fetch Call End No R)].
destruct(workspace_cases a op Placed)as(Kind & Buffer).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(consumer_arenas start x frame_loop lower M (declaration_base _ _ _ D) U P eq_refl Visit ltac:(lia))as Arena.
destruct(proj1(protected_memory input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D Site eq_refl End ltac:(lia) Kind Front Arena Buffer Fetch Call Before After Inv))as(w & q & A & B).
destruct(live_cache_unique x ws item w q Old A)as(E & F);subst w q.
destruct(live_cache_unique y ws item ws next B New)as(_ & Eq);subst next.
intros b len _ _ _ Gap;exact Gap.
Qed.
End QbY0.

Module QaT9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qcx QmQ QaDW QY QaT Qfm Qbf QbF QcY Qaj Qeq Qb1 QbA QQ QaR QdF Qab QaN Qer QrD QJ Qac QbYZ QbY0 QBa QmD QUD Qqi QnH Q8R QQD QN Qar QG QaF Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Joint.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.

Definition storage_with_cache (x y:S):=
storage_chains bs pl rows n bo arr tx log buf msg fence first y /\
(lower<clock y ->forall hp ws item next,heap_ptr_at x hp ->live_cache x ws item ->live_cache y ws next ->
descriptor_change x y ws (table_address item) ->cache_separation_step hp item next).

Definition history_writer_steps (Live:S->Prop):=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_with_cache x y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->reached driver head frame_dispatch_call a ->List.In(w2n op)packet_writers ->storage_with_cache x y).

Lemma history_writer_parts (Live:S->Prop):
mapped start ->payment_meter_origin head lower Live ->
storage_buffers head (lower+1) Live ->
history_writer_steps Live ->
storage_remaining start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
( (forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
live_history Live head x) ->
workspace_relocations start head lower bs pl rows n bo arr tx log buf msg fence first).
Proof.
intros M Fuel Buff Writers.
assert(H:forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_with_cache x y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->~placed_workspace a op ->storage_with_cache x y)).
{ intros x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
destruct(QdF.frame_loop_enter x On)as(_ & _ & _ & Pos).
assert(Time:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(QdF.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head frame_dispatch_call a)
by exact(reached_iteration_dispatch _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(packet_remaining_byte a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold placed_workspace.
+ now left.
+ right;now left.
+ right;right;now left.
+ right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia) Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(payment_dispatch_ranges start a x (proj1 M) Site eq_refl
(Fuel x Past On Time History a op eq_refl LocalSite Fetch (or_introl Range))).
}
split.
- intros x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(H x y j Past On Run Next Low W Lx History Ly Old Diff)as(End & Call).
split;[intro C;exact(proj1(End C))|].
intros pc u op a NC Pc Site Fetch Exec Back No Rest.
exact(proj1(Call pc u op NC Pc Site Fetch Exec Back No Rest)).
- intros Ready x y j Past On Run Next Low W Old hp ws item next Hp X Y Change.
pose proof(Ready y (prefix_next _ _ _ Past On Run) Next Low)as Hy.
destruct(history_live_edge Live head x y Past On Run Next Hy)as(Lx & Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Diff:state_frame y<>state_frame x).
{ intro E;revert Change;unfold descriptor_change,gas_cell.
rewrite(f_equal (@memory 64 HostMemory.HostMemory) E:memory y=memory x).
intros[N|(? & _ & N)];exact(N eq_refl). }
destruct(H x y j Past On Run Next ltac:(lia) W Lx (Ready x Past On ltac:(lia)) Ly Old Diff)as(End & Call).
split;[intro C;exact(proj2(End C) Low hp ws item next Hp X Y Change)|].
intros pc u op a NC Pc Site Fetch Exec Back No Rest.
exact(proj2(Call pc u op NC Pc Site Fetch Exec Back No Rest) Low hp ws item next Hp X Y Change).
Qed.
End Joint.
End QaT9.

Module QYo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qap QbF QaE Qb1 QbA QQ QaR QdF Qai QJ QbYZ QMO QbY0 QaT9 QBa QmD Qqi QQD QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma earlier_history (Live:S->Prop) head last:
live_history Live head last ->
forall x,Qb1.driver_prefix head x ->clock last<=clock x ->
live_history Live head x.
Proof.
intros Past x Prefix;induction Prefix as[|a b P IH On Step];intro Time;[constructor|].
destruct(QdF.frame_loop_enter a On)as(w & _ & _ & Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock b<=clock a-1)in Less.
pose proof(history_suffix Live head a P last Past ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as <-.
exact(history_next Live head a b (IH ltac:(lia)) P On Step A B).
Qed.

Theorem prefix_relocations input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
payment_meter_origin head lower Live ->storage_buffers head (lower+1) Live ->
history_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
live_history Live head x ->protected_driver start bs pl rows n bo arr tx log buf msg fence first x) ->
forall last,live_history Live head last ->lower<clock last ->history_relocations head (clock last-1).
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads last Past Time.
set(cut:=clock last-1).
assert(Bound:lower<=cut)by(unfold cut;lia).
assert(Ready:forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
cut<clock x ->live_history Live head x).
{ intros x Pr _ C;exact(earlier_history Live head last Past x Pr ltac:(unfold cut in *;lia)). }
refine(history_after_workspace input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D Site _ _ Front Before After _ _).
- intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia)).
- intros tag s scratch frame A T;exact(P tag s scratch frame A ltac:(lia)).
- intros x Pr On T;exact(Heads x Pr On ltac:(lia) (Ready x Pr On T)).
- refine(proj2(history_writer_parts start head cut bs pl rows n bo arr tx log buf msg fence first Live M _ _ _) Ready).
+ intros x Pr On T;exact(Fuel x Pr On ltac:(lia)).
+ intros x Pr On T;exact(Buff x Pr On ltac:(lia)).
+ intros x y j Pr On Run Next Low W Lx H Ly Old Diff.
destruct(Writers x y j Pr On Run Next ltac:(lia) W Lx H Ly Old Diff)as(End & Call).
assert(Lift:storage_with_cache lower bs pl rows n bo arr tx log buf msg fence first x y ->
storage_with_cache cut bs pl rows n bo arr tx log buf msg fence first x y).
{ intros(C & Rel);split;[exact C|intro T;apply Rel;lia]. }
split;[intro Cleanup;exact(Lift(End Cleanup))|].
intros pc u op a NC Pc Visit Fetch Eval Eq No Here Byte.
exact(Lift(Call pc u op NC Pc Visit Fetch Eval Eq No Here Byte)).
Qed.
End QYo.

Module Qv8.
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
Import extra.
Import HostMemory.
Import Qik Qcx Qbqt QaDW Qah Qbf QbF Qeq Qb1 QbA QQ Qab QnH QN Qam Qar Qad.
Import QYo QMO QtJ QmD QpP Qac QdF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition cache_clear_of (sel:word 64->N->Prop) (s:S):=
forall ws item,live_cache s ws item ->forall p len,sel p len ->
forall c k,instance_segments item c k ->segment_apart p len c k.

Lemma cache_clear_frame sel (x y:S):state_frame y=state_frame x ->
cache_clear_of sel x ->cache_clear_of sel y.
Proof.
intros E H ws item L;apply(H ws item).
change(live_cache (state_frame x) ws item);rewrite <-E;exact L.
Qed.

Theorem origin_cache_clear head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop) sel:
mapped head ->
(forall a,payment_origin Live head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall last,live_history Live head last ->lower<clock last ->history_relocations head (clock last-1)) ->
cache_clear_of sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin Live head a lower ->cache_clear_of sel a.
Proof.
intros M Stored Move Seed Bounds a (x & Prefix & On & Time & Eq & Hist).
apply(cache_clear_frame sel x a Eq).
clear a Eq.
induction Hist as[|a b P IH Past Enabled Step La Lb].
- exact(cache_clear_frame sel head (initial_frames head) eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock b<=clock a-1)in Le.
specialize(IH Past Enabled ltac:(lia)).
assert(Hb:live_history Live head b)by exact(history_next Live head a b P Past Enabled Step La Lb).
assert(Origin:payment_origin Live head a lower).
{ exists a;split;[exact Past|split;[exact Enabled|split;[lia|exact(conj eq_refl P)]]]. }
destruct(Stored a Origin)as(frames & (ws & item & _ & _ & Cache & Tables) & _).
intros w next New p len Sel c k Seg.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a Past))as Ma.
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock a) (proj1 Ma) eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct(classic(descriptor_change a b ws (table_address item)))as[Change|Same].
+ pose proof(Move b Hb ltac:(lia) a b Past Enabled Step On ltac:(lia) hp ws item next Ptr Cache New Change)as Carry.
destruct Tables as(h & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Bounds p len Sel)as(Lo & Size & End).
exact(Carry p len Lo ltac:(lia) ltac:(lia)(IH ws item Cache p len Sel)c k Seg).
+ pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache p len Sel c k Seg).
Qed.
End Qv8.

Module QTe.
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
Import alignment.
Import Qcw Qaw Qim QPr Qby Qas QhT QfI QT QaW QU Qde Qv6 Qre QgZ QoW QiL QQ QqW QadM Qac QaQ2 QbHI QbMi QHq Qdw Qia QkB QkA QaQ QN Qam Qar Qad QaX.
Import Qds QjV QBp.
Import Qii Qbj Qdq Qaro QkC QaH QiI Qd5 Qaz Qae.
Import Qil QlA QaE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Section Reserve.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).

Lemma history_reservation_seed:
registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
history_read_limit s dir (w2n tx) ->message_warm_order s msg ->w2n arr+128<=floor ->
exists hp parts records zones index,
let read:=fun b len=>directory_read_piece s hp dir parts records zones b len \/instance_segments index b len in
heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
history_frozen s dir (w2n tx) parts records zones index /\
runtime_tables_owning s bs tx msg fence first (fun b len=>owns b len \/read b len) /\
forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx.
Proof.
intros (Rt & Reg) Limit (Aa & Ak) Low.
destruct(history_catalog_meet s bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _
Reg Limit (N.le_refl _))
as(hp & parts & records & zones & old & fresh & index & Hp & Dir & Block & Tx & Rows & _ & Safe &
Name & _ & Start & Ready & Apart & _ & _ & Floor & _ & _ & (_ & Reads) & _).
destruct Rt as(h & os & fs & ws & H & Al & Max & BT & TF & FM & MF & FH & B & T & Bo & To & Warm & Group & ND & Bounds).
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H).
subst h.
assert(Ob:old=os).
{ apply(bound_reusable_rows_unique s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(bound_reusable_rows_unique s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
set(read:=fun b len=>directory_read_piece s hp dir parts records zones b len \/instance_segments index b len).
pose proof Dir as(_ & _ & _ & _ & _ & Lists).
assert(Span:forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx).
{ intros b len [P|I];split.
- exact(N.le_trans _ _ _ Low (catalog_read_piece_floor s hp dir _ _ _ floor Lists Floor b len P)).
- exact(proj1 Reads b len P).
- pose proof(instance_span s hp index b len Ready I);lia.
- exact(proj2 Reads index Name Ready b len I). }
exists hp,parts,records,zones,index.
refine(conj Hp(conj Max(conj (ex_intro _ hp (conj Dir(conj Reads(conj Name Ready))))(conj _ Span)))).
exists hp,old,fresh,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R & Away);split;[exact R|].
intros b len c k [Owner|Piece] Seg;[exact(Away b len c k Owner Seg)|].
apply in_app_or in I as[Peer|Hot].
+ destruct Piece as[P|Idx].
* destruct(Safe r Peer c k Seg)as(Cover & Records & Zones).
exact(catalog_pieces_apart s hp dir parts records zones c k Lists Cover Records Zones b len P).
* destruct(Apart c k b len (or_intror(or_intror(ex_intro _ r(conj Peer Seg)))) Idx);unfold segment_apart;auto.
+ pose proof(warm_header_after_message s msg ws Warm Aa Ak r Hot).
pose proof(reusable_table_start s hp r c k R Seg).
pose proof(Span b len Piece);left;lia.
- intros b len [Owner|[P|I]].
+ exact(Bounds b len Owner).
+ exact(directory_piece_bounds s hp dir parts records zones Dir b len P).
+ destruct Ready as(Base & _ & Wide & Table);exact(table_contents_segments _ _ _ _ _ _ Table Base Wide b len I).
Qed.
End Reserve.

Section Carried.
Context {F:Type}(bs arr tx log msg fence first dir:word 64).
Definition reserved_history_reads (x:state 64 F):=
exists hp parts records zones index,
let read:=fun b len=>directory_read_piece x hp dir parts records zones b len \/instance_segments index b len in
heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
history_frozen x dir (w2n tx) parts records zones index /\
runtime_tables_owning x bs tx msg fence first read /\
forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx.




 


End Carried.
End QTe.

Module Qr1.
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
Import alignment.
Import Qcw Qaw Qim QPr Qby Qas QhT QfI QT QaW QU Qde Qv6 Qre QgZ QoW QiL QQ QqW QadM Qac QaQ2 QbHI QbMi QHq Qdw Qia QkB QkA QaQ QN Qam Qar Qad QaX.
Import Qds QjV QBp.
Import Qii Qbj Qdq Qaro QkC QaH QiI Qd5 Qaz Qae.
Import Qil QlA QaE.
Import QbL QbV QiB QTe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Section Fixed.
Context {F:Type}(dir:word 64)(lo ceiling:N)(owns:word 64->N->Prop).
Definition covered_reads (s:state 64 F):=
exists hp parts records zones index,heap_ptr_at s hp /\
history_frozen s dir ceiling parts records zones index /\
forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
owns b len /\lo<=w2n b /\w2n b+len<=ceiling.

Lemma covered_limit s:covered_reads s ->history_read_limit s dir ceiling.
Proof.
intros(hp & parts & records & zones & index & H & Seed & _).
exact(history_frozen_limit s dir ceiling parts records zones index Seed).
Qed.

Lemma covered_same s t:state_frame t=state_frame s ->covered_reads s ->covered_reads t.
Proof.
intros E (hp & parts & records & zones & index & H & (h & Dir & Reads & Name & Ready) & Sub).
exists hp,parts,records,zones,index.
split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|split].
- exists h;split;[exact(catalog_directory_same_frame s t h dir parts records zones E Dir)|].
change(catalog_reads_before(state_frame t)h dir parts records zones ceiling /\
FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address index)) /\
instance_ready(state_frame t)h index).
rewrite E;auto.
- intros b len P;apply Sub.
change(directory_read_piece(state_frame s)hp dir parts records zones b len \/instance_segments index b len).
now rewrite <-E.
Qed.

Lemma covered_step (s t:state 64 F) hp top parts records zones index:
covered_reads s ->
history_frozen s dir ceiling parts records zones index ->mapped s ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
covered_reads t.
Proof.
intros(h & ps & rs & zs & ix & Ptr & (m & Old & Limit & Id & Live) & Span)
(n & Dir & Reads & Name & Ready) M H P Grow Dom Byte A I Keep.
assert(U:forall u,heap_ptr_at s u ->u=hp)by(intros u Hu;unfold heap_ptr_at in Hu,H;rewrite H in Hu;now injection Hu).

pose proof(U h Ptr)as ->;pose proof(U m (proj1 Old))as ->;pose proof(U n (proj1 Dir))as ->.
assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v /\records v).
pose proof(history_directory_meet s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,directory_read_piece s hp dir ps common zs b len ->
directory_read_piece s hp dir ps rs zs b len /\directory_read_piece s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] & N)|(v & k & [L _] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto.
- apply(directory_read_piece_origin s s hp hp dir parts ps records zones Dir (fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto. }
assert(Seen:history_frozen s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
assert(W:forall b len,directory_read_piece s hp dir ps common zs b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Q;exact(Keep b len(or_introl(proj2(Back b len Q)))). }
exists top,ps,common,zs,index;split;[exact P|split].
- refine(history_frozen_step s t dir ceiling ps common zs index hp top Seen M H P Grow Dom Byte A I _).
intros b len [Q|Q];[exact(W b len Q)|exact(Keep b len(or_intror Q))].
- intros b len [Q|Q];apply Span;[left|now right].
exact(proj1(Back b len(directory_read_piece_origin s t hp top dir ps ps common zs Both W b len Q))).
Qed.
End Fixed.

Lemma covered_reserved {F}(s:state 64 F)bs arr tx msg fence first dir owns:
runtime_tables_owning s bs tx msg fence first owns ->
covered_reads dir (w2n arr+128) (w2n tx) owns s ->
reserved_history_reads bs arr tx msg fence first dir s.
Proof.
intros R (hp & parts & records & zones & index & H & Frozen & Span).
pose proof R as(h & _ & _ & _ & Ptr & _ & Max & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen(conj (runtime_subset s bs tx msg fence first _ _ R _) _)))).
- intros b len I;exact(proj1(Span b len I)).
- intros b len I;exact(proj2(Span b len I)).
Qed.
End Qr1.

Module QTP.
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
Import alignment.
Import Qcw Qcx Qby Qde Qil QbL Qv8 Qii Qr1 QN Qam Qar Qad QbV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QlR.

Definition selected_cache_reads (s:S) ceiling (owns:word 64->N->Prop) b len:=
owns b len /\w2n b+len<=ceiling /\
forall ws item,live_cache s ws item ->forall c k,instance_segments item c k ->segment_apart b len c k.

Lemma selected_cache_clear s ceiling owns:cache_clear_of (selected_cache_reads s ceiling owns) s.
Proof. intros ws item L b len (_ & _ & Clear);exact(Clear ws item L). Qed.

 
Theorem select_cache_reads s dir lo ceiling owns:
covered_reads dir lo ceiling owns s ->cache_read_layout s dir ->
covered_reads dir lo ceiling (selected_cache_reads s ceiling owns) s.
Proof.
intros(h & ps & rs & zs & ix & Ptr & (m & Old & Limit & Id & Live) & Span)
(hp & parts & records & zones & index & Dir & Name & Ready & Clear).
pose proof(proj1 Dir)as H.
assert(U:forall u,heap_ptr_at s u ->u=hp)by(intros u Hu;unfold heap_ptr_at in Hu,H;rewrite H in Hu;now injection Hu).

pose proof(U h Ptr)as ->;pose proof(U m (proj1 Old))as ->;
assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v /\records v).
pose proof(history_directory_meet s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,directory_read_piece s hp dir ps common zs b len ->
directory_read_piece s hp dir ps rs zs b len /\directory_read_piece s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] & N)|(v & k & [L _] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto.
- apply(directory_read_piece_origin s s hp hp dir parts ps records zones Dir (fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto. }
assert(Seen:history_frozen s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
exists hp,ps,common,zs,index;refine(conj H(conj Seen _)).
intros b len Q.
assert(Prev:directory_read_piece s hp dir ps rs zs b len \/instance_segments index b len).
{ destruct Q as[D|D];[left;exact(proj1(Back b len D))|now right]. }
destruct(Span b len Prev)as(Own & Lo & End).
split;[|auto];split;[exact Own|split;[exact End|]].
intros ws item L;apply(Clear ws item L b len).
destruct Q as[D|D];[left;exact(proj2(Back b len D))|now right].
Qed.
End QTP.

Module Qa0V.
Import QlR.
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
Import alignment.
Import Qcw Qcx Qby Qde Qil QbL Qv8 Qii Qr1 QN Qam Qar Qad QbV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QTP QhY QjV QQ Qbj Qdo.

 
Lemma cache_read_layout_step (s t:S) dir hp top parts records zones index ws item:
cache_read_layout s dir ->live_cache s ws item ->live_cache t ws item ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
cache_read_layout t dir.
Proof.
intros Seed Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep.
pose proof(proj1 Dir)as H.
pose proof(catalog_reads_before_frontier _ _ _ _ _ _ _ Dir (N.le_refl _))as Limit.
assert(Fz:history_frozen s dir (w2n hp) parts records zones index).
{ exists hp;auto. }
assert(Any:covered_reads dir 0 (w2n hp) (fun _ _=>True) s).
{ exists hp,parts,records,zones,index;refine(conj H(conj Fz _)).
intros b len P;split;[exact Logic.I|split;[lia|]].
destruct P as[D|D];[exact(proj1 Limit b len D)|exact(proj2 Limit index Name Ready b len D)]. }
pose proof(select_cache_reads s dir _ _ _ Any Seed)as Sel.
destruct(covered_step dir _ _ _ s t hp top parts records zones index Sel Fz M H Ptr Grow Dom Byte A I Keep)
as(h & ps & rs & zs & ix & P & (m & D & L & N & R) & Span).
pose proof(proj1 D)as Q;unfold heap_ptr_at in P,Q;rewrite P in Q;injection Q as <-.
exists h,ps,rs,zs,ix;refine(conj D(conj N(conj R _))).
intros w q Live b len Piece.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(selected_cache_clear s (w2n hp) (fun _ _=>True) ws item Before b len (proj1(Span b len Piece))).
Qed.
End Qa0V.

Module Q4k.
Import QoX.
Import Qac.
Import QlR.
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
Import alignment.
Import Qcw Qcx Qby Qde Qil QbL Qv8 Qii Qr1 QN Qam Qar Qad QbV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QTP QhY QjV QQ Qbj Qdo.

Import Qa0V.
Import QHl.

Lemma builder_cache_layout_step (s t:S) dir hp top parts records zones index ws item:
builder_cache_layout s dir ->live_cache s ws item ->live_cache t ws item ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
builder_cache_layout t dir.
Proof.
intros (Layout & Zones) Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep;split.
- exact(cache_read_layout_step s t dir hp top parts records zones index ws item Layout Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep).
- exact(zone_layout_step s t dir hp top parts records zones ws item Zones Before After Dir M Dom Byte Ptr Grow A
(fun p len J=>Keep p len(or_introl J))).
Qed.
End Q4k.

Module QrA.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qcx QaDW Qju Qax Qbf QbF Qcv QbR Qcd Qeq Qb1 QbA QaR Qf2 QgR Qan QJ Qbfl QnH QaP QeO Qaa QN.
Import Qab Qd0 Qah Qby QdF Qii QmD Qde Qad Qam QQ Qac Qae QMO Qaf QiB QjV Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example loop_checks:
forallb(excluded_entry history_loop_mark writer_family)(functions guestAst)=true /\
check_marks [] frame_loop=true /\writes_other_heap frame_loop=true /\
excludes_site mem_init_mark after_memory_init frame_loop=true /\history_loop_mark frame_loop=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")after_builder_name frame_iteration=true /\
forallb(entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name frame_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma history_next_heap {F}(s t:state 64 F) hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
allocated_through (w2n hp)(globals t).
Proof.
intros Code H Cap On Run.
destruct loop_checks as(Table & Marks & Pure & NoInit & Mark).
assert(NoReset:forall p z a,reached frame_loop s p z ->calls_here p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(frame_loop_enter s On)as(w & Guard & NZ & Cl).
refine(runtime_heap_floor frame_loop s (w2n hp) Code NoReset history_loop_mark Table Marks Pure _
frame_loop t _ Mark).
- exists hp;exact(conj H(conj(N.le_refl _)Cap)).
- eapply reached_child;[apply reached_root|exact(while_next_run _ _ _ w None t Guard NZ Cl Run (or_introl eq_refl))].
Qed.

Lemma history_limit_same {F}(s t:state 64 F)dir ceiling:
state_frame t=state_frame s ->history_read_limit s dir ceiling ->history_read_limit t dir ceiling.
Proof.
intros E (hp & parts & records & zones & Dir & Reads).
exists hp,parts,records,zones;split.
- exact(catalog_directory_same_frame s t hp dir parts records zones E Dir).
- change(catalog_reads_before(state_frame t)hp dir parts records zones ceiling);now rewrite E.
Qed.

Import Qr1.
Section Prefix.
Context {F:Type}(Live:state 64 F->Prop)(s:state 64 F)(dir:word 64)(ceiling lower lo:N)(owns:word 64->N->Prop).

 
Definition history_read_writes:Prop:=
forall x y,Qb1.driver_prefix s x ->live_history Live s x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->Live x ->Live y ->
covered_reads dir lo ceiling owns x ->
exists hp parts records zones index,heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
history_frozen x dir ceiling parts records zones index /\
(forall b len,directory_read_piece x hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory y a=memory x a).

Theorem history_live_limit:
mapped s ->covered_reads dir lo ceiling owns s ->history_read_writes ->
forall x,live_history Live s x ->enters_loop frame_guard x=true ->lower<clock x ->
covered_reads dir lo ceiling owns x.
Proof.
intros M Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(covered_same dir lo ceiling owns s (initial_frames s) eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
specialize(IH On ltac:(lia)).
destruct(Writes a b Prefix P On Run Again Time La (Lb Again) IH)
as(hp & parts & records & zones & index & H & Cap & Frozen & Keep).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached s a Prefix))as Ma.
destruct(history_next_heap a b hp (proj1 Ma) H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct directory_checks as(C & K & I & J).
exact(covered_step dir lo ceiling owns a b hp top parts records zones index IH Frozen Ma H Pt Grow D B
(run_keeps_key _ _ C (frame_iteration,dec_clock a)(proj1 Ma) K _ _ Run)
(run_keeps_key _ _ I (frame_iteration,dec_clock a)(proj1 Ma) J _ _ Run) Keep).
Qed.
End Prefix.
End QrA.

Module Qub.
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
Import alignment.
Import panLang.

Import Qcx Qby Qd0 QiB Qah Qde Qbf QbF Qeq QbA QQ QdF Qab QoX Q4k Qii Qlg Qj1 Qr1 Qmf QrA QDn QmD Qam Qar Qzz Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma history_zone_start (s:S) dir area tx:
history_reads_within s dir (bounded_reads area tx) ->
history_zone_gap s dir tx (dimword 64).
Proof.
intros(h & ps & rs & zs & D & _ & _ & Lists).
exists h,ps,rs,(common_list_zones zs (fun _ _=>bounded_reads area tx)).
split;[exact(resident_directory s h dir ps rs zs _ D Lists)|].
intros ad j b n Known [_ (p & len & (Bound & _) & Lo & Hi)].
left;lia.
Qed.

Theorem history_live_zone_limit (Live:S->Prop) head dir (tx:word 64) high lo owns:
mapped head ->covered_reads dir lo (w2n tx) owns head ->
history_zone_gap head dir tx (dimword 64) ->
history_read_writes Live head dir (w2n tx) high lo owns ->
forall x,live_history Live head x ->enters_loop frame_guard x=true ->high+1<clock x ->
history_zone_gap x dir tx (dimword 64).
Proof.
intros M Cover Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- destruct Seed as(h & ps & rs & zs & Dir & Gap).
exists h,ps,rs,zs;split;[exact(catalog_directory_same_frame head (initial_frames head) h dir ps rs zs eq_refl Dir)|exact Gap].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
pose proof(history_live_limit Live head dir (w2n tx) high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia) La (Lb Again) Reads)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _) & Keep).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a Prefix))as Ma.
destruct(history_next_heap a b hp (proj1 Ma) H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(history_zone_step a b dir tx (dimword 64) hp top parts records zones (IH On ltac:(lia))
Dir Ma D B Pt Grow _ (fun p len J=>Keep p len(or_introl J))).
refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (frame_iteration,dec_clock a)(proj1 Ma) _ _ _ Run);
vm_compute;reflexivity.
Qed.

Definition history_scan_limits (s:S) dir (tx:word 64) :=
history_read_limit s dir (w2n tx) /\history_zone_gap s dir tx (dimword 64).

Lemma history_layout_limits_step (s t:S) dir hp top parts records zones index ws item (tx:word 64):
history_zone_gap s dir tx (dimword 64) ->
history_frozen s dir (w2n tx) parts records zones index ->
builder_cache_layout s dir ->live_cache s ws item ->live_cache t ws item ->
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
builder_cache_layout t dir /\history_scan_limits t dir tx.
Proof.
intros Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep.
pose proof Frozen as(h & Dir & _ & Name & Ready).
pose proof(proj1 Dir)as Ph;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
split;[exact(builder_cache_layout_step s t dir hp top parts records zones index ws item Layout Old New Dir Name Ready M Pt Grow Dom Byte A I Keep)|].
split.
- exact(history_frozen_limit t dir (w2n tx) parts records zones index
(history_frozen_step s t dir (w2n tx) parts records zones index hp top Frozen M H Pt Grow Dom Byte A I Keep)).
- exact(history_zone_step s t dir tx (dimword 64) hp top parts records zones Gap Dir M Dom Byte Pt Grow A
(fun p len J=>Keep p len(or_introl J))).
Qed.
End Qub.

Module QcFt.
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
Import Parameters.
Import QaA Qb6 QY QT Qca QU Qee Qff QvO QZ QbM Qaq Qlt QaK QaL QQ QaR Qbz Qct QfA Qac Qag Qcn QgT QN Qvp Qs2 Qjt Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section StartupFields.
Variable offset:N.
Hypothesis Slot:offset=112 \/offset=168 \/offset=176.
Lemma exception_stack_pointer {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev offset=gas_cell s ev offset.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i [112;168;176] ->active_cell t ev rec (ev+n2w i)%w (gas_cell s ev i)).
{ intros i In;apply(mapped_handler_cell s t ev rec err rv _ _ M Empty (conj Ev(conj Cur eq_refl)) Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep offset ltac:(cbn;intuition)))).
Qed.
Lemma pointer_same_data {F}(s t:state 64 F) ev:memory_globals t=memory_globals s ->gas_cell t ev offset=gas_cell s ev offset.
Proof. intro E;unfold gas_cell;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem quiet_start_pointer {F}(s t:state 64 F) ev rec ret:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->quiet_system_message s ev ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->gas_cell t ev offset=gas_cell s ev offset.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & Cur & Empty & St).
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:gas_cell before ev offset=gas_cell s ev offset /\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z ev (Some(panSem.Return v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
split;[exact(pointer_same_data s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst)(quiet_prologue_data s en z ev (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
destruct(startup_stack_data s st ev rec Same Live)as(V & R & B & P).
pose proof(exception_stack_pointer st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_ & Cu & _).
split;[rewrite(pointer_same_data u before ev(f_equal (@memory_globals F) Res)),Height;exact(pointer_same_data s st ev Same)|change(FLOOKUP(globals(state_frame before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H & CurB);rewrite(pointer_same_data last t ev End),<-H.
destruct(startup_tail_writes _ _ _ _ CurB Tail)as(_ & [Same|(_ & Safe)]);unfold gas_cell;[now rewrite Same|apply Safe].
assert(Max:offset<=176)by lia.
intro E;apply(f_equal w2n)in E;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma snapshot_pointer {F}(s u:state 64 F)ev rec:
code s=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->gas_cell u ev offset=gas_cell s ev offset.
Proof.
intros C Fr Gap R Path;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
assert(Max:offset<=176)by lia.
destruct(snapshot_effect s last rec C R Snap)as(_ & Keep);rewrite(pointer_same_data last u ev(eq_sym Same));unfold gas_cell;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End StartupFields.
End QcFt.

Module QaQ3.
Import Qov Qh1 Qar.
Import QaNG Qgk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaDk Qb0 QbG Qas QT QU QbX QdN Qai Qaxk Qaf Q9M QJ Qoo Qdx QeO Qaa QN QG QPE QaYc Qad QPk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
End QaQ3.

Module Qb6x.
Import QbA2 Qa4G QaNH.
Import Qgk Qa0P.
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
Import Qaw Qit QbI QbG QxF Qas QY QT Qah QiQ QU QJs Qpy Quc Qcm QZp Qap QZ Qaq Qjq Qak QaD QQ Q80 Qa6 Qcc QpH Qab Qai Qbz Qh7 Qfa QJ QaY Qac QaNH Qcfq Qco Qaa QN Qam QhK QG Qaz QaIF Qa1E Qbe Qbs Qdp QpB.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Theorem history_dispatch_links input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome false rv,t) ->lower<=clock t ->
(forall ptr,gas_cell s msg 24=Word ptr ->aligned 3 ptr /\w2n sponge_frontier<=w2n ptr /\
forall nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
caller_table_links s ->caller_table_links t /\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site false _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome false rv,end_))in R.
destruct(unary_finished_with_continuation false dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
destruct(Geometry ptr Word)as(Al & Sp & Low).
destruct(output_nibble_order input ctxt s0 k out dispatch_body s D Out Site)as(owner & nib & B & Nib & Above).
assert(NibE:FLOOKUP(globals ent)nibble_key=Some(ValWord nib)).
{ change(FLOOKUP(globals(state_frame ent))nibble_key=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(history_ext_links input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as Held.
pose proof(history_ext_snapshot input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as ReadSnap.
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:caller_table_links t /\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _ (proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(account_snapshot_trans s ent ef bs tx
(account_snapshot_frame s s ent bs tx (eq_trans En Same)(account_snapshot_start s bs tx)) ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BsE & TsE & _).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(history_recipient_layout ent bs pl rows n bo arr tx log buf ptr
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand) Lo Hi)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE ltac:(pose proof(Low nib Nib);lia) Front
(Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Clear
(account_snapshot_frame sys s ent bs tx (eq_trans En Same) Seed)
(proj1(caller_table_links_frame s ent (eq_trans En Same) Live bs tx BsE TsE)) Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(state_frame ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run
ltac:(now rewrite Exit) Cover Message _
(message_group_block_rows post bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover FinalTables)
(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)
_ FinalTables (caller_table_links_frame ef post Frame Held) Tail).
all: assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a)
by(intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(reached_domain _ _ _ _ Next).
- unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & FrameLow);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qb6x.

Module Qdzi.
Import QbA2 Qa4G QaNH.
Import Qgk Qa0P.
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
Import Qaw Qit QbI QbG QxF Qas QY QT Qah QiQ QU QJs Qpy Quc Qcm QZp Qap QZ Qaq Qjq Qak QaD QQ Q80 Qa6 Qcc QpH Qab Qai Qbz Qh7 Qfa QJ QaY Qac QaNH Qcfq Qco Qaa QN Qam QhK QG Qaz QaIF Qa1E Qbe Qbs Qdp QpB.
Import Qb6x QcZ5 Qb6j.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
 
Theorem history_dispatch_links_local input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(dispatch_body,s))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome false rv,t) ->lower<=clock t ->
(forall ptr,gas_cell s msg 24=Word ptr ->aligned 3 ptr /\w2n sponge_frontier<=w2n ptr /\
forall nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
caller_table_links s ->caller_table_links t /\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site false _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome false rv,end_))in R.
destruct(unary_finished_with_continuation false dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
destruct(Geometry ptr Word)as(Al & Sp & Low).
destruct(output_nibble_order input ctxt s0 k out dispatch_body s D Out Site)as(owner & nib & B & Nib & Above).
assert(NibE:FLOOKUP(globals ent)nibble_key=Some(ValWord nib)).
{ change(FLOOKUP(globals(state_frame ent))nibble_key=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(history_ext_links input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as Held.
pose proof(history_ext_snapshot input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as ReadSnap.
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before_local input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:caller_table_links t /\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _ (proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(account_snapshot_trans s ent ef bs tx
(account_snapshot_frame s s ent bs tx (eq_trans En Same)(account_snapshot_start s bs tx)) ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BsE & TsE & _).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(history_recipient_layout ent bs pl rows n bo arr tx log buf ptr
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand) Lo Hi)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE ltac:(pose proof(Low nib Nib);lia) Front
(Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Clear
(account_snapshot_frame sys s ent bs tx (eq_trans En Same) Seed)
(proj1(caller_table_links_frame s ent (eq_trans En Same) Live bs tx BsE TsE)) Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(state_frame ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links_local input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run
ltac:(now rewrite Exit) Cover Message _
(message_group_block_rows post bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover FinalTables)
(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)
_ FinalTables (caller_table_links_frame ef post Frame Held) Tail).
all: assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a)
by(intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(reached_domain _ _ _ _ Next).
- unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & FrameLow);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qdzi.

Module QcfE.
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
Import Qaw QkF QkM QhU QxF QY QiQ Qsd Qbg QAE QaD QQ QaR Qd2 Qet Qk0 Qab Qbz Qh7 Qfa QJ Qac Qag QW2 Q4B Qco QeO Qaa QN Qad Qbk Qdo.
Import Base.
Import words.
Import Q4B QarW.
Import QkM Qb6 Qjr QiQ Qbg Qvi QRZ Qet Qc9 Qae.
Import QaC Qaj QaI QaN QaF QgK QW2 Qd2 Qsd Qh7 QgT QSI QasC Qasi Qasj Qatf.

Import QVs QuC QasA QapS Qapx.
Import QkF QhU QEf Q2B Qdl QaE QdF Qkf QpP Qas2 QeB Q4c Qdo.
Import Qbx QgN Qey Qas1 QasD.
Import QrE QbJl Qlg QCZ QbEf QaHo QaWq QbiA QaPm QcET.
Import Qby Qca Q7K QbM Qmn Qbz QbHG Qbk QO9.
Import QkC.
Import QYA Qam.
Import QaQ QaiA.
Import QbN QxF Qaav Qap QaK QaD Qa6 Qk0 Qbi Qbwf Qco QoF QbB QpB.
Import Qcqn Qb6w Qew Qaz Qals Qcqo QaAe QbQ3 QaA Qox Qdx Qdq QaL Q7k.
Import Qavl QafC Qad9 Qub Qdw QbYj.
Import Qjt QaDk Q80.
Import Qc5 QbE QcFt Qbgq QXO Qbgr Qb5B Qajt QcmZ QbS QSY QbD.
Import QbA2 Qov Qh1.
Import Qgk Qwv Quu Qjm Qar Qad.
Import Qaw Qit Q8Q Qb0 QbG Qas QY QT QU QbX Qav Qbn QZ Qjq Qak QdN QbqW QHT QAE QQ QaR QtW Qab Qai Qfa QaUD Qaf Q9M QJ QaY QaYX Qac Qag Qoo QaQ3 QeO Qaa QN QhK QG QPE QaVv Qbgp QaYc Qbs QPk Qdp.
Import Qaq Qct Qb39 QfA Qer Qao Qau Qcn Qcc Qb6x Qdzi Qb6v QbYM.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem prepared_links input ctxt s0 k out sys s post lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
evaluate(preparation,s)=(None,post) ->lower<=clock post ->
opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->leaf_table_slot s msg 152 first ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell dir floor(bounded_reads area tx) ->
(forall ptr,gas_cell s msg 24=panSem.Word ptr ->aligned 3 ptr /\w2n sponge_frontier<=w2n ptr /\
forall nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
caller_table_links s ->caller_table_links post.
Proof.
intros D start Out Sub Visit Prior Saved Prep Cut Layout Link Empty Input Warm Slot0 Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Group Scan Geometry Live.
pose proof(reached_trans _ _ _ _ _ _ Out Sub)as Sys.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached process_child_tail s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(reached_trans _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->memory_globals post=memory_globals finish ->
caller_table_links finish ->caller_table_links post).
{ intros finish Domain Byte Eq L;destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
exact(caller_table_links_data finish post Eq ltac:(now rewrite Dp,Domain) ltac:(now rewrite Bp,Byte) L). }
destruct(source_work_total statement_steps preparation s)as(work & W).
destruct(normal_preparation_mapped_trace s post work (proj1 Ms) Prep W)as[(Data & _)|(depth & finish & v & j & _ & Entry & Call & _ & Data & _ & _ & At)].
- exact(Step s eq_refl eq_refl Data Live).
- pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:gas_cell depth child 112=panSem.Word msg)by(unfold gas_cell;now rewrite Mem).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(scalar_frame_access depth child 112 Md Record);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch false depth finish child msg te v (proj1 Md) Ev Dom K Te Zero Call)
as(dispatch & ended & val & Here & Frame & Eval & End).
pose proof(reached_trans _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(reached_trans _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(reached_trans _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & BT & TF & FM & MF & FH & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold heap_ptr_at;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
destruct(owned_catalog_heap_frame_within s dispatch hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
(bounded_reads area tx) owns Cover Ms Group Scan Fr ltac:(now rewrite G) ltac:(now rewrite G))as(Own & Bound).
assert(Slot1:leaf_table_slot dispatch msg 152 first)
by(destruct Slot0 as(Dm & Cm);split;[now rewrite D1|unfold gas_cell in *;now rewrite Dt]).
assert(Args:system_recipient_inputs dispatch msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Dt).
assert(Handle:message_warm_handle dispatch child msg)by(unfold message_warm_handle,gas_cell in *;now rewrite G,Dt).
assert(Slot:leaf_table_slot dispatch child 112 msg)
by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Mc);apply(scalar_frame_access dispatch child _ Mc Record);
[lia|reflexivity|lia|reflexivity]. }
assert(Ord:dispatch_order dispatch(child+n2w 168)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M
(declaration_base _ _ _ D) U P RootPrep ltac:(lia) Layout At Entry Here).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(dispatch_body,dispatch)))).
{ pose proof(reached_return_time _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
assert(EvD:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(rewrite G;exact Active).
assert(KD:gas_cell dispatch child 112=panSem.Word msg)by exact(proj2 Slot).
assert(EndCut:lower<=clock ended)by(rewrite Eval in Done;exact Done).
assert(Before:withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell dir floor(w2n fence)).
{ destruct(read_ceiling dispatch bs pl rows n bo arr tx log buf cell dir floor _ Bound)
as(h1 & p1 & r1 & z1 & X1 & A1 & A2 & A3 & A4 & A5 & Rd & Ix).
exists h1,p1,r1,z1;do 6(split;[assumption|]);split.
- intros b k0 Q;pose proof(Rd b k0 Q);lia.
- intros it N1 R1 b k0 Q;pose proof(Ix it N1 R1 b k0 Q);lia. }
assert(DataD:memory_globals dispatch=memory_globals s)by(unfold memory_globals;now rewrite Dt,G).
destruct(history_dispatch_links_local input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first owns
D Out (reached_trans _ _ _ _ _ _ Sub Site) Sub Site Done Record EvD KD Args Handle Ord Order Base Front CellFit BufFit KeyEarly ArrEnd
Cover Own Before Slot1 Prior Saved Eval EndCut
ltac:(intros ptr Rd;unfold gas_cell in Rd;rewrite Dt in Rd;rewrite G;exact(Geometry ptr Rd))
(caller_table_links_data s dispatch DataD D1 Byte Live))as(Le & _).
destruct(evaluate_invariants _ _ _ _ Eval)as(De & _ & Be & _).
refine(Step ended _ _ _ Le).
+ now rewrite De,D1.
+ now rewrite Be,Byte.
+ rewrite Data;exact(f_equal memory_globals End:memory_globals(state_frame finish)=memory_globals(state_frame ended)).
Qed.

 
Theorem started_head_fields (x y head:state 64 HostMemory.HostMemory) child rec:
mapped x ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->startup_stack x child rec ->quiet_system_message x child ->
evaluate(start_call,x)=(None,y) ->state_frame head=state_frame y ->
driver_stack_placed head /\active_child head child /\
(forall i,i=16 \/i=112 \/i=168 \/i=176 ->gas_cell head child i=gas_cell x child i).
Proof.
intros Mx Fr Bottom Gap St Quiet Call Head.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Me:mapped en)by exact Mx.
pose proof(quiet_start_stack en z child rec ret Me Fr Gap St Quiet Body)as Sz.
assert(Eq:memory_globals head=memory_globals z).
{ change(memory_globals(state_frame head)=memory_globals z);rewrite Head,Ey;reflexivity. }
pose proof(startup_stack_data z head child rec Eq Sz)as Sh.
split;[exists child,rec;exact(conj Fr(conj Bottom(conj Gap Sh)))|split;[exact(proj1 Sh)|]].
intros i Slot;transitivity(gas_cell z child i);[unfold gas_cell;now rewrite(f_equal fst Eq:memory head=memory z)|].
change(gas_cell x child i)with(gas_cell en child i).
destruct Slot as[->|Slot];[exact(quiet_start_height en z child rec ret Me Fr Gap St Quiet Body)|].
exact(quiet_start_pointer i Slot en z child rec ret Me Fr Gap St Quiet Body).
Qed.
End QcfE.

Module Qbfu.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl Qbz QbD.
Import Qauf QO0 QPa Qee.
Import Qa1m.
Import QaXm Qdb QJD QaMp.
Import Qbm3 Qce.
Import option.
Import QaQw Q3F.
Import QaSi Q7C QdQ Qm4.
Import Qa44 Qgr QgV Qag Qce.
Import QcNc Qa45 QaZY QaPz.
Import QaT.
Import Qs2 Qee.
Import QaXm.
Import QhQ.

Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qcn QaU Qex Qvp QpV Q2K Qbm3 QfA.
Import panSem panProps.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma returned_not_timeout (x:panSem.v 64):Some(panSem.Return x)<>Some(TimeOut:panSem.result 64).
Proof. discriminate. Qed.

 
Lemma same_run_value {F}(p:prog 64)(a b u v:state 64 F) x y:
b=set_clock(clock b)a ->
evaluate(p,a)=(Some(panSem.Return x),u) ->evaluate(p,b)=(Some(panSem.Return y),v) ->
x=y /\state_frame u=state_frame v /\locals u=locals v.
Proof.
intros Eq A B.
pose proof(evaluate_add_clock_eq p a (Some(panSem.Return x)) u (clock b) (conj A (returned_not_timeout x)))as A1.
pose proof(evaluate_add_clock_eq p b (Some(panSem.Return y)) v (clock a) (conj B (returned_not_timeout y)))as B1.
assert(Same:set_clock(clock b+clock a)b=set_clock(clock a+clock b)a)
by(rewrite Eq at 2;rewrite N.add_comm;destruct a;reflexivity).
rewrite Same,A1 in B1.
pose proof(f_equal fst B1)as Ex;pose proof(f_equal snd B1)as Est;cbn[fst snd]in Ex,Est;clear B1.
split;[injection Ex as Ex;exact Ex|].
split;[exact(f_equal state_frame Est)|exact(f_equal (@locals _ _) Est)].
Qed.

Lemma same_frame_entry {F}(s t:state 64 F) ls:
state_frame t=state_frame s ->
set_locals ls(dec_clock t)=set_clock(clock(set_locals ls(dec_clock t)))(set_locals ls(dec_clock s)).
Proof. intro E;destruct s,t;cbn in E |- *;injection E;intros;subst;reflexivity. Qed.

Definition index_tail:prog 64:=match function_body guestFn_precompile_index with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Definition index_reads:prog 64:=match index_tail with Seq _ p=>p|_=>panLang.Skip end.
Definition index_choice:prog 64:=match index_reads with Dec _ _ _ (Dec _ _ _ p)=>p|_=>panLang.Skip end.

Lemma index_first_guard {F}(s u:state 64 F)x:
evaluate(index_tail,s)=(Some(panSem.Return x),u) ->
(FLOOKUP(locals s)(strlit "z")=Some(ValWord(n2w 0)) /\x=ValWord(n2w 0)) \/
(FLOOKUP(locals s)(strlit "z")<>Some(ValWord(n2w 0)) /\evaluate(index_reads,s)=(Some(panSem.Return x),u)).
Proof.
intro E;change index_tail with(Seq(If(Cmp Equal(Var Local(strlit "z"))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)index_reads)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;destruct(FLOOKUP(locals s)(strlit "z"))as[[[w]| | ]|]eqn:Z;try discriminate E.
cbn[word_cmp ValWord]in E.
destruct(classical_dec(w=n2w 0))as[->|Nz].
- left;split;[reflexivity|].
assert(T:bool_decide(n2w 0=n2w 0:>word 64)=true)by(apply bool_decide_spec;reflexivity).
rewrite T in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[|discriminate E].
pose proof(f_equal fst E)as Q;cbn[fst]in Q;injection Q as <-;reflexivity.
- right;split;[intro Q;injection Q as Q;exact(Nz Q)|].
assert(T:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
rewrite T in E;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;exact E.
Qed.

Ltac index_step Hi Lo A:=
match type of A with
|context[evaluate(_,_)]=>first [rewrite fix_clock_evaluate in A|rewrite evaluate_eqn in A];cbn[evaluate_body eval extra.OPT_MMAP fst]in A
|context[FLOOKUP(locals _)(strlit "hi")]=>rewrite Hi in A;cbn[ValWord word_cmp negb fst]in A
|context[FLOOKUP(locals _)(strlit "lo")]=>rewrite Lo in A;cbn[ValWord word_cmp negb fst]in A
|context[bool_decide ?P]=>first
[match goal with Q:bool_decide P=_|-_=>rewrite Q in A end
|let Q:=fresh "Q" in destruct(bool_decide P)eqn:Q in A];cbn[negb fst]in A
|context[N.leb ?m ?n]=>let Q:=fresh "Q" in destruct(N.leb m n)eqn:Q in A;cbn[fst]in A
|context[option.OPTION_BIND]=>cbn[option.OPTION_BIND option.OPTION_MAP list.EVERY List.map List.fold_right wordLang.word_op Basics.compose ValWord andb]in A
end.
 
Lemma index_choice_same {F}(s t u v:state 64 F) hi lo x y:
FLOOKUP(locals s)(strlit "hi")=Some hi ->FLOOKUP(locals s)(strlit "lo")=Some lo ->
FLOOKUP(locals t)(strlit "hi")=Some hi ->FLOOKUP(locals t)(strlit "lo")=Some lo ->
evaluate(index_choice,s)=(Some(panSem.Return x),u) ->evaluate(index_choice,t)=(Some(panSem.Return y),v) ->x=y.
Proof.
intros Hs Ls Ht Lt Rs Rt.
cbv [index_choice index_reads index_tail function_body guestFn_precompile_index body]in Rs,Rt.
pose proof(f_equal fst Rs)as A;pose proof(f_equal fst Rt)as B;clear Rs Rt.
destruct hi as[[hi]| | ];[|repeat index_step Hs Ls A;discriminate A ..].
destruct lo as[[lo]| | ].
all:repeat index_step Hs Ls A;try discriminate A.
all:repeat index_step Ht Lt B;try discriminate B.
all:cbv [ValWord]in A,B;try congruence.
Qed.

Lemma index_tail_value {F}(s t u v:state 64 F) addr z x y:
state_frame t=state_frame s ->
has_word s(strlit "addr")addr ->has_word t(strlit "addr")addr ->
FLOOKUP(locals s)(strlit "z")=Some z ->FLOOKUP(locals t)(strlit "z")=Some z ->
evaluate(index_tail,s)=(Some(panSem.Return x),u) ->evaluate(index_tail,t)=(Some(panSem.Return y),v) ->x=y.
Proof.
intros Eq As At Zs Zt Rs Rt.
assert(Me:memory t=memory s)by exact(f_equal (@memory _ _)Eq).
assert(Md:memaddrs t=memaddrs s)by exact(f_equal (@memaddrs _ _)Eq).
assert(Mb:be t=be s)by exact(f_equal (@be _ _)Eq).
unfold has_word in As,At.
cbv [index_tail function_body guestFn_precompile_index body]in Rs,Rt.
 
assert(ByteSame:forall c (s1 t1:state 64 F),state_frame s1=state_frame s ->state_frame t1=state_frame s ->
FLOOKUP(locals s1)(strlit "addr")=Some(ValWord addr) ->FLOOKUP(locals t1)(strlit "addr")=Some(ValWord addr) ->
eval t1(LoadByte(Op asm.Add[Var Local(strlit "addr");panLang.Const c]))=eval s1(LoadByte(Op asm.Add[Var Local(strlit "addr");panLang.Const c]))).
{ intros c s1 t1 E1 E2 L1 L2;cbn[eval extra.OPT_MMAP];rewrite L1,L2.
rewrite (eq_trans(f_equal (@memory _ _)E2)(eq_sym(f_equal (@memory _ _)E1)):memory t1=memory s1),
(eq_trans(f_equal (@memaddrs _ _)E2)(eq_sym(f_equal (@memaddrs _ _)E1)):memaddrs t1=memaddrs s1),
(eq_trans(f_equal (@be _ _)E2)(eq_sym(f_equal (@be _ _)E1)):be t1=be s1);reflexivity. }
destruct(index_first_guard s u x Rs)as[(Z0 & ->)|(Nz & Rs1)].
{ destruct(index_first_guard t v y Rt)as[(_ & ->)|(Nz & _)];[reflexivity|].
exfalso;apply Nz;rewrite Zt,<-Zs;exact Z0. }
destruct(index_first_guard t v y Rt)as[(Z0 & _)|(_ & Rt1)].
{ exfalso;apply Nz;rewrite Zs,<-Zt;exact Z0. }
destruct(returned_decl _ _ _ _ _ _ _ Rs1)as(hi & us & Hs & Rs2 & _).
destruct(returned_decl _ _ _ _ _ _ _ Rt1)as(hi' & ut & Ht & Rt2 & _).
rewrite(ByteSame _ s t eq_refl Eq As At),Hs in Ht;injection Ht as <-.
destruct(returned_decl _ _ _ _ _ _ _ Rs2)as(lo & ws & Ls & Rs3 & _).
destruct(returned_decl _ _ _ _ _ _ _ Rt2)as(lo' & wt & Lt & Rt3 & _).
rewrite(ByteSame _ (set_var(strlit "hi")hi s)(set_var(strlit "hi")hi t)eq_refl Eq
ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact As)
ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact At)),Ls in Lt;injection Lt as <-.
refine(index_choice_same _ _ _ _ hi lo x y _ _ _ _ Rs3 Rt3);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

 
Theorem frame_start_done {F} (s t:state 64 F) ret:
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
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;split;[assumption|split;[reflexivity|cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]|auto]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.

 
Lemma zero_index_miss {F}(s en u:state 64 F) addr:
state_frame en=state_frame s ->has_word en(strlit "addr")addr ->
evaluate(function_body guestFn_precompile_index,en)=(Some(panSem.Return(ValWord(n2w 0))),u) ->installed_index_miss s addr.
Proof.
intros Eq A Run entry last rv Eq1 A1 Run1.
pose proof(eq_trans Eq1(eq_sym Eq):state_frame entry=state_frame en)as Same.
destruct(scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ _ eq_refl)) Run)
as(args & pc & ls & sh & ret & w & fin & Args & Look & Call & Tail & _).
destruct(scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ _ eq_refl)) Run1)
as(args1 & pc1 & ls1 & sh1 & ret1 & w1 & fin1 & Args1 & Look1 & Call1 & Tail1 & _).
unfold has_word in A,A1.
cbn[extra.OPT_MMAP eval]in Args,Args1;rewrite A in Args;rewrite A1 in Args1.
cbn in Args,Args1;injection Args as <-;injection Args1 as <-.
assert(Ce:code entry=code en)by exact(f_equal (@code _ _)Same).
rewrite Ce,Look in Look1;injection Look1 as <- <- <-.
destruct(same_run_value pc _ _ _ _ _ _ (same_frame_entry en entry ls Same)Call Call1)as(<- & Post & _).
change(evaluate(index_tail,set_var(strlit "z")ret(set_locals(locals en)w))=(Some(panSem.Return(ValWord(n2w 0))),fin))in Tail.
change(evaluate(index_tail,set_var(strlit "z")ret(set_locals(locals entry)w1))=(Some(panSem.Return rv),fin1))in Tail1.
symmetry;refine(index_tail_value _ _ _ _ addr ret _ _ _ _ _ _ _ Tail Tail1).
- exact(eq_sym Post).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A1.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

 
Lemma lookup_zero_miss {F}(s t:state 64 F) addr r:
mapped s ->has_word s(strlit "ca")addr ->evaluate(lookup_branch,s)=(r,t) ->
r=None \/r=Some(panSem.Return(ValWord(n2w 0))) ->installed_index_miss s addr.
Proof.
intros M Ca E Ok;unfold has_word in Ca.
destruct(scoped_call _ _ _ _ _ _ _ _ (match Ok with or_introl A=>or_introl A|or_intror B=>or_intror(ex_intro _ _ B)end) E)
as(args & pc & ls & sh & ret & w & fin & Args & Look & Call & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ca in Args;cbn in Args;injection Args as <-.
pose proof Look as Body;unfold lookup_code in Look;rewrite(proj1 M),index_declaration in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(evaluate(selected_index,set_var(strlit "pi")ret(set_locals(locals s)w))=(r,fin))in Tail.
change(evaluate(If(Cmp NotEqual(Var Local(strlit "pi"))(panLang.Const(n2w 0)))(Seq disabled_arm(panLang.Return(panLang.Const(n2w 1))))panLang.Skip,
set_var(strlit "pi")ret(set_locals(locals s)w))=(r,fin))in Tail.
assert(Pi:FLOOKUP(locals(set_var(strlit "pi")ret(set_locals(locals s)w)))(strlit "pi")=Some ret)
by(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=set_var(strlit "pi")ret(set_locals(locals s)w))in *.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Pi in Tail.
destruct ret as[[pi]| | ];try solve[injection Tail as <- _;destruct Ok as[Bad|Bad];discriminate Bad].
cbn[word_cmp ValWord]in Tail.
destruct(classical_dec(pi=n2w 0))as[->|Nz].
- refine(zero_index_miss s _ w addr _ _ Call);[reflexivity|].
exact eq_refl.
- exfalso.
assert(T:bool_decide(pi=n2w 0)=false)by(destruct(bool_decide(pi=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
rewrite T in Tail;change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in Tail;cbn iota in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(disabled_arm,next))as[[o|]q]eqn:Arm in Tail.
+ injection Tail as <- _;destruct Ok as[Bad|Bad];[discriminate Bad|injection Bad as ->].
exact(falls_through_sound disabled_arm eq_refl _ _ _ Arm).
+ rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;injection Tail as <- _;destruct Ok as[Bad|Bad];discriminate Bad.
Qed.

Lemma dispatch_zero_miss {F}(s t:state 64 F) msg addr:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
evaluate(prologue_dispatch,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->addr=n2w 0 \/installed_index_miss s addr.
Proof.
intros M Msg Ca E;destruct(classical_dec(addr=n2w 0))as[->|Nz];[now left|right].
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg)as Addr.
rewrite evaluate_eqn in E;cbn[prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;discriminate E. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry))as[o u]eqn:P in E.
change(installed_index_miss entry addr).
refine(lookup_zero_miss entry u addr o M eq_refl P _).
destruct o as[o|];[right|now left].
pose proof(f_equal fst E)as Q;cbn[fst]in Q;exact Q.
Qed.

 
Theorem open_start_quiet {F}(x y:state 64 F) child msg:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->
gas_cell x child 112=panSem.Word msg ->gas_cell x msg 136=panSem.Word(n2w 0) ->
evaluate(start_call,x)=(None,y) ->~done_word y ->quiet_system_message x child.
Proof.
intros Mx Ev Link Zero Call Open.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
assert(OpenZ:~done_word z)by(intro Dz;apply Open;exact(done_word_frame z y(f_equal (@memory_globals _)(f_equal state_frame Ey))Dz)).
destruct(frame_start_done _ _ _ (proj1 Mx:code(set_locals ls(dec_clock x))=guest_table) Body)
as(en & w & before & last & Same & Ce & Path & Tail & End).
destruct(startup_tail_choice _ _ _ Tail)as[Dl|(Done0 & Ml)].
{ exfalso;apply OpenZ;exact(done_word_frame last z End Dl). }
assert(OpenB:~done_word before)by(intro Db;apply OpenZ;exact(done_word_frame before z(eq_trans End Ml)Db)).
destruct Path as[(v & Pro & Mb & Dv)|(exn & handler & _ & Err & _ & Ch & Catch)].
2:{ exfalso;apply OpenB.
destruct(caught_handler_body handler before exn Ch Err Catch)as(err & l & u & rv & _ & _ & Hand & Res).
exact(done_word_frame u before(f_equal (@memory_globals F)Res)(stopped_has_done_word u(exception_marks_done _ _ _ Hand))). }
unfold has_word in Done0;rewrite Dv in Done0;injection Done0 as ->.
assert(Se:state_frame en=state_frame x)by exact Same.
assert(Me:memory en=memory x)by exact(f_equal (@memory _ _)Se).
assert(Ge:globals en=globals x)by exact(f_equal (@globals _ _)Se).
assert(V:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(rewrite Ge;exact Ev).
assert(P:gas_cell en child 112=panSem.Word msg)by(unfold gas_cell;rewrite Me;exact Link).
destruct(prologue_domains en w child msg _ V P Pro ltac:(discriminate))as(D & A).
assert(T:gas_cell en msg 136=panSem.Word(n2w 0))by(unfold gas_cell;rewrite Me;exact Zero).
destruct(ordinary_prologue_dispatch en w child msg _ V D P A T Pro)as(q & Dispatch & _).
destruct(gas_cell x msg 104)as[addr]eqn:Ca.
exists msg,addr;split;[exact Link|split;[exact Zero|split;[exact Ca|]]].
assert(Map:mapped(prologue_entry en msg))by(change(mapped(state_frame en));rewrite Se;exact Mx).
assert(Z:gas_cell(prologue_entry en msg)msg 104=panSem.Word addr)by(change(memory en(msg+n2w 104)%w=panSem.Word addr);rewrite Me;exact Ca).
destruct(dispatch_zero_miss _ _ msg addr Map eq_refl Z Dispatch)as[->|Miss];[now left|right;left].
intros e l rv Fe Ae Re;exact(Miss e l rv(eq_trans Fe(eq_sym Se))Ae Re).
Qed.
End Qbfu.

Module QRi.
Import Qcw QfE Qah Qca QbM Qbb Qmn QbS Q80 Qbz QbHG Q4c Qb6h.
Import QrE Qj1 Qlg QaHo QaWq QbiA QkC Q5W QaX0 Qco Qcfm QbYM Qcfo.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 QG Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH Qbc Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp.
Import QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qay Qgs Qgp Qgq Qfr QaA Qej.
Import Qgt Qgj Qc0 Qf0 QcW.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC.
Import Qgy Qb3.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import Qq4 QqR Qsq Qb7.
Import QZA QZu QfF Qtb.
Import QZ6 QL6 QGP QKn QLA QvX QcZ.
Import Qk0 QFG Q9U Q2M Qso QmM QuQ.
Import QaaX Q07 QeO Qet Qpb QIE.
Import Qsd QZp QAf Qh7 Qd2 QGO Qfa Qbz.
Import QQn.
Import Qaau QiQ QtW Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW QaK.
Import Q68.
Import Qajo Qaj8 QgD Qcq.
Import Q8j Qaa9 Qab3 QdP QO2 Qd7.
Import QajJ.
Import QaiP.
Import Qaav.
Import Qalk.
Import QHh Qct.
Import QajK Qnc.
Import Qaj9.
Import Qaq QRZ.
Import Qaez.

Import QFa Q3k.

Import Qmn Qajd QSI Qcn Qjr Q2K QfA QVs.
Import QakO.
Import QsR Qajt Qld QbM QbS.
Import QakV QCs.
Import QakW Qkp.
Import Qaei.
Import extra.
Import option.
Import QaF QaN QgH QmY Qcy.
Import QaG QbK Qbo.
Import Q8k Qco Qbn Q42 QSA QbX QdK Qas Qh5 Qey QpB.
Import QoF.
Import Q0N Q7m Qac9.
Import Qaes Qxr Qcg.
Import Qaej.
Import Qa7 QaI QgT QhJ Q9l QaC.
Import asm.
Import list.
Import alist.
Import Qdo Qc8 QdM Qvp Qjt Qee Qlt QfD Qs2 Qff Qsf QVi.
Import QaaZ Qeh.
Import Qb2 Qd4 Qh6 Qhw Qtk Q15.
Import Q6R Qaek Q1w.

Import Q5W.
Import Qahc.
Import Qr0 Qrw.
Import Qakq.
Import Q1C.
Import QbY QeV.
Import Qcl.
Import QgN QeW.
Import QkT.
Import QaM QbD Qa8 Qfi QgQ Qls Qm5 Qa9 Qnf.
Import Qlc Qdk Qh0 Qdf.
Import QcD Qk7 Qja QeY.
Import Qn9.
Import Qeg.
Import QajY.
Import Qajl Qoi Qga.
Import QOg.

Import Qos Qdg QeP.
Import Q7K.

Import QaB QbQ QaU QfP Qci QgX.
Import QnO.
Import Qkr Qio.
Import Qgg QTh.
Import QTp Qce.
Import Qeo Qeu.
Import QwP Qcu.
Import QadF.
Import Qvi QVj Qwo QSN Qjl QyM Qex.
Import Qhe.
Import QbE Qi7 QdR.
Import Qako.
Import Qfv.
Import Qbs Qp4.
Import Q1S Q9j.

Import QvM.
Import Q6S.
Import Qqp.
Import Qfn QHz.
Import QPV QdD Qgw.
Import QoU.
Import Qve Qnv.
Import Qahy QajX QsL.
Import Qalf QajG QOO QO3.
Import QNf QX6.
Import Qpo.
Import Qc5 Q8h.

Import Qafr.
Import QAM QUV.
Import QER Qaef.
Import QhW.
Import QaiL Qou.
Import QakX QJr Qajn Qall Qalm Qaln QFS.
Import QsX QhR.
Import Qsi QrM Qnl QkX.
Import QJx Qcc QhX Qhc.
Import QKm.
Import Qaak Q2K QZ QaI QaC Qaj QaX0 QbtP QgK QSI QXQ.
Import Q78.
Import Qafb.
Import QEB QaZ Qnk.
Import QIX QahR Qahx.
Import Qf3 QGH QfH.
Import Qot.
Import ffi.
Import QiO.
Import QAr Qaeq.
Import QajI.
Import Q9S QcB QKs Qaa7.
Import Qe8.
Import Qacu.
Import QabI.
Import QadW.
Import Qtn QqC.
Import QahS Q4s.
Import Qajb Qaey QIT.
Import Qw8 QaaI QlB Qagy.
Import Qid QjE.
Import Qajm.
Import QakN QWl.
Import Qale.
Import QXL.
Import QeU Qk5 QgW QbP QdT QbW.

Import Qho QjL Qiw Qip.
Import Qkx Qhm Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE.
Import Qg8 QeC.
Import Qkh.
Import Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 QdV Qll QjI Qji.
Import Ql6 QlZ.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QjY Qmj.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qij QbT Qis Qkt.
Import Qjh Qjs.
Import QhN QcC Qcv.
Import Qe6 QgY.
Import Qm8 Ql0 QnN.
Import QrF QhO Qf2 QuY Qn8.
Import QmT.
Import QqV QrX.

Import Qj6 Qc2 Qes.
Import QEQ Qzq QiV QpG.
Import QGj QDj Qv5.
Import QFV QFp Qko.
Import QGa.

Import QiX.
Import Qwa.
Import QXZ.
Import QfS Qdj.
Import Qjd.

Import QjF Qj7 Qj8 QhE Qe9 QcF QcV.
Import QjG Qg9 Qie.
Import Qft.
Import Qg5 QeQ.
Import Qj9 Qg4.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei.
Import QcT Qdt.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb.


Import Qnm.
Import QAe.
Import QE6.
Import Qiq Qe4 Qfk Qic.
Import QajZ QakL.
Import QakM.

Import QaO QLB QFD.
Import words alignment.
Import SourceSemantics Parameters.
Import Qaw QkM QmB QhU Qas QY QHG QGP QbX QbH Qax Qbg QaE QI5 QCx Qc9 Qkf QanT Qew QanH QL6 Qam Qar QkW Qaz QKn QLA Qbk QbV Qxr Qdo.
Import Qcx.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdc.
Import Qac.
Import Qcb.
Import QaS.
Import Qbd.
Import QbN.
Import Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7.
Import QfF Qtb.
Import QvX QcZ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import Qbp QU.
Import Qa0.

Import Qbq.
Import QiX Qaz.
Import QcZ.
Import Qhp QcB.
Import QbN Qcb QaY Qwa QqR.
Import Qb7.
Import QfF.
Import QoA.
Import Qbx.
Import QlX.
Import Qys Qhy.
Import QaO QLB QanU QakE.
Import Qaba Q1I QalJ QaoD.
Import Qaw QkF QkM QhU QxF QY QiQ Qsd Qbg QAE QaD QQ QaR Qd2 Qet Qk0 Qab Qbz Qh7 Qfa QJ Qac Qag QW2 Q4B Qco QeO Qaa QN Qad Qbk Qdo.
Import Base.
Import Qav Q4B QarW QhK.
Import QkM Qb6 QxF Qas Qjr QY QiQ Qap Qbg QAE QaL Qvi Qa6 QRZ Qet Qk0 Qaf Qc9 QeO Qar Qaz Qbs Qae.
Import QU QaC Qaj QaI QaN QaF QgK QtW Qca Qbz QaY QW2 Qbk QgN Qd2 Qsd Qh7 QgT QSI QasC Qasi Qasj Qatf.
Import Qaw QkF QhU QT QZ QbM QaK Qak Qmn QbS QVs QQ QaR QuC Qab Qai QasA QfA QXO QJ Qac QapS Qco Qapx Qcn Qaa QN QG Qjt Qad Qdo.
Import HostMemory.
Import pan_commonProps.
Import QkF QhU QEf Q2B Qas QY Qdl QaK QaE Qa6 QdF Qai QfA Qkf QpP Qas2 Qco QeB Q4c Qam Qar Qdo.
Import Qbx QQ QgN Qey Qas1 QasD.
Import Qac QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Import QU9 Qaua QO9.
Import Qaak Q2K QZ QaI QaC Qaj QbtP QgK QSI QXQ QLB.
Import Qb0 Qc5 Q78 Qaq QaX0 Qer Qct Qdp Q8Q QaDk Q7K Qgn QHh QbqW QbbN QaVv Q80 Qb6j QcfB Qb6v QcfE.
Import QpV Qbfu.
Import panSem.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Definition system_entry_ready (start sys:state 64 HostMemory.HostMemory):=
exists bo arr pl rows n bs cell,prior_withdrawal_catalog sys bo arr pl rows n bs cell /\entry_cache start sys bs arr /\
w2n bs+80<=w2n(block_key_address bs) /\w2n cell+8<=w2n bs /\
(forall b pl0,reached QG.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl0 ->pl0=pl).

 
Theorem driver_startup_clock_exact {F}(start en:state 64 F):code start=guest_table ->
reached QG.entry_call start driver_body en ->
exists x y,reached QG.entry_call start process_launch_tail x /\evaluate(start_call,x)=(None,y) /\
state_frame en=state_frame y /\clock en<=clock x /\clock en<=clock y.
Proof.
intros Code R;destruct driver_origins_checked as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P QG.entry_call start en driver_body Code eq_refl eq_refl R eq_refl) as(p & u & At & Edge & [Bad|(f & args & ls & rt & N & Call & Enter & ->)]);[discriminate Bad|].
unfold driver_named in N;apply bool_decide_spec in N;subst f.
assert(I:invokes_driver p=true).
{ destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> _];reflexivity. }
destruct(reached_incoming _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I) as(q & v & Prev & Link & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
apply driver_tail_exact in T;subst q.
assert(S:u=v).
{ unfold driver_tail in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(reached_incoming _ _ _ D2 P2 QG.entry_call start v driver_tail Code eq_refl eq_refl Prev eq_refl) as(q & x & Init & Before & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
apply start_tail_exact in T;subst q;unfold process_launch_tail in Before;inversion Before;subst.
exists x,v;split;[exact Init|split;[assumption|split;[reflexivity|]]].
match goal with E:evaluate(start_call,x)=(None,v) |- _=>pose proof(evaluate_clock _ _ _ _ E) end.
change(clock v-1<=clock x /\clock v-1<=clock v);lia.
Qed.

Theorem driver_startup_clock {F}(start en:state 64 F):code start=guest_table ->
reached QG.entry_call start driver_body en ->
exists x y,reached QG.entry_call start process_launch_tail x /\evaluate(start_call,x)=(None,y) /\
state_frame en=state_frame y /\clock en<=clock x.
Proof.
intros Code R;destruct(driver_startup_clock_exact start en Code R)as(x & y & A & B & E & T & _).
exists x,y;exact(conj A(conj B(conj E T))).
Qed.

 
Definition system_head_scan (p head:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell msg fence first area:=
exists dir floor packet stop,
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n(block_key_address bs)+64<=w2n arr+128 /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
message_tables_owning head bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
withdrawal_catalog_within head bs pl rows n bo arr tx log buf cell dir floor(bounded_reads area tx) /\txh_keep p head tx.

Lemma unbounded_read_seed (s:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->history_read_seed s(bounded_reads(fun _ _=>True)).
Proof.
intros Cat hp dir Ptr Name;destruct(heap_read_seed s bo arr pl rows n bs cell Cat hp dir Ptr Name)as(h & ps & rs & zs & D & Read & Idx & Lists).
assert(Ext:forall p k,heap_reads hp p k ->bounded_reads(fun _ _=>True)hp p k)by(intros b k H;split;[exact H|exact Logic.I]).
exists h,ps,rs,zs;refine(conj D(conj _ (conj _ _))).
- intros b k J;exact(Ext b k(Read b k J)).
- intros ix N R b k J;exact(Ext b k(Idx ix N R b k J)).
- intros ad J k;exact(resident_list_enlarge s _ _ ad _ _ Ext (Lists ad J k)).
Qed.

 
 
Definition system_head_fields (start sys head:state 64 HostMemory.HostMemory) child msg bs:=
driver_stack_placed head /\active_child head child /\gas_cell head child 112=Word msg /\gas_cell head child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell head msg 32=Word ptr) /\child_message_links head child msg /\
(linked_block_index sys bs ->
(exists b pl0,reached QG.entry_call start beacon_call_site b /\has_word b(strlit "pl")pl0) ->caller_table_links head).
Definition system_head_layout (start sys p head:state 64 HostMemory.HostMemory) child msg:=
exists bo arr pl rows n bs cell tx log buf fence first world item te tab ak,
let owns:=cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
prior_withdrawal_catalog sys bo arr pl rows n bs cell /\
(forall b pl0,reached QG.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl0 ->pl0=pl) /\
storage_key_order bs tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
sys_child_facts p msg bs te tab ak /\opened_child_layout p child /\gas_cell p child 112=Word msg /\
child_message_links p child msg /\
witness_cache_after_workspaces start world /\live_cache sys world item /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\cache_record_gaps bs tx msg item /\
message_tables_owning head bs tx msg fence first owns /\witness_storage_cache head tx world item /\cache_placed head world bs /\
message_warm_order head msg /\
(forall area,history_read_seed sys(bounded_reads area) ->system_head_scan p head bs pl rows n bo arr tx log buf cell msg fence first area) /\
system_head_fields start sys head child msg bs /\
exists address,launch_rollback_seed head tx log address /\
(root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail)).

 
Theorem system_head_prefix_exact input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->lower<=clock head ->
exists x y p child msg,reached QG.entry_call start process_launch_tail x /\evaluate(start_call,x)=(None,y) /\
state_frame head=state_frame y /\reached QG.entry_call start process_child_tail p /\lower<=clock x /\lower<=clock y /\
(created_launch start x p msg \/
ordinary_launch start x p msg \/
(exists sys sc,reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route sc /\has_word sc(strlit "m")msg /\
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail p /\lower<=clock sys /\
(system_entry_ready start sys ->~done_word head ->active_child x child /\quiet_system_message x child /\
system_head_layout start sys p head child msg))).
Proof.
intros D start U P At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(driver_startup_clock_exact start head(proj1 M)At)as(x & y & Rx & Run & Eq & Tx & Ty).
destruct(prefix_cache_open_exact input ctxt s0 k x lower D U P Rx)
as(p & s & o & child & t & msg & Rp & Prep & Txs & (z & Store & Same & (snap & Snap)) & Ro & Msg & Ep & Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
exists x,y,p,child,msg;split;[exact Rx|split;[exact Run|split;[exact Eq|split;[exact Rp|split;[lia|split;[lia|]]]]]].
destruct Cases as[C|[I|(sc & Rc & Mc & Tpc & ScP & Lay)]];[now left|now(right;left)|right;right].
destruct(initialized_system_three_rows input ctxt s0 k sc lower D Rc ltac:(lia) U P)as(sys & ready & Rs & Rr & Fr & _).
pose proof(reached_trans _ _ _ _ _ _ Rr(route_reaches _ _ _ _ _ Fr))as Rsc.
pose proof(reached_trans _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(path_clock_bound _ _ _ _ Child)as Tps.
exists sys,sc;split;[exact Rs|split;[exact Rsc|split;[exact Mc|split;[exact Child|split;[lia|]]]]].
intros(bo & arr & pl & rows & n & bs & cell & Cat & Cache & Lo & CellFit & Paid)Open.
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia) Tt bs pl rows n bo arr cell Cat Cache Lo)
as(fence & first & te & tab & ak & Facts & TabLow & TabGap & Layout & _ & Link & Handle & Links & tx & log & buf & EndTx & J & KB &
world & item & Work & Origin & Cached & Pl & Gap & Group & Gaps & Prefix & KeepP & To24 & Packet & FirstEq & TsSc & Rollback & LinksOpen).
pose proof(proj1(proj1 Cat))as Bs.
pose proof(proj1 Work)as Low.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab0 & _ & _ & _ & _ & Eq0 & End & _).
unfold gas_cell in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n sponge_frontier)_ ltac:(vm_compute;discriminate) Low).
destruct(prepared_launch_cache input ctxt s0 k sys p s z x snap lower child bs pl rows n bo arr tx log buf msg te fence first world item (n2w 0)
D Rs Child U P Prep ltac:(lia) Store Same Snap Rx Layout Link (proj1 Facts)
(proj2(proj2(proj2(proj2(proj2 Facts))))) Handle Group (conj Lo EndTx) ltac:(lia) Bs Work Cached Pl
(fun b len Seg=>proj1(Gap b len Seg))
(Prefix (n2w 0) ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)))as(Own & Cx & Px).
assert(U1:unpaired_releases_from QG.entry_call start(lower+1))
by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P1:saved_pair_words QG.entry_call start(lower+1))
by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(ActiveQuiet:active_child x child /\quiet_system_message x child).
{ destruct(system_output_ancestor start sys (function_body guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
destruct(prefix_system_wrapper_target input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg
D Out To U P Rsc ltac:(lia) Mc Cat CellFit)as(target & Name & TLow & THigh & Field & Word).
destruct(prefix_system_startup_fields_lt input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first
D Rs Child U P ltac:(lia) Layout Link (proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts))))) Group (conj Lo EndTx) ltac:(lia) Handle Prep)
as(Ks & Flag & Choice & Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec & Ev & rec & Cur & RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(preparation_record_bounds input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1 & Cur1 & Bottom & Top).
rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(normal_preparation_keys p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(normal_preparation_keys p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(gas_addr(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply gas_address_eval;rewrite Gz;exact Key).
destruct(stored_word _ _ _ _ _ _ Ea (Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap)) Store)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gs).
pose proof Rec as(_ & RTop & _);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in *.
split;[unfold active_child;rewrite Gs,Gz;exact KeyEv|].
apply(open_start_quiet x y child msg(path_mapped _ _ _ _ M Rx)).
- rewrite Gs,Gz;exact KeyEv.
- transitivity(gas_cell s child 112);[|exact Ks].
unfold gas_cell;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(gas_cell s msg 136);[|exact Flag].
unfold gas_cell;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- exact Run.
- intro Dy;apply Open;refine(done_word_frame y head _ Dy);change(memory_globals(state_frame head)=memory_globals y);rewrite Eq;reflexivity. }
destruct ActiveQuiet as(Active & Quiet);split;[exact Active|split;[exact Quiet|]].
destruct(quiet_head_storage input ctxt s0 k lower x y head child bs pl rows n bo arr tx log buf msg fence first world item
D U1 P1 Rx ltac:(lia) Active Own Quiet Px Cx Run Eq Base (conj Lo EndTx) Gaps
(fun b len Seg=>proj1(proj2(Gap b len Seg))))as(Gh & Ch & Ph & Storage).
pose proof Group as(hpG & ? & ? & ? & HpG & _ & MaxG & BTG & TFG & FMG & MFG & FHG & _).
change(w2n hpG<=scratchStart)in MaxG.
pose proof(started_head_low input ctxt s0 k lower x y head child D U1 P1 Rx ltac:(lia)Active Quiet Run Eq)as HeadLow.
assert(StoreLow:forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
{ assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(preparation_record_bounds input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec & Cur & Bottom & Top).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(normal_preparation_keys p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(gas_addr(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply gas_address_eval;rewrite Gz;exact Key).
destruct(stored_word _ _ _ _ _ _ Ea (Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap)) Store)as(_ & _ & Keep).
intros a L;rewrite Keep,Mz;[reflexivity|intro Bad;subst a;rewrite frame_slot_offset in L by lia;lia]. }
assert(WarmHead:message_warm_order head msg).
{ pose proof Facts as(Env & (_ & S152) & (_ & S160) & E1 & E2 & Inputs).
destruct(aa_truncate_at p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab Group S152 E1)as(h1 & a1 & H1 & Ta & A1 & Small).
destruct(ak_truncate_at p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ak Group S160 E2)as(h2 & a2 & H2 & Tz & A2).
destruct(prep_prefix_access_tables_lt 152(or_introl eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first h1 a1
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle Ta ltac:(rewrite A1;exact S152) H1 (fun _=>Small) Prep)
as(_ & _ & _ & _ & _ & _ & _ & Keep1 & _).
destruct(prep_prefix_access_tables_lt 160(or_intror eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first h2 a2
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle Tz ltac:(rewrite A2;exact S160) H2 ltac:(intros F;discriminate F) Prep)
as(_ & _ & _ & _ & _ & _ & _ & Keep2 & _).
rewrite A1 in Keep1;rewrite A2 in Keep2.
assert(Cell:forall i,i<=168 ->memory head(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Fit;assert(B:w2n(msg+n2w i)%w+8<=scratchStart)
by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in MaxG;lia);lia).
rewrite HeadLow,StoreLow by exact B;reflexivity. }
unfold message_warm_order,load_table;rewrite !Cell by lia;unfold gas_cell in Keep1,Keep2;rewrite Keep1,Keep2.
exact(conj TabLow TabGap). }
assert(ScanHead:forall area,history_read_seed sys(bounded_reads area) ->system_head_scan p head bs pl rows n bo arr tx log buf cell msg fence first area).
{ intros area Seed;subst first.
destruct(system_output_ancestor start sys (function_body guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
destruct(prefix_reads_wrapper input ctxt s0 k out sys sc lower bs pl rows n bo arr cell(bounded_reads area)Seed
D Out To U P Rsc ltac:(lia) Cat CellFit)
as(tx1 & log1 & buf1 & dir & floor & J1 & KB1 & Front & _ & ArrFloor & ArrBuf & _ & BufFit & KeyEarly & (? & ? & ? & _ & _ & _ & _ & _ & _ & Ts1 & _) & Scan).
rewrite J in J1;injection J1 as <-;rewrite KB in KB1;injection KB1 as <-;rewrite TsSc in Ts1;injection Ts1 as <-.
destruct(Packet dir floor(bounded_reads area tx)Scan)as(packet & stop & PLow & PSpan & Gp & Sp).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab b len ->owns b len)by(intros b len O;now left).
destruct(prepared_launch_reads input ctxt s0 k out sys p s z x snap lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence tab area owns
D Out To Child U P Prep ltac:(lia) Store Same Snap Rx Layout Link (proj1 Facts)
(proj2(proj2(proj2(proj2(proj2 Facts))))) Handle (proj1(proj2 Facts)) (conj Lo EndTx) ltac:(lia) Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gp Sp)as(Gx & Sx & Tx0).
destruct(started_head_reads input ctxt s0 k lower x y head child bs pl rows n bo arr tx log buf cell dir floor msg fence tab(bounded_reads area tx)owns
D U1 P1 Rx ltac:(lia) Active Quiet Run Eq Cover Gx Sx)as(Gy & Sy & _).
exists dir,floor,packet,stop;split;[exact ArrFloor|split;[exact ArrBuf|split;[exact BufFit|split;[exact KeyEarly|split;[exact PLow|split;[exact PSpan|]]]]]].
split;[exact Gy|split;[exact Sy|]].
intros a Ha;rewrite <-(Tx0 a Ha);apply HeadLow.
destruct Ha as[In|Hd].
- destruct In as(_ & In);lia.
- exact(proj1(header_msg_layout p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab owns a Cover Gp Hd)). }
assert(SeedHead:exists address,launch_rollback_seed head tx log address).
{ destruct(system_output_ancestor start sys (function_body guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
destruct(prefix_rollback_wrapper input ctxt s0 k out sys sc lower bs pl rows n bo arr cell D Out To U P Rsc ltac:(lia) Cat CellFit)
as(tx1 & log1 & address & J1 & Ts1 & Old).
rewrite J in J1;injection J1 as <-;rewrite TsSc in Ts1;injection Ts1 as <-.
pose proof(Rollback address Old)as Fields0;pose proof Fields0 as(_ & _ & Z0 & J0 & C0 & _).
destruct(ScanHead _ (unbounded_read_seed sys bo arr pl rows n bs cell Cat))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TxKeep).
exists address.
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
refine(seed_from_after p p head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ address (fun _ _ O=>O) Group
(message_group_block_rows p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ (fun _ _ O=>O) Group)
Fields0 (fun _ _=>eq_refl) TxKeep _ _).
- rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2 Mp);reflexivity.
- pose proof(path_mapped _ _ _ _ M Rx)as Mx.
destruct(initialized_launch_record input ctxt s0 k lower x child D U1 P1 Rx ltac:(lia)Active)as(rec & Fr1 & Cur & Floor & Bound).
assert(Empty:empty_word x)by exact(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty")D Rx ltac:(cbn;auto)).
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Mx);apply(scalar_frame_access x child _ Mx Fr1);[lia|reflexivity|lia|reflexivity]).
assert(GlX:globals x=globals s)by(destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gs);rewrite Gs;exact(f_equal snd Same)).
assert(Key:forall key,start_key_check key=true ->FLOOKUP(globals head)key=FLOOKUP(globals s)key).
{ intros key Ok;change(FLOOKUP(globals(state_frame head))key=FLOOKUP(globals s)key);rewrite Eq,<-GlX.
exact(launch_start_key x y child rec key Mx Active Cur Floor Bound Cells Empty Quiet Ok Run). }
destruct journal_globals_fixed as((_ & Fj) & (_ & Fc)).
split;[|split].
+ rewrite Key by(vm_compute;reflexivity);rewrite(preparation_keeps_count p s child msg te Mp Layout Link (proj1 Facts) Prep);exact Z0.
+ rewrite Key by(vm_compute;reflexivity).
rewrite(run_keeps_key _ _ Fj (_,p)(proj1 Mp)(eq_refl:keeps_key(strlit "journal")after_init_name preparation=true) _ _ Prep);exact J0.
+ rewrite Key by(vm_compute;reflexivity).
rewrite(run_keeps_key _ _ Fc (_,p)(proj1 Mp)(eq_refl:keeps_key(strlit "journal_cap")after_init_name preparation=true) _ _ Prep);exact C0. }
assert(Fields:system_head_fields start sys head child msg bs).
{ pose proof Facts as(Env & (_ & S152) & (_ & S160) & E1 & E2 & Inputs).
pose proof Layout as(Fr1 & _ & rec & Cur & Top).
pose proof(path_mapped _ _ _ _ M Rp)as Mp;pose proof(path_mapped _ _ _ _ M Rx)as Mx;pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(preparation_record_bounds input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1 & Cur1 & Bottom & RecFit).
rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(normal_preparation_keys p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
assert(GlX:globals x=globals s)by(destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gs);rewrite Gs;exact(f_equal snd Same)).
assert(KeepX:forall addr,addr<>(rec+n2w 24)%w ->memory x addr=memory s addr).
{ pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(gas_addr(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply gas_address_eval;rewrite Gz;exact Key).
destruct(stored_word _ _ _ _ _ _ Ea (Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap)) Store)as(_ & _ & Keep).
intros a L;rewrite Keep,Mz;[reflexivity|exact L]. }
subst first.
destruct(opened_empty_child_rows p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab ak child Group Fr1 Links
S152 S160 E1 E2 TabGap)as(hopen & a & storage & RowsP & La & Lb).
destruct(prefix_child_access_rows_lt input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab hopen a storage
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle RowsP Links La Lb Prep)as(PStack & _).
destruct(initialized_preparation_stack input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))
as(ev0 & rec0 & _ & _ & _ & E0p & _ & _ & PlacedP).
unfold active_child in E0p;rewrite(proj1(proj2 Layout))in E0p;injection E0p as <-.
pose proof(snapshot_placed_stack s x child rec (PStack PlacedP) Fr1 Top GlX KeepX)as PlacedX.
assert(EmptyX:empty_word x)by exact(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty")D Rx ltac:(cbn;auto)).
assert(CurX:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by(rewrite GlX;exact Key).
assert(StackX:startup_stack x child rec)by exact(conj Active(conj CurX(conj EmptyX PlacedX))).
destruct(started_head_fields x y head child rec Mx Fr1 Bottom Top StackX Quiet Run Eq)as(PlacedH & ActiveH & ChildKeep).
destruct(prefix_system_message_words input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle Prep Links)as(HeightS & To32 & LinksS).
destruct(prefix_system_startup_fields_lt input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence tab
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle Prep)as(MsgS & _).
pose proof(proj1(proj2 Fr1))as RTop;change scratchEnd with 2965299200 in RTop.
change scratchStart with 2952790016 in *.
assert(ChildCell:forall i,i=16 \/i=112 \/i=168 \/i=176 ->gas_cell head child i=gas_cell s child i).
{ intros i Slot;rewrite(ChildKeep i Slot);unfold gas_cell;apply KeepX;intro Bad;apply(f_equal w2n)in Bad.
rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(MsgCell:forall i,i<=168 ->gas_cell head msg i=gas_cell s msg i).
{ intros i Fit;assert(B:w2n(msg+n2w i)%w+8<=2952790016)
by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold gas_cell;rewrite HeadLow,StoreLow by exact B;reflexivity. }
split;[exact PlacedH|split;[exact ActiveH|split;[rewrite ChildCell by lia;exact MsgS|split;[rewrite ChildCell by lia;exact HeightS|split]]]].
{ destruct Inputs as(ptr & Low32 & High32 & _ & Field & _);exists ptr;split;[exact Low32|split;[exact High32|]].
rewrite MsgCell,To32 by lia;exact Field. }
split.
{ unfold gas_cell in ChildCell,MsgCell;unfold child_message_links,load_table in LinksS|-*.
rewrite !ChildCell by lia;rewrite !MsgCell by lia;exact LinksS. }
intros Index (b & pl0 & Beacon & Pl0).
destruct(system_output_ancestor start sys (function_body guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
pose proof(LinksOpen(prefix_links_wrapper input ctxt s0 k out sys sc lower bs pl rows n bo arr cell
D Out To U P Rsc ltac:(lia) Cat CellFit Index (ex_intro _ b (ex_intro _ pl0 (conj Beacon Pl0)))))as LinksP.
destruct(prefix_system_wrapper_target input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg
D Out To U P Rsc ltac:(lia) Mc Cat CellFit)as(target & Name & _ & _ & Field & _).
destruct(prefix_reads_wrapper input ctxt s0 k out sys sc lower bs pl rows n bo arr cell(bounded_reads(fun _ _=>True))(unbounded_read_seed sys bo arr pl rows n bs cell Cat)
D Out To U P Rsc ltac:(lia) Cat CellFit)
as(tx1 & log1 & buf1 & dir & floor & J1 & KB1 & Front & _ & ArrFloor & ArrBuf & _ & BufFit & KeyEarly & (? & ? & ? & _ & _ & _ & _ & _ & _ & Ts1 & _) & Scan).
rewrite J in J1;injection J1 as <-;rewrite KB in KB1;injection KB1 as <-;rewrite TsSc in Ts1;injection Ts1 as <-.
destruct(Packet dir floor _ Scan)as(packet & stop & _ & _ & Gp & Sp).
assert(LinksPost:caller_table_links s).
{ refine(prepared_links input ctxt s0 k out sys p s lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence tab(fun _ _=>True)_
D Out To Child U P Prep ltac:(lia) Layout Link Env Inputs Handle (proj1(proj2 Facts)) (conj Lo EndTx) ltac:(lia) Front CellFit BufFit KeyEarly ltac:(lia)
(fun b0 len O=>or_introl O) Gp Sp _ LinksP).
intros ptr Rd;rewrite To24,Field in Rd;injection Rd as <-.
split;[exact(system_target_aligned start sys target M(declaration_base _ _ _ D)Rs Name)|].
destruct(system_payload_witness_geometry input ctxt s0 k b sys process_child_tail p pl0 target lower D Beacon Pl0 Rs Name ltac:(lia) U P Child)
as(nib & Nib & Below & Above & _).
split;[exact Above|intros other Other;rewrite Nib in Other;injection Other as <-;exact Below]. }
destruct(aa_truncate_at p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab tab Group S152 E1)as(h1 & a1 & H1 & Ta & A1 & Small).
destruct(prep_prefix_access_tables_lt 152(or_introl eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab h1 a1
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle Ta ltac:(rewrite A1;exact S152) H1 (fun _=>Small) Prep)as(Gs & _).
pose proof Gs as(hs & ? & ? & ? & Hs & _ & Limit & _);change(w2n hs<=2952790016)in Limit.
assert(CellsF:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Mx);apply(scalar_frame_access x child _ Mx Fr1);[lia|reflexivity|lia|reflexivity]).
destruct(launch_start_low x y child rec Mx Active CurX Bottom Top CellsF EmptyX (or_introl Quiet) Run)as(_ & HeapY & _).
assert(Hh:heap_ptr_at head hs).
{ change(FLOOKUP(globals(state_frame head))(strlit "heap_ptr")=Some(ValWord hs));rewrite Eq.
change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord hs));rewrite HeapY,GlX;exact Hs. }
assert(ByteH:be head=be s).
{ destruct(evaluate_invariants _ _ _ _ Prep)as(_ & _ & Byte & _).
rewrite Byte,(reached_be _ _ _ _ At),(reached_be _ _ _ _ Rp);reflexivity. }
assert(DomH:memaddrs head=memaddrs s)by(rewrite(proj2 Mh),(proj2(mapped_preserved _ _ _ _ Prep Mp));reflexivity).
refine(older_caller_links s head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab _ (fun _ _ O=>O) Gs)
(message_group_block_rows head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab _ (fun _ _ O=>or_introl O) Gh)
hs hs Hs Hh (N.le_refl _) DomH ByteH _ LinksPost).
intros h a0 H0 _ Fit;unfold heap_ptr_at in H0,Hs;rewrite Hs in H0;injection H0 as <-.
rewrite HeadLow,StoreLow by lia;reflexivity. }
destruct SeedHead as(address & SeedHead).
exists bo,arr,pl,rows,n,bs,cell,tx,log,buf,fence,first,world,item,te,tab,ak.
split;[exact Cat|split;[exact Paid|split;[exact(conj Lo EndTx)|split;[exact J|split;[exact KB|split;[exact Facts|split;[exact Layout|split;[exact Link|split;[exact Links|]]]]]]]]].
split;[exact Work|split;[exact Origin|split;[exact Gap|split;[exact Gaps|split;[exact Gh|split;[exact Ch|split;[exact Ph|split;[exact WarmHead|split;[exact ScanHead|split;[exact Fields|exists address;exact(conj SeedHead(Storage address SeedHead))]]]]]]]]]].
Qed.
End QRi.

Module Qc0t.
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
Import alignment.
Import Qcw Qcx Qby Qde Qil QbL Qac QiB QN Qam Qar Qad QbV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Ql2 QKp QJ7 Qdq Qbj Qdo.

Import QlR QDn QIW Qpi QhT QQ QhY.

Import QHl QnH Qtj QkV Qfq.

 
Definition live_zones (zs:list_zones):list_zones:=
fun ad j b n=>zs ad j b n /\16<=n.

Lemma retain_live_zones (s:S) hp dir ps rs zs:
catalog_directory s hp dir ps rs zs ->
catalog_directory s hp dir ps rs (live_zones zs).
Proof.
intros(H & Name & Low & Bounds & Index & [At Rc Cov Sep Pair Fit]).
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l & data & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span &
(p & m & Hd & L & U) & (q & r & Buf & B & E)).
exists l,data,n,cap;do 8(split;[assumption|]);split.
+ exists p,m;split;[split;[exact Hd|lia]|lia].
+ assert(Min:16<=account_list_width k)by(destruct k;cbn;lia).
exists q,r;split;[split;[exact Buf|nia]|lia].
- exact Rc.
- intros ad j b n A [Z _];exact(Cov ad j b n A Z).
- intros ad peer j b n A B [Z _];exact(Sep ad peer j b n A B Z).
- intros ad peer i j A B Diff b n p k [Z _] [W _];exact(Pair ad peer i j A B Diff b n p k Z W).
- intros ad j b n A [Z _];exact(Fit ad j b n A Z).
Qed.

Lemma zone_layout_move (s t:S) dir hp top parts records zones ws item next:
cache_zone_layout s dir ->live_cache s ws item ->live_cache t ws next ->cache_separation_step hp item next ->
catalog_directory s hp dir parts records zones ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n,directory_read_piece s hp dir parts records zones b n ->
forall a,contained_word b n a ->memory t a=memory s a) ->
cache_zone_layout t dir.
Proof.
intros(h & ps & rs & zs & D & Gap) Before After Step Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold heap_ptr_at in P,Q;rewrite Q in P;injection P as <-.
exists top,ps,(necessary_record s hp dir),(live_zones zs);split.
- apply retain_live_zones.
refine(catalog_directory_piece_frame s t hp top dir ps ps _ zs
(minimize_directory s hp dir ps rs zs D) M Dom Byte H G (or_introl eq_refl) Tab _).
intros b n R;exact(Keep b n (necessary_piece s hp dir ps parts records zs zones b n Dir R)).
- intros w q Live c k Seg ad j b n A (Z & Size).
destruct(live_cache_unique t ws next w q After Live)as(-> & ->).
pose proof(A _ _ _ D)as RecordAt.
destruct D as(_ & _ & _ & Bounds & _ & [_ _ Cov _ _ Fit]).
destruct(Cov ad j b n RecordAt Z)as(x & m & R & L & U).
destruct(Bounds x m R)as(Low & _).
refine(Step b n ltac:(lia) Size (Fit ad j b n RecordAt Z) _ c k Seg).
intros u l I;exact(Gap ws item Before u l I ad j b n RecordAt Z).
Qed.
End Qc0t.

Module QMf.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qcx QaDW Qju Qax Qbf QbF Qcv QbR Qcd Qeq Qb1 QbA QaR Qf2 QgR Qan QJ Qbfl QnH QaP QeO Qaa QN.
Import Qab Qd0 Qah Qby QdF Qii QmD Qde Qad Qam QQ Qac Qae QMO Qaf QiB QjV Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QrA Qr1 Qc0t QHl Qik Qbqt.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma history_linked (Live:S->Prop) (s x:S):live_history Live s x ->Qb1.driver_prefix s x.
Proof. intros H;destruct H;[constructor|econstructor 2;eassumption]. Qed.

 
Theorem history_live_zones (Live:S->Prop) head dir ceiling high lo owns:
mapped head ->covered_reads dir lo ceiling owns head ->cache_zone_layout head dir ->
history_read_writes Live head dir ceiling high lo owns ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->high+1<clock x ->
exists w item,live_cache x w item) ->
(forall last,live_history Live head last ->high+1<clock last ->history_relocations head (clock last-1)) ->
forall x,live_history Live head x ->enters_loop frame_guard x=true ->high+1<clock x ->
cache_zone_layout x dir.
Proof.
intros M Cover Seed Writes LiveAt Moves x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(zone_layout_same head (initial_frames head) dir eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Hb:live_history Live head b)by exact(history_next Live head a b P Prefix On Run La Lb).
destruct(LiveAt a P On ltac:(lia))as(ws & item & Cache).
destruct(LiveAt b Hb Again Time)as(w & next & New).
pose proof(history_live_limit Live head dir ceiling high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia) La (Lb Again) Reads)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _) & Keep).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a Prefix))as Ma.
destruct(history_next_heap a b hp (proj1 Ma) H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof Cache as(_ & _ & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock a) (proj1 Ma) eq_refl _ _ Run)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
refine(zone_layout_move a b dir hp top parts records zones ws item next (IH On ltac:(lia)) Cache New _
Dir Ma D B Pt Grow _ (fun p len J=>Keep p len(or_introl J))).
+ destruct(classic(descriptor_change a b ws (table_address item)))as[Change|Same].
* exact(Moves b Hb Time a b Prefix On Run Again ltac:(lia) hp ws item next H Cache New Change).
* pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
intros p len _ _ _ Gap;exact Gap.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (frame_iteration,dec_clock a)(proj1 Ma) _ _ _ Run);
vm_compute;reflexivity.
Qed.
End QMf.

Module QbTj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qaw QkF Qcx QmB QaeW Qc1 QmL Qa68 Qas QY QgU Qah QQ Qkf QnH QpP QN Qam Qar QkW Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Theorem storage_head_epilogue {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
mapped x ->w2n bs+80<=w2n log ->88<=w2n log ->
evaluate(epilogue_call,x)=(None,y) ->epilogue_protected x y ->group_pass x y log ->
preserves_reservations x y bs tx msg fence first ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
receipt_cache_owner y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
exists ws item,live_cache x ws item /\live_cache y ws item.
Proof.
intros M Before Low Run (_ & _ & Dom & Mono) Pass Preserve
((ws & item & Gaps & Placed & Live & Rt) & _ & _ & address & lo & prior & Lower & Rx & Floor & Gap).
pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & BT & _).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof Live as(hp & H & Al & Lim & Base & Cache).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & u & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len,(b=early /\len=span) \/cache_regions ws item b len ->
forall a,contained_word b len a ->memory y a=memory x a).
{ intros b len O.
refine(proj1(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _)).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
pose proof(proj1(inner_segment_span x top r c k Ready Seg))as Above.
pose proof(Floor _ Registered)as Bottom.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+ left;unfold early,span;change(w2n(n2w 88:word 64))with 88;lia.
+ left;lia.
+ destruct(N.le_gt_cases (w2n b+len) lo)as[Small|Large];[left;lia|].
apply(Gap top r P Ready Registered b len c k);[right;split;[exact Large|exists ws,item;auto]|exact Seg]. }
pose proof(Preserve owns Rt)as Next.
assert(New:live_cache y ws item).
{ pose proof Next as(stop & os & fs & wm & Ptr & Align & Bound & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
refine(cache_regions_frame x y hp stop ws item Cache Grow _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run).
+ intros b len a S;exact(Replay b len(or_intror S)a). }
split;[|exists ws,item;auto].
exists ws,item;refine(conj Gaps(conj _(conj New Next))).
exists l,u;split;[exact Min|].
apply(cache_bounded_frame x y ws bs l u (table_address item) Forest Id Earlier).
intros a A B;apply(Replay early span(or_introl(conj eq_refl eq_refl))).
unfold contained_word,span,early;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbTj.

Module QbNU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import lemmas.
Import list.
Import extra.
Import Qcx QmB Qah Qur QI5 QQ QpR Qac Qkf QBT QN QeH Qad.
Import Qc1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma receipt_root_owner {F}(s t last:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->evaluate(root_finish,s)=(None,t) ->state_frame last=state_frame t ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
receipt_cache_owner last bs pl rows n bo arr tx log builder msg fence first /\
preserves_reservations s last bs tx msg fence first /\
exists ws item,live_cache s ws item /\live_cache last ws item.
Proof.
intros M Run E (ws & item & Gap & Placed & Live & Tables).
pose proof(eq_trans(f_equal (@memory 64 F) E)(root_restore_memory s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k table_global_keys \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals 64 F) E:globals last=globals t).
refine(run_keeps_key k(fun _=>false)_ (root_finish,s)(proj1 M) _ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)root_finish=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Dom:memaddrs last=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F) E)D).
assert(Byte:be last=be s)by exact(eq_trans(f_equal (@be 64 F) E)B).
pose proof Live as(h & H & A & Cap & Low & Cache).
assert(Ptr:heap_ptr_at last h)by(unfold heap_ptr_at;rewrite Key by(cbn;tauto);exact H).
assert(New:live_cache last ws item).
{ exists h;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
refine(witness_cache_word_frame s last h h ws item Cache (N.le_refl _) Dom Byte (Key _(or_intror eq_refl)) _).
intros;now rewrite Mem. }
assert(Pass:preserves_reservations s last bs tx msg fence first).
{ intros owns RT.
refine(reserved_tables_across_older_frame s last bs tx msg fence first h h _ RT H Ptr A
(conj(N.le_refl _)Cap) (Key (strlit "bs") ltac:(cbn;tauto)) (Key (strlit "ts") ltac:(cbn;tauto)) Dom Byte _).
intros;now rewrite Mem.
}
split;[|split;[exact Pass|exists ws,item;auto]].
exists ws,item;refine(conj Gap(conj _(conj New _))).
- destruct Placed as(lo & hi & L & Forest).
destruct Cache as(_ & (_ & Slot) & _ & Older & _).
exists lo,hi;split;[exact L|].
refine(cache_bounded_frame s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
- exact(Pass _ Tables).
Qed.
End QbNU.

Module Qaz0.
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
Import Qaw Qit Qcx QaeW QhY Qc1 QmL QaKL Qas Qd5 QKR Qr7 QbF Qak Qeq QaE Qb1 QbA QQ QaR QdF Qab QJ Qac Qkf Q5B QmD Qqi QbTj QpP QbNU QBT QN QG Qad Qdp.
Import QgU QaIK.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_epilogue_links {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(QgU.epilogue_call,x)=(None,ep) ->
caller_table_links ep /\epilogue_protected x ep /\preserves_reservations x ep bs tx msg fence first.
Proof.
intros M Bounds Links H Run.
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(conj(caller_table_links_frame x ep Eq Links)(conj (epilogue_frame x ep Eq) (preserve_reservations_frame x ep _ _ _ _ _ Eq))). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds
(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))) W)as(_ & End & High & Move & _).
split;[exact(caller_table_links_frame last ep Fl End)|].
split.
- exact(epilogue_trans x e ep (epilogue_frame x e Fe)(epilogue_trans e last ep High(epilogue_frame last ep Fl))).
- exact(preserve_reservations_trans x e ep _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Fe)
(preserve_reservations_trans e last ep _ _ _ _ _ Move (preserve_reservations_frame last ep _ _ _ _ _ Fl))).
Qed.
End Qaz0.

Module QbY1.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import Qit QjH QT QuZ Qee QvO QcX Qa4 QQ Qab QaB Qer QJ Qac QtJ Qbfi Qlp Qdw Qhg QN QBs Qau Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_catch_word {F}(s t:state 64 F) p:
mapped s ->w2n p<scratchStart ->evaluate(child_catch,s)=(None,t) ->
driver_stack_placed s ->memory t p=memory s p.
Proof.
intros Ms Below Run (ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
exact(proj2(exception_catalog_footprint en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)p Below).
Qed.

Theorem history_child_word {F}(ep t:state 64 F) p lower:
mapped ep ->w2n p<scratchStart ->evaluate(child_arm,ep)=(None,t) ->lower<=clock t ->
(forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
memory z p=memory en p /\driver_stack_placed z) ->
memory t p=memory ep p.
Proof.
intros M Below Arm Cut Body.
destruct(step_decl_path _ _ _ _ _ _ _ _ (reached_root child_arm ep) Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(normal_finish_invocation_timed _ _ _ _ (proj1 (path_mapped _ _ _ _ M Invoke)) Invoke Run)as(en & Here & Edge & Entry & Out).
change(state_frame en=state_frame ep)in Entry.
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(eq_trans(f_equal(fun x=>memory x p)Exit)
(eq_trans(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)))(f_equal(fun x=>memory x p)Entry))).
- destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia))as(Keep & Stack).
assert(Sh:driver_stack_placed h)by(change(driver_stack_placed(state_frame h));now rewrite H).
change(memory u p=memory ep p).
exact(eq_trans(f_equal(fun x=>memory x p)End)
(eq_trans(history_catch_word h last p (path_mapped _ _ _ _ M Caught) Below Hand Sh)
(eq_trans(f_equal(fun x=>memory x p)H)(eq_trans Keep(f_equal(fun x=>memory x p)Entry))))).
Qed.
End QbY1.

Module QaIf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QaeW Qamg QaGY QY QT Qre QoG Qahd QBp Qdp.
Open Scope N_scope.
Import alignment.

Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
pointer_floor (w2n tx) prior ->caller_table_links x ->w2n b+len<=w2n tx ->
journal_group x log b len.
Proof.
intros Live Floor Links End.
pose proof Live as(count & inner & Name & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist & Rt & _).
pose proof Rt as(top & os & fs & ws & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
assert(Above:forall i tab,w2n i<w2n count ->gas_cell x(journal_slot log i)0=Word tab ->w2n tx<=w2n tab).
{ intros i tab Lt T.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
assert(Field:forall off,List.In off [16;32;48;64] ->gas_cell x tx off=Word tab ->w2n tx<=w2n tab).
{ intros off I E;destruct(journal_mutable_spec off I)as(spec & Tin & _ & Eq);subst off.
pose proof(proj1(Links bs tx Bs Ts)spec tab Tin E);lia. }
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- apply(Field off);[cbn in Io|-*;tauto|exact S].
- apply(Field 32);[cbn;auto|congruence].
- exact(Floor tab Reg). }
assert(Base:journal_group x log bs 80).
{ refine(group_from_live x bs pl rows n bo arr tx log address builder msg fence first (w2n tx)
(message_table_regions bs pl rows n bo arr tx log builder fence first) bs 80
(ex_intro _ prior(conj Live Floor)) Rt _ _).
- left;left;left;auto.
- intros rn i h r N Lt T H Ready No c k Seg.
rewrite Name in N;injection N as <-;left.
pose proof(Above i _ Lt T);pose proof(reusable_table_start x h r c k Ready Seg);lia. }
destruct Base as(hp & allrows & rn & H & Al & Lim & N & Gr & _ & Targets & _).
rewrite Name in N;injection N as <-.
set(P:=fun tab=>exists i,w2n i<w2n count /\gas_cell x(journal_slot log i)0=Word tab).
destruct(select_journal_rows P allrows)as(items & ND & Sub & Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj Name(conj _ (conj ND _)))))).
- split.
+ intros r I;destruct(Sub r I)as(J & i & Lt & T).
destruct(proj1 Gr r J)as(R & Apart);split;[exact R|].
intros d l c k [[-> ->]|Log] Seg.
* left;pose proof(Above i _ Lt T);pose proof(reusable_table_start x hp r c k R Seg);lia.
* exact(Apart d l c k (or_intror Log) Seg).
+ intros r q Ir Iq;exact(proj2 Gr r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split;[intros i tab Lt T;apply Cover;[exists i;auto|exact(Targets i tab Lt T)]|intros t Bad;contradiction].
Qed.
End QaIf.

Module QaCc.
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
Import alignment.
Import Qit Qby Qas QaW Qd5 Qde Qre QgZ QiL QQ Qahd Qac Qii QaT8 QaIf Q5B QkA QN Qad QaX Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Replay.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,history_frozen s dir (w2n tx) parts records zones index.

Lemma frozen_journal_prefix e w address prior:
mapped e ->caller_table_links e ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p e bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->Frozen e ->witer journal_guard journal_body e w ->Frozen w.
Proof.
intros M Links Bounds Live Floor (parts & records & zones & index & Seed) W.
destruct(payment_restore_iterations e w bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & (_ & _ & Dom & Mono) & _ & Pass).
assert(Keys:forall k,k=strlit "bal_accounts" \/k=builder_index_name false ->
FLOOKUP(globals w)k=FLOOKUP(globals e)k).
{ clear Pass Dom Mono;intros k Cases;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
pose proof(payment_restore_iterations e x bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior Live) Path)as(Mx & _).
transitivity(FLOOKUP(globals x)k);[|exact IH].
exact(full_globals_sound k _ (preserves_key_sound k 10)journal_body
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) (dec_clock x) u _ (proj1 Mx) B). }
assert(Byte:be w=be e).
{ clear Pass Dom Mono Keys;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ B)))) IH). }
pose proof Seed as(hp & Dir & (Pieces & Idx) & Name & Ready).
pose proof(proj1 Dir)as H.
pose proof Live as(_ & _ & _ & _ & _ & _ & (p & _ & _ & _ & Ptr & _ & Limit & _) & _).
assert(E:p=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst p.
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Limit))))as(top & Pt & Grow & _).
exists parts,records,zones,index.
refine(history_frozen_step e w dir _ _ _ _ _ hp top Seed M H Pt Grow Dom Byte
(Keys _ (or_introl eq_refl))(Keys _ (or_intror eq_refl)) _).
intros b len Part.
assert(Fit:88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n b+len<=w2n tx).
{ destruct Part as[P|S].
- destruct(directory_piece_bounds _ _ _ _ _ _ Dir b len P)as(L & Size & End).
exact(conj L(conj Size(conj End(Pieces b len P)))).
- destruct Ready as(L & Width & Wide & Content).
destruct(table_contents_segments _ _ _ _ _ _ Content L Wide b len S)as(U & Size & End).
exact(conj U(conj Size(conj End(Idx index Name (conj L(conj Width(conj Wide Content))) b len S)))). }
destruct Fit as(L & Size & End & Before).
refine(proj2(Pass b len (fun _=>False)L Size _
(journal_before_transaction e bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior b len Live Floor Links Before))).
intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;exact End.
Qed.

Lemma frozen_same (a e:state 64 F):
mapped a ->Frozen a ->memory e=memory a ->memaddrs e=memaddrs a ->be e=be a ->
FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") ->
FLOOKUP(globals e)(strlit "bal_accounts")=FLOOKUP(globals a)(strlit "bal_accounts") ->
FLOOKUP(globals e)(builder_index_name false)=FLOOKUP(globals a)(builder_index_name false) ->
Frozen e.
Proof.
intros M (parts & records & zones & index & Seed) Mem Dom Byte Ptr Ac Key.
pose proof Seed as(hp & (H & _) & _).
assert(He:heap_ptr_at e hp)by(unfold heap_ptr_at;now rewrite Ptr).
exists parts,records,zones,index.
refine(history_frozen_step a e dir _ _ _ _ _ hp hp Seed M H He (N.le_refl _) Dom Byte Ac Key _).
intros;now rewrite Mem.
Qed.

Theorem frozen_replay_separation (a ep:state 64 F) address:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
floored_live a bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
runtime_registered_packet a bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) ->
history_read_limit a dir (w2n tx) ->
history_replay_separation bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Ma Links Bounds (prior & State & TxFloor) Packet Limit e last Fe Fl Loop.
assert(Start:Frozen a).
{ destruct Packet as(hp & p & r & z & old & fresh & index & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
destruct Limit as(top & parts & records & zones & Dir & Reads).
pose proof(proj1 Dir)as A;unfold heap_ptr_at in A,H;rewrite H in A;injection A as <-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }
assert(M:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(rollback_live_p_frame a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe State)as Live.
assert(Seed:Frozen e).
{ refine(frozen_same a e Ma Start (f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe) _ _ _);
rewrite (f_equal(@globals _ _)Fe:globals e=globals a);reflexivity. }
exists address,prior;split;[exact Live|].
intros w Path AtW count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo Men Init T K Run.
pose proof(caller_table_links_frame a e Fe Links)as L.
pose proof(frozen_journal_prefix e w address prior M L Bounds Live TxFloor Seed Path)as At.
pose proof(proj1(payment_restore_iterations e w bs pl rows n bo arr tx log buf address msg fence first floor
M L Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior Live) Path))as Mw.
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)Frame).
assert(En:Frozen en).
{ refine(frozen_same w en Mw At (f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame) _ _ _);
rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct En as(parts & records & zones & index & Found).
exact(history_catalog_meet en bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) (w2n tx) (w2n tab)
(proj2 Init) (history_frozen_limit en dir _ _ _ _ _ Found) (TxFloor tab Registered)).
Qed.
End Replay.
End QaCc.

Module QbJq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdM QSB QGY QcX QbM Qa4u QbS Qa4 Q2c QH6 QKL QQ QkI Qgc Qab Qan QJ QaY Qag QtJ QGF QapA QlY Qdw QN QIV QkS Qa7 QbK Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition history_other_calls (en:state 64 F) lower (watch:word 64):=
forall site f args x body ls rt r z,finish_allow f=true ->lreach QcX.finish_body en site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
classify_finish f=finish_other ->
(f<>strlit "state_restore" ->f<>strlit "create_finish" ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z f args) ->
G call ->memory call watch=memory en watch ->G z /\memory z watch=memory call watch.

Theorem history_finish_effects (en z:state 64 F) r lower watch:
mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n watch+8<=scratchStart ->payment_finish_frames en bs tx msg fence first ->
payment_finish_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower ->
history_other_calls en lower watch ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->memory z watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation) Calls Other Run Flow Cut Init.
set(Hold:=fun x:state 64 F=>G x /\memory x watch=memory en watch).
set(step:=fun x y=>Hold x ->Hold y).
assert(Scratch:forall p x y o,mapped x ->scratch_frame x y ->evaluate(p,x)=(o,y) ->step x y).
{ intros p x y o Mx Effect E (Rx & Same).
split;[exact(payment_scratch_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p x y o Mx Owned Room Effect E Rx)|].
exact(eq_trans(proj2 Effect watch BelowWatch)Same). }
set(P:=fun x:state 64 F=>exists y,mapped y /\Hold y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Hold x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->Hold x).
{ intros x(y & My & ((Ry & W) & Same) & E & D & B);injection E as Mem Gl.
split;[|now rewrite Mem].
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _ (conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached QcX.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QlY.preserves_lexical_phrase QcX.finish_body en P QcX.finish_body).
{ refine(lexical_finish_effects QcX.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
- intros k e K x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
split.
2:{ destruct(finish_frame_lexical en x _ kid rec parent(proj1 M) Active Cur Par Fk Fp Lex)as(ev & Ev & Fr).
destruct(reached_global_word _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval x de k ev dst Off Ev Dst);cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry (set_locals ls(dec_clock x)) y (mapped_preserved _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ destruct(classify_finish f)eqn:Kind.
- left;unfold finish_layout;rewrite Kind;exact Logic.I.
- left;unfold finish_layout;rewrite Kind;exact(finish_frame_lexical en x site kid rec parent(proj1 M) Active Cur Par Fk Fp Lex).
- left;exact(Site (proj1 R)).
- left;exact(Site (proj1 R)).
- exfalso;rewrite(classify_exception f Kind)in Here;exact(finish_exception_unreached en x site args Lex Here).
- right;intros (Rg & Same).
destruct(Other site f args x body ls rt o y Pick Lex Here Enter Body End (Time _ _ _ _ Inside Body) Kind Site Rg Same)as(Gy & W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body (set_locals ls(dec_clock x)) y o Mx
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Pz:P z).
{ refine(Plan _ _ _ (lr0 _ _)(Intro en M (conj Init eq_refl)) Run _).
destruct r as[[]|];cbn in Flow|-*;auto. }
exact(proj2(Get z Pz)).
Qed.
End Body.
End QbJq.

Module QayP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qit Qas QT Qd5 Qbn QKR QB3 Qre QQ Qab QeM Qan QJ Qii QaCc QaQ2 QaT8 QGF Q5B Qdw Qhg QN Qao QadY Qdp.
Open Scope N_scope.

Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(function_body guestFn_state_restore).
Definition history_restore_inputs (root:prog 64):=forall q args s ls rt rv z,
reached root entry q s ->calls_here q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->caller_table_links call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
history_read_limit call dir (w2n tx) /\
exists address,floored_live call bs pl rows count bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).
Theorem history_child_restores root:mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs root ->
payment_restores bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns root entry lower.
Proof.
intros M Base Room Bounds Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time (R & Links).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
exact(conj(registered_message_frame call (empty_locals call) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(caller_table_links_frame call (empty_locals call) eq_refl Links)).
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(Limit & address & Live).
pose proof(frozen_replay_separation bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call z address Ms Links Bounds Live (proj2 R) Limit)as Separate0.
split.
+ destruct(restore_exit call z _ Ev)as(last & W & _ & ->).
destruct(history_replays_from_separation bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call (empty_locals last) (fun b len K=>Base b len(or_introl K)) Separate0 call last eq_refl eq_refl W)
as(addr & prior & Seed & Steps).
apply(registered_message_frame last (empty_locals last) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(history_journal_packets bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+ exact(proj1(payment_restore_live call z bs pl rows count bo arr tx log buf address msg fence first floor rv Ms Links Bounds
(floored_live_live call bs pl rows count bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) Live) Ev)).
Qed.
End Writers.
End QayP.

Module Qbow.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT Qd5 QKR QB3 Qre Qa4 QQ Qab QeM Qan QJ QayP QaIf Q5B Qdw QN Qam Qad Qao QadY Qdp.
Open Scope N_scope.

Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(function_body guestFn_state_restore).

Theorem history_child_restore_word root:mapped entry ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->
forall q args s body ls rt r z,reached root entry q s ->calls_here q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call owns /\caller_table_links call ->
forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
forall p,contained_word b len p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time (R & Links) b len L Size End p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_ & address & prior & Live & Floor).
destruct(restore_exit call z _ Ev)as(last & W & _ & ->).
destruct(payment_restore_iterations call last bs pl rows count bo arr tx log buf address msg fence first floor
Ms Links Bounds (rollback_live_p_live call bs pl rows count bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & _ & _ & Pass).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _) & _).
assert(Below:forall top,heap_ptr_at call top ->w2n b+len<=w2n top).
{ intros top Q;change(heap_ptr_at call hp)in H;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction call bs pl rows count bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior b len
Live Floor Links End)as Group.
exact(proj2(Pass b len (fun _=>False)L Size Below Group)p Cell).
Qed.
End Writers.
End Qbow.

Module QbTk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qas QjH Qd5 QdM Qbn QSB QGY QcX QbM QbS Qa4 QQ Qab Qan QJ QayP Qbow QbJq QHy Qbff QGF QapA Qdw Qaa QN Qam Qa7 QG Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition history_four_calls (en:state 64 F) lower (watch:word 64):=
forall site f args x body ls rt r z,
(f=strlit "create_finish" \/f=strlit "rollback_child_access" \/
f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata") ->
lreach QcX.finish_body en site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z f args ->
G call ->memory call watch=memory en watch ->memory z watch=memory call watch.
End Body.

Lemma finish_other_choices f:
finish_allow f=true ->classify_finish f=finish_other ->f<>strlit "state_restore" ->
f=strlit "create_finish" \/f=strlit "rollback_child_access" \/
f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata".
Proof.
unfold finish_allow;rewrite existsb_exists.
intros(g & In & Same);apply bool_decide_spec in Same;subst f.
cbn[finish_names List.map List.In]in In.
repeat destruct In as[<-|In];try contradiction;try discriminate 1;intuition.
Qed.

Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem history_non_scratch initial (ep en:state 64 F) lower base len watch:
mapped initial ->reached QG.entry_call initial child_arm ep ->mapped ep ->
reached child_arm ep QcX.finish_body en ->
empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->
payment_finish_frames en bs tx msg fence first ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->contained_word base len watch ->
history_four_calls bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->
history_other_calls bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Low Size High Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+ exact(history_child_restores ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(history_child_restore_word ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(payment_creation_at_finish en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx) Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+ pose proof(entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(payment_other_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt f args o y lower M0 (reached_trans _ _ _ _ _ _ Root Hit) Here Time Mx Owned Room
(reached_global_word _ _ _ _ _ At Empty) Enter Body End
(payment_publications_reach ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm body _ Inside All) Other R).
+ exact(Four site f args x body ls rt o y (finish_other_choices f Pick Kind Diff) Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End QbTk.

Module Qbfv.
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
Import Qaw Qit QVW Qas QgU Qd5 Qde QKR Qre QaEj QgZ QaE QiL QQ Qac Qii QaCc Q5B QpP QkA QN Qam QaJ Qad QaX Qdp.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma replay_registry_end {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor prior:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
witer journal_guard journal_body en last ->
rollback_live_p last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior.
Proof.
intros builder M Links (Before & After & Bo & Arr & _) (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
pose proof(restore_head_live_p en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv W)as(cnt & items & Next).
exists cnt,items;exact Next.
Qed.

Section RestoreStart.
Context {F:Type}(bs pl rows n bo arr tx log buf dir msg fence first:word 64).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,history_frozen s dir (w2n tx) parts records zones index.
Definition history_restore_start (s:state 64 F):=
Frozen s /\exists address,floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).

Lemma history_start_frame (x y:state 64 F):
mapped x ->state_frame y=state_frame x ->history_restore_start x ->history_restore_start y.
Proof.
intros M E (Hold & address & Live);split.
- refine(frozen_same tx dir x y M Hold (f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E) _ _ _);
rewrite (f_equal(@globals _ _)E:globals y=globals x);reflexivity.
- exists address;exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live).
Qed.

Theorem history_epilogue_start (a ep:state 64 F) frames floor cell packet bytes:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
runtime_registered_packet a bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
history_read_limit a dir (w2n tx) ->evaluate(QgU.epilogue_call,a)=(None,ep) ->
history_restore_start ep.
Proof.
intros Ma Links Bounds (_ & _ & _ & address & lo & prior & Low & State & Floor & _) Packet Limit Epi.
assert(Start:Frozen a).
{ destruct Packet as(hp & p & r & z & old & fresh & index & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
destruct Limit as(top & parts & records & zones & Dir & Reads).
pose proof(proj1 Dir)as A;unfold heap_ptr_at in A,H;rewrite H in A;injection A as <-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }

assert(Seed:history_restore_start a).
{ split;[exact Start|exists address,prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low (Floor p R))]]. }
destruct(epilogue_exit a ep (proj1 Ma) Epi)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- exact(history_start_frame a ep Ma Eq Seed).
- assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
destruct(history_start_frame a e Ma Fe Seed)as(Hold & addr & items & Live & Fit).
pose proof(caller_table_links_frame a e Fe Links)as L.
pose proof(proj1(payment_restore_iterations e last bs pl rows n bo arr tx log buf addr msg fence first floor
Me L Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) addr (BuilderKeyBuffer buf) msg fence first items Live) W))as Ml.
apply(history_start_frame last ep Ml Fl).
split.
+ exact(frozen_journal_prefix bs pl rows n bo arr tx log buf dir floor msg fence first e last addr items Me L Bounds Live Fit Hold W).
+ exists addr,items;split;[|exact Fit].
exact(replay_registry_end e last bs pl rows n bo arr tx log buf addr msg fence first floor items Me L Bounds Live W).
Qed.

Theorem history_start_operand (x y:state 64 F) floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->
history_restore_start x ->operand_heap x y ->
history_read_limit y dir (w2n tx) /\
exists address,floored_live y bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).
Proof.
intros M (BL & LB & BA & AT & _) ((parts & records & zones & index & Seed) & address & prior & Live & Fit) (G & D & B & W).
pose proof Live as(rn & _ & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _).
assert(Ptr:heap_ptr_at y hp)by(unfold heap_ptr_at;now rewrite G).
split.
- apply(history_frozen_limit y dir _ parts records zones index).
refine(history_frozen_step x y dir _ _ _ _ _ hp hp Seed M H Ptr (N.le_refl _) D B _ _ _);[now rewrite G|now rewrite G|].
intros b len P a C;apply W.
destruct Seed as(h & Dir & _ & _ & Ready).
pose proof(proj1 Dir)as A;unfold heap_ptr_at in A,H;rewrite H in A;injection A as <-.
change(w2n hp<=scratchStart)in Max;unfold contained_word in C.
destruct P as[J|I].
+ pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len J)as(_ & _ & End);lia.
+ destruct Ready as(L & Width & Wide & Content).
pose proof(table_contents_segments _ _ _ _ _ _ Content L Wide b len I)as(_ & _ & End);lia.
- exists address,prior;split;[|exact Fit].
refine(rollback_live_p_heap x y hp hp bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior
Live _ _ _ _ BL ltac:(lia));try now rewrite G.
constructor;[exact H|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
End RestoreStart.
End Qbfv.

Module Qahn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qao Qaf Qax Qan QJ Qbc QQ QVW QKo QaAP Qaq QaK QcX QjH Q1K QJj QxC QjD QN QT Qac.
Open Scope N_scope.

Definition restore_site (p:prog 64):=match p with
|panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "state_restore")
|_=>false end.
Definition away_restore (f:funname):=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"finish_child";"frame_epilogue";"main";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Local Example no_nested_restore:
forallb(excluded_entry restore_site away_restore)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Lemma restore_free {F} p(s:state 64 F) q u args:
code s=guest_table ->excludes_site restore_site away_restore p=true ->
reached p s q u ->calls_here q(strlit "state_restore")args ->False.
Proof.
intros C Check Path Here.
pose proof(excluded_reach restore_site away_restore no_nested_restore p s q u C Check Path)as Bad.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
Qed.

Definition restore_prefix(p:prog 64):=forall {F}(s:state 64 F)child q u args,
mapped s ->active_child s child ->frame_record child ->
reached p s q u ->calls_here q(strlit "state_restore")args ->operand_heap s u.

Lemma restore_free_prefix p:excludes_site restore_site away_restore p=true ->restore_prefix p.
Proof.
intros E F s child q u args M A R Path Call.
exfalso;exact(restore_free p s q u args(proj1 M)E Path Call).
Qed.

Lemma restore_dec k sh e p:restore_prefix p ->restore_prefix(Dec k sh e p).
Proof.
intros P F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[contradiction|].
inversion Step;subst;exact(P _ (set_var k val s) child _ _ _ M A R Rest Call).
Qed.

Lemma restore_seq p t:restore_prefix p ->excludes_site restore_site away_restore t=true ->restore_prefix(Seq p t).
Proof.
intros P Free F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[contradiction|].
inversion Step;subst.
- exact(P _ _ child _ _ _ M A R Rest Call).
- exfalso;eapply restore_free;[|exact Free|exact Rest|exact Call].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
Qed.

Lemma restore_if g p t:restore_prefix p ->restore_prefix t ->restore_prefix(If g p t).
Proof.
intros P Q F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[contradiction|].
inversion Step;subst;destruct(negb _)in Rest;[exact(P _ _ child _ _ _ M A R Rest Call)|exact(Q _ _ child _ _ _ M A R Rest Call)].
Qed.

Lemma direct_restore_prefix:restore_prefix failed_create_restore.
Proof.
intros F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(_ & <-)|(a & x & Step & Rest)].
- repeat split;intros;reflexivity.
- inversion Step;subst;exfalso.
refine(restore_free _ (set_locals _ _) q u args _ _ Rest Call);[exact(proj1 M)|].
eapply excluded_body;[exact no_nested_restore|exact(proj1 M)|eassumption|reflexivity].
Qed.

Lemma caught_restore_prefix:restore_prefix creation_deposit_handler.
Proof.
rewrite create_handler_shape;apply restore_dec.
intros F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)].
{ destruct Call as[Bad _];discriminate Bad. }
inversion Step;subst.
- exfalso;refine(restore_free _ (set_locals _ _) q u args _ _ Rest Call);[exact(proj1 M)|].
eapply excluded_body;[exact no_nested_restore|exact(proj1 M)|eassumption|reflexivity].
- assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L)as Eq;subst body.
match goal with E:evaluate(_,?en)=(Some(Exception _ ?err),?z) |- _=>
destruct(caught_fee_frame en child z err M A E)as(G & D & B & W) end.
assert(Fee:recovery_change s u0 child).
{ refine(conj G(conj D(conj B _)));intros a H;apply W;intros i I;apply H;cbn in I|-*;tauto. }
rewrite deposit_exception_shape in Rest.
destruct(reach_first _ _ _ _ Rest)as[(<- & _)|(p & y & Next & Hit)];[contradiction|].
inversion Next;subst.
+ pose proof(@direct_restore_prefix F (set_var (strlit "err") exn (set_locals(locals s)u0)) child q u args)as Here.
assert(Mu:mapped u0)by(eapply mapped_preserved;[eassumption|exact M]).
assert(Au:active_child u0 child)by(unfold active_child;change(globals u0=globals s)in G;now rewrite G).
destruct(Here Mu Au R Hit Call)as(G1 & D1 & B1 & W1).
refine(conj(eq_trans G1 G)(conj(eq_trans D1 D)(conj(eq_trans B1 B)_))).
intros a Low;exact(eq_trans(W1 a Low)(recovery_low s u0 child R Fee a Low)).
+ exfalso;refine(restore_free _ _ q u args _ _ Hit Call);[|reflexivity].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step) Next)).
Qed.

Lemma finish_restore_prefix:restore_prefix QcX.finish_body.
Proof.
do 11 apply restore_dec.
apply restore_seq;[change(restore_prefix creation_finish_prefix)|vm_compute;reflexivity].
destruct failed_prefix_shape as(First & Snap & Cond).
rewrite First;apply restore_if;[|apply restore_free_prefix;reflexivity].
rewrite Snap;apply restore_dec;rewrite Cond;apply restore_if;[exact caught_restore_prefix|exact direct_restore_prefix].
Qed.

Lemma child_restore_prefix:restore_prefix child_arm.
Proof.
apply restore_dec.
intros F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[destruct Call as[Bad _];discriminate Bad|].
unfold child_invoke in Step;inversion Step;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) finish_decl L)as -> end.
exact(@finish_restore_prefix F (set_locals ls(dec_clock s)) child q u args M A R Rest Call).
- exfalso;refine(restore_free _ _ q u args _ _ Rest Call);[|reflexivity].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
Qed.
End Qahn.

Module QbY2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QdM QbM Qa4 QQ QZ0 Qa9E QaN QeM QJ QGF QZK Qdw QbLU QN Qam QaF Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma history_retdata_word(x z:state 64 F) args body ls rt r watch:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n tx ->empty_word x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "set_retdata") args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold payment_other_finish in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev & Active & Placed & Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _ & TF & FM & _);lia. }
refine(proj2(registered_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch) x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End (proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(QbLU.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits).
Qed.

Lemma history_access_word(x z:state 64 F) args body ls rt r base len watch:
mapped x ->owns base len ->contained_word base len watch ->w2n watch+8<=scratchStart ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "rollback_child_access") args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Cell Below Enter call Body End Site R.
unfold payment_other_finish in Site.
assert(Nd:bool_decide(strlit "rollback_child_access"=strlit "set_retdata")=false)by(vm_compute;reflexivity).
assert(Rd:bool_decide(strlit "rollback_child_access"=strlit "rollback_child_access")=true)by(apply bool_decide_spec;reflexivity).
rewrite Nd,Rd in Site.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).

exact(proj2(matched_access_frame call z child rv Mx Ch Ac St Body)watch Below).
* destruct(Site Different R)as(Bs & Tx & Msg & ch & h & ac & sk & Ch & Fr & Access & Links & _).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)call)as(k & Work).
destruct(owned_access_rollback call z bs tx msg fence first owns ch h ac sk rv k Mx Ch Fr Access Links
(proj1(proj1 R)) Bs Tx Msg Body Work)as(_ & _ & Keep & _).
exact(Keep base len watch Owned Cell).
Qed.
End Body.
End QbY2.

Module Qbjp.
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
Import QbP QGm Q5C Q25 QT QU QI0 QdM Qnz Qaq Qih QaK Q44 Qmg Qa4 QKc QQ Qgc Qt6 QeM Q4v Qan QJ QGF Qdw Qhf QN Qa7 Qa4e Q1V QFe Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qct Qbad QaOw.
Import extra.
Import SourceSemantics.

Import Qaw Qit Qc1 Qas QbM QdP QxZ QLx Qhq QaH Qaz QaJ.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition history_parent_packet (u:state 64 F) parent:=
exists previous rest,
placed_stack u parent /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\
full_packet u parent previous /\pop_resources u parent previous rest bs tx msg fence first.

Lemma history_success_word (x z:state 64 F) args body ls rt r watch:
mapped x ->w2n watch+8<=w2n tx ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "incorporate_child_on_success") args ->
G call ->
memory z watch=memory call watch.
Proof.
intros Mx Low Enter call Body End Site R.
unfold payment_other_finish in Site.
assert(Nd:bool_decide(strlit "incorporate_child_on_success"=strlit "set_retdata")=false)by(vm_compute;reflexivity).
assert(Nr:bool_decide(strlit "incorporate_child_on_success"=strlit "rollback_child_access")=false)by(vm_compute;reflexivity).
assert(Rd:bool_decide(strlit "incorporate_child_on_success"=strlit "incorporate_child_on_success")=true)by(apply bool_decide_spec;reflexivity).
rewrite Nd,Nr,Rd in Site.
destruct(Site R)as(parent & Active & Placed & Nonempty).
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") args body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
destruct(classic(empty_merge_input call parent))as[Zero|Other].

- pose proof(proj1(proj1 R))as(hp & os & fs & ws0 & Ptr & Al & Max & _ & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Max.
exact(proj2(proj1(empty_registered_merge call z parent rv Mx Active Placed Zero Body))watch ltac:(lia)).
- exact(proj2(Nonempty Other)watch Low).
Qed.
End Body.
End Qbjp.

Module Q4l.
Import QbA.
Import Qgu Qb1 QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaw Qit Qas QjH QgU QU Qd5 Qbn QcX Qpj Qre Qbf Qa4 QQ QaR Qab Qer QJ Qac QbY1 Qaz0 QaCc QaQ2 QaT8 Qr1 QtJ QGF QpP Qhu Qdw Qhg QN Qam Qdp.
Import QLb QbJq QapA QbS QbM Qaa.
Import QbTk QayP Qbfv QHy Qahn QVW QaIK QG QaK.
Import QbY2 Qan Qa7.
Import Qaz Qbjp QI0 Qaq.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_success_packet (en:state 64 F) lower:=
forall site args x body ls rt r z,
lreach QcX.finish_body en site x ->calls_here site (strlit "incorporate_child_on_success") args ->
QJ.entry_call x (strlit "incorporate_child_on_success") args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
G call ->forall parent,active_child x parent ->frame_record parent ->~empty_merge_input call parent ->
history_parent_packet bs tx msg fence first x parent.

Definition history_creation_word (en:state 64 F) lower (watch:word 64):=
forall site args x body ls rt r z,
lreach QcX.finish_body en site x ->calls_here site (strlit "create_finish") args ->
QJ.entry_call x (strlit "create_finish") args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "create_finish") args ->
G call ->memory call watch=memory en watch ->memory z watch=memory call watch.

Definition finish_body_words (s:state 64 F) lower (sel:word 64->N->Prop):=
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a lower ->
L a ->
forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
forall en r z,reached child_arm ep QcX.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) QcX.finish_body en ->state_frame en=state_frame ep ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
payment_finish_frames en bs tx msg fence first ->history_success_packet en lower /\
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->
history_creation_word en lower p.

 
Definition covered_finish_inputs (start s:state 64 F) lower sel :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
covered_reads dir (w2n arr+128) (w2n tx) sel a ->
(exists pre,Qb1.driver_prefix s pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\banked_buffer_head start pre /\
payment_created_head pre bs tx msg fence first) /\
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower).

Theorem finish_arm_words start s lower sel:
mapped start ->reached QG.entry_call start driver s ->
(forall a,reached driver s frame_finish_select a ->creation_journal_names a log ->
payment_publications a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns frame_finish_select) ->
(forall base len,sel base len ->24<=len) ->(forall base len,sel base len ->owns base len) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
covered_finish_inputs start s lower sel ->
finish_body_words s lower sel ->
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->covered_reads dir (w2n arr+128) (w2n tx) sel a ->
forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->memory b p=memory ep p.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Input Body a b At Done E Cut Origin (Ga & Sa) Live Read ep Epi Kind Path Arm base len p Pick LowBase High Cell.
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:payment_origin L s a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Storage a Here)as(frames & Head).
pose proof(covered_limit _ _ _ _ _ Read)as Keep.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds (proj2 Ga) Head Epi)
as(Links & Protected & Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
assert(Active:floored_live a bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low (Floor tab R))]. }
exact(history_epilogue_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma (proj2 Ga) Bounds Head Epi
(history_replays_from_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(frozen_replay_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma (proj2 Ga) Bounds Active (proj2(proj1 Ga)) Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia) Here (conj Ga Sa) ep Epi Kind Arm Ge Read)as((pre & _ & _ & _ & Same & Bank & Seed) & Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max;unfold contained_word in Cell;lia. }
refine(history_child_word ep b p lower (mapped_preserved _ _ _ _ Epi Ma) ltac:(lia) Arm ltac:(lia) _).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(registered_message_frame ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry (proj1 Ge))|
exact(caller_table_links_frame ep en Entry (proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers & Stack).
split;[|exact Stack].
pose proof(payment_finish_head start pre a ep en bs tx msg fence first (proj1 Ma) Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_ & _ & _ & _ & _ & _ & _ & Empty & _);exact Empty).
refine(history_finish_effects bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p
(path_mapped _ _ _ _ Ma ToEn) (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma (proj2 Ga) Bounds Head (proj2(proj1 Ga)) Keep Epi)as Seed0.
pose proof Sa as(ev & rec & Fr & _ & _ & Act & _).
assert(Ae:active_child ep ev).
{ unfold active_child;rewrite (proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(mapped_preserved _ _ _ _ Epi Ma) Bounds Seed0
(operand_heap_frame ep site call eq_refl (@child_restore_prefix F ep ev q site args (mapped_preserved _ _ _ _ Epi Ma) Ae Fr Hit Here0))). }
assert(Names:creation_journal_names a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(payment_publications_reach a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
frame_finish_select child_arm ep Path (Publish a At Names))as All.
refine(history_non_scratch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0 (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Path))
(mapped_preserved _ _ _ _ Epi Ma) HereEn (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Cover Bounds Restore All Frames ltac:(lia)
(Sizes base len Pick) High Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(lreach_reached _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(history_retdata_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room
ltac:(unfold contained_word in Cell;lia) (reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToEn Reach) Empty)
Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+ exact(history_access_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o base len p Mx (Incl base len Pick) Cell Below Enter Eval End Other Reg).
+ destruct(Body a b At Done E Cut Here (conj Ga Sa) ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success & Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")
by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
* exact(Creation base len p Pick LowBase High Cell
site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
* exact(history_success_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx ltac:(unfold contained_word in Cell;lia) Enter Eval End Other Reg).
Qed.
End Driver.
End Q4l.

Module Qdzj.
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
Import QaNu QU QjD QcX Ql8 Qaq Qih QaK Q44 QIO Qan QJ Qac Q4l QaOx QaSS QcEB QaOw Qaf9 Qtr QNo QN Qa7.
Import QY QcZP QafP QdP QzB.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

 
Lemma history_success_frame (en s x:S) site args:
code en=guest_table ->reached QcX.finish_body en finish_dispatch s ->
lreach QcX.finish_body en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
state_frame x=state_frame s.
Proof.
intros M Visit Lex Call.
pose proof(finish_dispatch_lexical en s M Visit)as At.
destruct(finish_incorporate_message_reach en x site args Lex Call)as[Arm|Arm].
- destruct(finish_incorporate_creation en x site args Lex Call Arm)as(sn & mid & ds & v & _ & _ & _ & _ & D & _ & _ & _ & -> & _).
rewrite(dispatch_unique en ds s D At);reflexivity.
- destruct Arm as(ds & D & _ & _ & _ & -> & _).
rewrite(dispatch_unique en ds s D At);reflexivity.
Qed.

Theorem history_success_from_switch (en s:S) child rec parent prev rest kind message
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower:
code en=guest_table ->reached QcX.finish_body en finish_dispatch s ->
active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
frame_record child ->w2n child+280<=w2n parent ->
pop_switch_run en s child rec parent prev kind message ->
placed_stack en parent ->
full_packet en parent prev ->pop_resources en parent prev rest bs tx msg fence first ->
pop_roots en bs tx msg fence first ->
(kind=n2w 2 ->forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
deposit_effect en mid child parent prev rest bs tx msg fence first) ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros M Visit Ev Cur Fc Gap Switch Placed Full0 Resources Roots Create
site args x body ls rt r z Lex Here Enter call Eval End Time Reg p Active Fr Nonempty.
pose proof(history_success_frame en s x site args M Visit Lex Here)as Eq.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(p=parent)by(unfold active_child in Active,Ev;rewrite G,Ev in Active;now injection Active).
subst p.
assert(Mid:exists mid,state_frame x=state_frame(switch_parent mid parent prev) /\
deposit_effect en mid child parent prev rest bs tx msg fence first).
{ destruct Switch as[(_ & A & _)|(Two & sn & mid & L & Same & K & Ch & Msg & Run & _ & Sw)].
- exists en;split;[exact(eq_trans Eq A)|].
split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+ split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+ split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- exists mid;exact(conj(eq_trans Eq Sw)(Create Two sn mid L Same K Ch Msg Run)). }
destruct Mid as(mid & Sw & Effect).
destruct Effect as((High & Keys) & Transfer & Back).
destruct(deposit_resources en mid parent prev rest bs tx msg fence first Transfer Back Resources Roots)as(Rm & _).
destruct(switched_resources mid x parent prev rest bs tx msg fence first Sw Rm)as(Rx & _).
pose proof Transfer as(Full & (D & Grow & Cells & _) & _).
assert(Mem:memory x=memory mid)by exact(f_equal memory Sw).
assert(Keep:forall i,i<=232 ->gas_cell x parent i=gas_cell en parent i).
{ intros i I;unfold gas_cell;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
exists prev,rest;split.
- destruct Placed as(b & sp & cap & fp & top & W).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Sw:globals x=globals(switch_parent mid parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite (Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr")) by(cbn;tauto);exact W.
- split;[now rewrite G|split;[|exact Rx]].
refine(full_packet_frame en x parent prev Full (eq_trans(f_equal memaddrs Sw)D) _ _).
+ intros l A;destruct(Grow l A)as(h & H & B).
exists h;rewrite(f_equal globals Sw:globals x=globals(switch_parent mid parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
+ intros;rewrite Mem;now apply Cells.
Qed.
End Qdzj.

Module QcFu.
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
Import QaNu QU QjD QcX Ql8 Qaq Qih QaK Q44 QIO Qan QJ Qac Q4l QaOx QaSS QcEB QaOw Qaf9 Qtr QNo QN Qa7.
Import Qdzj QafO Qakb Qc6 QQ QY Qaa Qa4 Qcm QbM Qab.
Import QGL Qdl Qaw Qas QaQ.
Import QdP.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.


Theorem history_success_from_run (en z:S) child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower r:
mapped en ->current_chain en child rec ((parent,prev)::rest) ->empty_word en ->
frame_record child ->w2n child+280<=w2n parent ->
placed_stack en parent ->
full_packet en parent prev ->pop_resources en parent prev rest bs tx msg fence first ->
runtime_tables_owning en bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->
(forall message,frame_link en rec parent prev (n2w 2) message ->forall sn mid,reached QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid rec 8=panSem.Word prev /\deposit_effect en mid child parent prev rest bs tx msg fence first) ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros M (A & R & Sp) (empty & Empty) Fc Gap Out Full Resources Tables Cover Run Flow Create.
assert(Roots:pop_roots en bs tx msg fence first).
{ exists owns;split;[exact Tables|split;[apply Cover;left;left;left;auto|split;apply Cover;[left;right;auto|right;auto]]]. }
assert(Link:exists kind message,frame_link en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail & Eq);injection Eq as <- <- <-;exists k,m;exact Saved. }
destruct Link as(kind & message & Link).
destruct r as[result|];[|contradiction].
assert(Returned:((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn)).
{ destruct result as[| | | |rv|tag ex|evt];try contradiction.
- left;exists rv;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
assert(Keep:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ enough(Dispatch:exists s last,reached QcX.finish_body en finish_dispatch s /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\
evaluate(finish_dispatch,s)=(Some result,last) /\state_frame last=state_frame z).
{ destruct Dispatch as(s & last & Visit & Cur & Exec & Same).
pose proof(proj2(finish_dispatch_globals s last _ (proj1(path_mapped _ _ _ _ M Visit)) Exec))as K.
rewrite <-(f_equal globals Same:globals last=globals z),K;exact Cur. }
destruct(decide(kind=n2w 2))as[->|Diff].
- destruct(creation_cut en z child rec parent prev message result (proj1 M) Returned R A Link Run)
as(sn & mid & Path & Eq & K & Ch & Msg & Body & Resume).
destruct(Resume (proj1(Create message Link sn mid Path Eq K Ch Msg Body)))as(s & last & Visit & _ & Cur & _ & _ & _ & _ & Exec & Same & _).
exists s,last;auto.
- assert(OK:result<>Error)by(destruct Returned as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result OK R A Link Diff Run)
as(s & last & Visit & _ & Cur & _ & _ & _ & _ & Exec & Same & _).
exists s,last;auto. }
destruct(pop_switch en z child rec parent prev kind message result empty M A R Empty Link Returned Run Keep)
as(s & last & Visit & Ev & Cur & _ & _ & _ & _ & Switch & _).
refine(history_success_from_switch en s child rec parent prev rest kind message
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower
(proj1 M) Visit Ev Cur Fc Gap Switch Out Full Resources Roots _).
intros -> sn mid Lex E K C Msg Eval.
exact(proj2(Create message Link sn mid (lreach_reached _ _ _ _ Lex) E K C Msg Eval)).
Qed.
End QcFu.

Module Q0t.
Import Qad.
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
Import Q8Q QlA QaaR QagL Q0r Qc1 QbiW Qa0J QY QT QU QcX QZ Qaq Qaw0 QaK QQ QJ Qag Qwm QaeM Qhf Qi0 Qqy QN Qam Qbk Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QV1 QZ8 QaY.
Import QHy Qs0.
Import ListNotations.

Definition history_deposit_frame (en mid:T) child (rec parent prev:word 64) rest bs tx msg fence first:=
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory en a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k) /\
preserves_regions en mid bs tx msg fence first /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->parked_words en mid p).

Definition history_publication_frame (en mid:T) child (rec:word 64) message bs tx msg fence first (frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached QcX.finish_body en (function_body guestFn_set_code)x ->
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) ->mapped x ->active_child x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=FLOOKUP(globals en)(strlit "frame_mem_ptr") ->
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") ->
gas_cell x child 160=panSem.Word(n2w 0) ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->has_word x(strlit "addr")key ->
gas_cell x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
preserves_reservations en x bs tx msg fence first ->caller_table_links x ->payment_code_target bs tx msg fence first x ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
memory_globals mid=memory_globals y ->memaddrs mid=memaddrs y ->be mid=be y ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory y a=memory x a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
preserves_regions x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment en p b len ->
forall a,contained_word b len a ->memory y a=memory x a).

Lemma history_returned_frame (en mid:T) child (rec parent prev:word 64) rest message bs tx msg fence first:
scratchStart<=w2n rec ->mapped en ->active_child en child ->frame_record child ->
reserved_chain en bs tx msg fence first ((parent,prev)::rest) ->caller_table_links en ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
history_publication_frame en mid child rec message bs tx msg fence first ((parent,prev)::rest) ->
history_deposit_frame en mid child rec parent prev rest bs tx msg fence first.
Proof.
intros Low M A Fr (owns & R & Seg) Links Ret (target & Read & Above0 & Held) Publish.
pose proof R as(hp & os & fs & ws & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(returned_setter en en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }

assert(Pass:preserves_reservations en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(reserved_tables_across_fresh_region en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I) Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
assert(Tgt:payment_code_target bs tx msg fence first x).
{ rewrite (Msg Above0),Read in Cell;injection Cell as ->.
destruct(payment_reserved_query en bs tx msg fence first key Held)as(wide & T & Query).
exists key,wide;exact(conj Addr(conj(Pass wide T)Query)). }
destruct(Publish x y rv hp len key At Step Mx Ax (proj2 Safe (strlit "scratch_ptr") ltac:(cbn;tauto))
(proj2 Safe (strlit "frame_mem_ptr") ltac:(cbn;tauto))
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity) Zero Code Len Addr Cell Msg Small Bound Pass
(payment_runtime_frame en x bs tx msg fence first owns _ _ R Step Links) Tgt Body MG D B)
as(Wy & Ky & Reg & Park).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split;[intros q Above Off;rewrite Mem,(Wy q Above Off);apply(proj1 Safe);[lia|exact Off]|].
split;[intros k I;rewrite Glb,(Ky k I);exact(proj2 Safe k I)|].
split.
- intros Q Tq;destruct(Reg Q (Pass Q Tq))as(Q1 & R1 & Sub).
exists Q1;split;[|exact Sub].
exact(runtime_tables_heap_frame y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb) ltac:(intros;now rewrite Mem)).
- intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _ (proj1(Seg p r I b len0 Part)))as(_ & _ & End).
destruct Cell0;lia.
Qed.
End Q0t.

Module QaD5.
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
Import Qaw QkP QGL QaDX QaNu Qa0K Qgu Qas QY QgU QU Qd5 Qh3 QjD QcX Qc6 Qaq Qih Qdl QaK Qa4 QQ QcQ QzB QJ Qac Q4l QcFu QLZ QtK QaOx QbbX QaSS QYS QaOw Q1y QZF QpP Qtr Qhf QaQ QN QbD QvY Ql7 Qdp Qae.
Import QRh QdP.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QlA QZ Qaal.

Import Q0t.

Import Qit QaDT QaeW QmL QjD Qre Q5B QbbX Qa2Y Qad.

Import QaQ Qam.

Import QaAP QV1 Qamg QZ8 Q0r Qc1 Qa0J Qas Qc5 QY QT QU QJj Qd5 Q1K QxC QN5 Qr7 Qaq QaK Ql5 QiL QQ Qac QaeM QaMQ QcpX Qhf Qi0 QkA QN Qdp.
Import QaNF Q7w QaaR.

Lemma history_replay_words (origin x y:T) bs pl rows n bo arr tx log buf msg fence first floor (frames:list(word 64*word 64)):
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
forall address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first ->
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->journal_separated x tx log b len) ->
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->owns b len) ->
(exists e last,state_frame e=state_frame x /\witer journal_guard journal_body e last /\state_frame y=state_frame last) ->
epilogue_protected x y /\preserves_reservations x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->
forall q,contained_word b len q ->memory y q=memory x q).
Proof.
intros M Links Bounds address Live Sep Res (e & last & Xe & W & Ye).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
pose proof(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Xe Links) Bounds Le W)as(_ & _ & High & Move & Groups).
split;[exact(epilogue_trans x e y (epilogue_frame x e Xe)(epilogue_trans e last y High (epilogue_frame last y Ye)))
|split].
- intros O U.
exact(preserve_reservations_frame last y _ _ _ _ _ Ye O (Move O (preserve_reservations_frame x e _ _ _ _ _ Xe O U))).
- exact(replay_parked_words origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames
Xe Ye Live Res Groups Sep).
Qed.

Lemma history_failed_frame (x sn y:T) child (rec parent prev:word 64) rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->scratchStart<=w2n rec ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
reserved_chain x bs tx msg fence first ((parent,prev)::rest) ->
parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first ->
state_frame sn=state_frame x ->has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->
gas_cell x child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,sn)=(None,y) ->
history_deposit_frame x y child rec parent prev rest bs tx msg fence first.
Proof.
intros M Low Links Bounds (owns & R & Seg) ((address & Live) & Sep) Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
assert(Err:gas_cell sn child 160<>panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(failed_replay_path sn y child Ms K C Err Run)as(e & last & Fe & W & Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct(history_replay_words x x y bs pl rows n bo arr tx log buf msg fence first floor ((parent,prev)::rest)
M Links Bounds address Live Sep
(ex_intro _ owns (conj R (fun p r I b len Part=>proj1(Seg p r I b len Part))))
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye)))))as((Words & Keys & _) & Move & Park).
split;[intros q Q _;apply Words;change(w2n heap_limit)with scratchStart;lia|].
split;[exact Keys|split;[intros O U;exists O;split;[exact(Move O U)|intros;assumption]|exact Park]].
Qed.

Theorem history_caught_frame (s en z h last t:T) child (rec parent prev:word 64) rest err empty bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
scratchStart<=w2n rec ->reserved_chain s bs tx msg fence first ((parent,prev)::rest) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
parked_journal s ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first ->
history_deposit_frame s t child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fr Act Empty Links Bounds Low (owns & R & Seg) Pre Run Caught Err Handler End ((address & Live) & Sep).
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(recovery_held s h child bs tx msg fence first owns Fr Fee R)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).

destruct(recovery_seed s h child bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first floor
Fr Fee Bounds Live)as(L & MoveSep).
destruct(history_replay_words s h u bs pl rows n bo arr tx log buf msg fence first floor ((parent,prev)::rest)
Mh (Lh Links) Bounds address L (fun p r I b len Part=>MoveSep b len(Sep p r I b len Part))
(ex_intro _ owns (conj Rh (fun p r I b len Part=>proj1(Seg p r I b len Part))))
(handler_replay_path h u Mh Restore))as(High & Move & Park).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }

destruct(recovery_held u t child bs tx msg fence first owns Fr Change (Move owns Rh))as(_ & Final & _ & Ct).
destruct(recovery_sandwich s h u t child Fee High Change)as(Words & K0).
split;[intros q Q;apply Words;change(w2n heap_limit)with scratchStart;lia|].
split;[exact K0|split].
- intros O Q;exists O;split;[|intros;assumption].
exact(proj1(recovery_held u t child bs tx msg fence first O Fr Change
(Move O(proj1(recovery_held s h child bs tx msg fence first O Fr Fee Q))))).
- intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
Qed.

Import QapA Qbff.
Theorem history_success_from_head (start x mid ep en z:T) child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower result:
payment_finish_frames en bs tx msg fence first ->caller_table_links en ->mapped x ->banked_buffer_head start x ->current_chain x child rec ((parent,prev)::rest) ->
payment_packet start bs tx msg fence first x ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first x ((child,rec)::(parent,prev)::rest) ->
state_frame mid=state_frame x ->evaluate(QgU.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->mapped en ->
runtime_tables_owning en bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
evaluate(QcX.finish_body,en)=(result,z) ->finish_or_error result ->
(forall message,frame_link en rec parent prev (n2w 2) message ->forall sn mid,reached QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
QaaR.returned_deposit en en mid child message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
reserved_chain en bs tx msg fence first ((parent,prev)::rest) ->
parked_journal en ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first ->
history_publication_frame en mid child rec message bs tx msg fence first ((parent,prev)::rest)) ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros Frames LinksEn M Bank Chain (Full & Floor & Own & Order) Links Geo Storage Mid Call End Me Tables Cover Run Flow Create.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.

pose proof(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl))as(Above & Fr).
pose proof(proj1(proj1(proj1(nested_frame_geometry _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(nested_frame_geometry _ _ _ Sub)))). }
assert(Older:forall p r,List.In(p,r)rest ->frame_record p).
{ intros p r Old;exact(proj2(nested_records_above _ _ _ _ _ N p r (or_intror Old))). }
destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent prev (or_introl eq_refl))as Before.
assert(Ready:parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ destruct Storage as(_ & _ & _ & address & lo & prior & Low & State & Floor0 & Gap).
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own)) child rec _ Chain)as All.
refine(registered_parked x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor0 _ _).
+ refine(reserved_chain_sub _ _ _ _ _ _ _ _ All _);intros p I;now right.
+ intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_ & p & r & I & Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
destruct(pop_epilogue_call start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia) Older Links Geo Mid Call End (fun _ _ _ _ _ _=>Ready))as(_ & _ & _ & _ & High & Transfer).
assert(Resources:pop_resources en parent prev rest bs tx msg fence first).
{ refine(parked_resources x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & MorePackets & _) & _) & _);exact MorePackets. }
pose proof Transfer as(_ & (D0 & G0 & W0 & _) & _).
pose proof(full_packet_frame x en parent prev Before D0 G0 W0)as Packet.
pose proof(child_has_parked_bank start x child rec parent prev rest (proj1 Full) Chain)as Bk.
assert(Keep:forall i,i<=232 ->gas_cell en parent i=gas_cell x parent i).
{ intros i I;apply(proj1 High);change(w2n heap_limit)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Parked:placed_stack en parent).
{ refine(proj1(parked_stack_placement x en child parent prev rest (proj2(proj2(proj2(proj1 Ex))))
ltac:(lia) Bk _ _)).
- intros i I;apply Keep;cbn in I;lia.
- intros key I;apply(proj1(proj2 High));cbn in I|-*;tauto. }
pose proof(proj1(epilogue_chain start x en child rec _ Bank Chain (executing_stack_floor _ _ _ Ex) High))as Ce.
destruct(proj1 Ex)as(_ & _ & (empty & Empty) & _).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
pose proof(proj1(proj1(nested_frame_geometry _ _ _ N)))as Fc.
refine(history_success_from_run en z child rec parent prev rest bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet bytes owns lower result Me Ce (ex_intro _ empty WordEn) Fc ltac:(lia)
Parked Packet Resources Tables Cover Run Flow _).
intros message Link sn t Path Frame Kind Kid Msg Pre.
assert(Journal:parked_journal en ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ refine(parked_journal_end x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ Packets Links Geo Mid Call End Ready).
intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)]. }
assert(Done:history_deposit_frame en t child rec parent prev rest bs tx msg fence first).
{ destruct(classical_dec(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
- assert(Z:gas_cell sn child 160=panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Frame:memory sn=memory en)).
destruct(deposit_frames QcX.finish_body en sn t child message Path (proj1 Me) Kind Kid Msg Z Pre)
as(d & done & At & Kid0 & Name & F & Branch).
destruct Branch as[(rv & Body & Last)|(err & h & last & Body & Hit & Err & Caught & Handler & Last)].
+ assert(Ret:QaaR.returned_deposit en en t child message).
{ split;[exact Zero|exists d,done,rv;exact(conj At(conj Kid0(conj Name(conj(eq_trans F Frame)(conj Body Last))))) ]. }
pose proof(proj1(proj2 Ex))as(base & cap & top & _ & _ & Cursor & Limit & _).
refine(history_returned_frame en t child rec parent prev rest message bs tx msg fence first
(executing_stack_floor _ _ _ Ex) Me (proj1 Ce) Fc (proj1 Resources) LinksEn Ret _ _).
{ destruct Frames as(kid & slot & par & Active & Current & _ & _ & _ & kind & pm & Tag & Msg0 & Target).
unfold active_child in Active;rewrite (proj1 Ce) in Active;injection Active as <-.
rewrite (proj1(proj2 Ce)) in Current;injection Current as <-.
rewrite (proj1(proj2(proj2 Link))) in Tag;injection Tag as <-.
rewrite (proj2(proj2(proj2 Link))) in Msg0;injection Msg0 as <-.
exact(Target eq_refl Zero). }
refine(Create message Link sn t Path Frame Kind Kid Msg Pre Ret Fc (executing_stack_floor _ _ _ Ex)
(proj1(proj2(proj1(nested_frame_geometry _ _ _ N)))) _ (proj1 Resources) Journal).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Cursor|exact Limit].
+ exact(history_caught_frame en d done h last t child rec parent prev rest err empty bs pl rows n bo arr tx log buf msg fence first floor
Me Fc (proj1 Ce) WordEn LinksEn Geo (executing_stack_floor _ _ _ Ex) (proj1 Resources)
(eq_trans F Frame) Body Caught Err Handler Last Journal).
- exact(history_failed_frame en sn t child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Me (executing_stack_floor _ _ _ Ex) LinksEn Geo (proj1 Resources) Journal Frame Kind Kid Fail Pre). }
destruct Done as(Words & Keys & Pass & Park).
pose proof(proj1(proj2(proj1(nested_frame_geometry _ _ _ N))))as Gap.
pose proof(deposit_high_from_record en t child rec Fc ltac:(lia) Words Keys)as Protected.
destruct(deposit_prefix_growth en sn t Me Frame Pre)as(Dom & Grow).
split.
- rewrite <-(proj1(proj2 Link));unfold gas_cell.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
pose proof(proj1(proj2 Fc))as Roof.
apply Words;[rewrite frame_slot_offset by lia;lia|].
apply recovery_away;[exact Fc|left;rewrite frame_slot_offset by lia;lia].
- exact(conj Protected (deposit_packet_frame en t child parent prev rest bs tx msg fence first
(deposit_entry_packets x en root stack child rec parent prev rest bs tx msg fence first N Packets High Transfer)
Protected Dom Grow Pass Park)).
Qed.
End QaD5.

Module QaLF.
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
Import QbI QaPa QagL QaoK Qaiy QY QT QU QZ Qaq Qbg QaK Qa4 QQ QpR Qab QcT QJ QaY Qag Qwm Qdw Qaa QaQ Qam Qs0 Qad Qbk Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import QHy Q4P.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition history_code_publications (watch:word 64)(root:prog 64):=forall x fin hp len v,
reached root entry(function_body guestFn_set_code)x ->
payment_code_target bs tx msg fence first x ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
reg x /\caller_table_links x ->memory fin watch=memory x watch.


Theorem history_deposit_word (last:state 64 F) child r (watch:word 64):
mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->
active_child entry child ->frame_record child ->
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets entry bs tx msg fence first child) ->
history_code_publications watch (function_body guestFn_create_finish) ->evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->reg entry /\caller_table_links entry ->memory last watch=memory entry watch.
Proof.
intros M Owned Room Before Active ChildPlaced Targets Publish Run Flow Time Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm & key & Ch & Ms & Cell & Above & Held).
destruct(normal_install_prefix entry last child pm ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(proj1(proj1 Init))as(hp & os & fs & ws0 & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(fee_then_install entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(install_high entry c x child _ Fee Gl High)as(_ & Keep).
unfold gas_cell in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_ & Roof & _);rewrite(frame_slot_offset child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:payment_code_target bs tx msg fence first x).
{ destruct(payment_reserved_query entry bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(registered_table_heap_frame entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M (proj1 Init) Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(conj Rx(payment_runtime_frame entry x bs tx msg fence first owns _ _ (proj1(proj1 Init)) Step (proj2 Init))))as Py.
pose proof(f_equal fst Back:memory done_=memory last)as End.
rewrite <-End,(f_equal memory Close:memory done_=memory y),Py.
apply(table_older_words _ _ _ _ Step);pose proof(Fits packet bytes Owned);lia.
- destruct(registered_child_deposit entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch) last child (Some(Exception tag err)) M Owned Room ltac:(intros a ->;exact Before) Active ChildPlaced
ltac:(intros v H;discriminate H) Run Flow Time (proj1 Init))as(_ & Keep).
exact(Keep watch eq_refl).
Qed.
End Registration.

Import Q4l QGF QdM Qa7 Qan QcX.

Lemma history_creation_from_code {F}(en:state 64 F) lower
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64):
mapped en ->owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->
history_code_publications en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch QcX.finish_body ->
history_creation_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch.
Proof.
intros M Owned Room Before Publish site args x body ls rt r z At Here Enter call Body Flow Time Site R _.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
change (registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\caller_table_links call ->exists child,active_child call child /\frame_record child /\
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets call bs tx msg fence first child)) in Site.
destruct(Site R)as(child & Active & Placed & Targets).
refine(history_deposit_word call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns z child r watch Mx Owned Room Before Active Placed Targets _ Body Flow Time R).
intros u v hp len rv Hit.
exact(Publish u v hp len rv(reached_trans _ _ _ _ _ _ (entry_reached _ _ _ _ _ _ _ _ _ Path Here Enter) Hit)).
Qed.
End QaLF.

Module QaHd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qas QT QQQ QU Qbn Qhx Qap QQ Qab QZr QcT QJ QaY QVY QaLF Qq7 Qdw QbYx Qaa QN QDT QG Qad Qdp Qae.
Import Qam.
Open Scope N_scope.

Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition history_hashed_sites (watch:word 64):=
forall call site fin hp ptr len value,
reached root entry (function_body guestFn_set_code)call ->
(exists key,has_word call(strlit "addr")key /\owned_query 20 owns key) ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hp ->has_word site(strlit "h")hp ->aligned 3 hp ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hp(n2w 32)in
w2n hp+32<=w2n top ->heap_ptr_at site top ->
evaluate(set_code_updates,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(add_interval owns hp top) ->caller_table_links site ->
memory fin watch=memory site watch.

Theorem history_hash_word start (watch:word 64):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
w2n sponge_frontier<=w2n watch ->(exists b n,owns b n /\contained_word b n watch) ->history_hashed_sites watch ->
forall call fin ptr len value,reached root entry (function_body guestFn_set_code)call ->
(exists key,has_word call(strlit "addr")key /\owned_query 20 owns key) ->
has_word call(strlit "code")ptr ->has_word call(strlit "code_len")len ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,call)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg call owns /\caller_table_links call ->memory fin watch=memory call watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Low Before Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut (Init & Links).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & Fm & Mf & TopFit & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(placed_code_hash call fin hp len _ _ _ value Mc Ptr Max Len (reached_set_code_workspace start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=heap_next hp(n2w 32))in *.
assert(Group:reg site(add_interval owns hp top)).
{ refine(reserve_hashed_buffer call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n sponge_frontier) Mc Init Prefix Ptr H (aligned_heap_next _ _) ltac:(lia) Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:caller_table_links site).
{ refine(payment_links_window call site bs tx msg fence first hp top owns hp 0 (w2n sponge_frontier)
(proj1 Init) Ptr H ltac:(lia) ltac:(left;lia) (or_intror eq_refl) _ _ Dom Byte Bfloor (or_intror Prefix) _ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a LBound High _;exact(Mem a LBound High). }
pose proof(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold has_word;rewrite Names by discriminate;exact Code) Size (Names (strlit "addr") ltac:(discriminate) ltac:(discriminate))
Small Range (proj1 Room) H Exec Cut' Group L)as Keep.
rewrite (f_equal memory Last:memory fin=memory last),Keep.
destruct Before as(b & n & O & (Lo & Hi));pose proof(Fits b n O).
apply Mem;[exact Low|lia].
Qed.
End Hash.

Local Opaque evaluate guest_table guestAst.

Theorem history_set_code_word {F}(start en:state 64 F) lower root
(bs pl rows n bo arr tx log buf ws dir:word 64) floor (msg fence first packet stop:word 64)
(protected:word 64->N->Prop) (watch:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root en ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
w2n arr+128<=w2n watch ->(exists b n,protected b n /\contained_word b n watch) ->
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(forall b size,base b size ->protected b size) ->
(forall wide:word 64->N->Prop,(forall b l,protected b l ->wide b l) ->
history_hashed_sites root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide watch) ->
history_code_publications en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected watch root.
Proof.
intros M Addr Root Sponge Floor Arr Low Before base Protect Updates.
intros x fin hp len v Path (key & region & Address & Tgt & Size & Cover) Code Len Small Range Exec Cut ((Rx & Catalog) & Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(combine_runtime_regions x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
exact(history_hash_word root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start watch M Addr Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _ (or_intror(conj eq_refl eq_refl))) Sponge Floor Arr ltac:(lia) ltac:(destruct Before as(b & l & O & C);exists b,l;exact(conj(Sub b l O)C)) (Updates wide Sub)
x fin hp len v Path (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables Catalog)Prev)).
Qed.
End QaHd.

Module QUP.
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
Import Qaw Qit QavS Qby Qas QY QT QU Qd5 Qbn QZ QaE QQ Qab QcT QJ Qac QbL Qq7 QaGZ Qdw Q4L Qhg QaET Qhr Qam QaJ Qad QaS Qdp.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Theorem payment_mutable_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
~List.In(record_offset spec)[8;24;40;56] ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->reg s ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
caller_table_links s ->reg t /\caller_table_links t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg Ms Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Member Off Slot Mut Query Tab K0 Value R Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(returning_jset_writer jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value (reached_root _ _) Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Jown Nm Dom Byte Write)as Ren.
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 (proj1 R) Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Strong:linked_transaction_target en dst).
{ intros hp row H Eq Ready.
rewrite <-(Nm _ (or_introl eq_refl))in Bs;rewrite <-(Nm _ (or_intror(or_introl eq_refl)))in Ts.
destruct(proj1(proj2(L bs tx Bs Ts)) spec Member)as(h0 & other & Heap & Cell & Live).
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
assert(E:row=other)by(apply(reusable_address_unique en hp hp row other Ready (proj1 Live));congruence).
subst row;exact(proj2 Live). }
destruct(registered_transaction_linked_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base (path_mapped _ _ _ _ Ms Visit) Ren Member Mut Strong Field (proj1 Query)(proj2 Query) T K V Exec)as(_ & RF & Cells).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
split.
{ apply(caller_table_links_frame fin t End).
exact(payment_runtime_set en fin bs tx msg fence first owns false spec dst key val v (proj1 Ren)
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq) Member Field (path_mapped _ _ _ _ Ms Visit) T K V (proj1 Query)(proj2 Query) Exec). }
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End QUP.

Module Q35.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qit Qas QT QU Qd5 Qbn Qhx QQ Qab QaIL QcT QJ QaY QaHd Qwm QUP QaDZ Qdw Qhg Qaa QN Qam Qbk QaS Qdp.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate guest_table guestAst.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\caller_table_links s).

Definition history_code_accounts:=
forall wide:word 64->N->Prop,(forall b l,owns b l ->wide b l) ->
forall body x out v key,(body=function_body guestFn_get_account \/body=function_body guestFn_modify_state_commit) ->
reached root entry body x ->has_word x(strlit "addr")key ->owned_query 20 wide key ->
Good wide x ->evaluate(body,x)=(Some(panSem.Return v),out) ->lower<=clock out ->
Good wide out /\memory out watch=memory x watch.

Lemma history_code_updates:
mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->w2n msg+176<=w2n packet ->
forall b l,owns b l ->w2n arr+128<=w2n b ->contained_word b l watch ->
history_code_accounts ->
history_hashed_sites root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At (key & Address & OwnedKey) Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=add_interval owns hash top).
set(reg:=fun st:state 64 F=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x /\caller_table_links x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:has_word site(strlit "addr")key)by(unfold has_word;rewrite Addr;exact Address).
refine(proj2(placed_code_updates site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj (conj Init Links) eq_refl))).
- intros x y E ((R & W) & Prev);split;[|now rewrite (f_equal memory E:memory y=memory x)];split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W).
- intros x ((((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys ((R & W) & Prev);split.
2:{ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as <-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(payment_runtime_frame x y bs tx msg fence first wide hp next (proj1 R) Frame W).
- intros x out v tab desc Visit Tab Key Val Slot ((R & Prev) & Word0) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
destruct(payment_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) Q Tab Key Val R Run Prev)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch (or_introl Owned0) Cell);[exact Word0|destruct Geo as(_ & JB & BA & _);destruct Cell;lia].
- intros body x out v Kind Visit K (R & Word0) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide (fun b n O=>or_introl O) body x out v key Kind
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)) Name Query R Run ltac:(lia))as(New & Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Updates.
End Q35.

Module QWN.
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
Import Qaw Qit QavS Qby Qas QY QT QU Qd5 Qbn QaE Qfx QQ Qab Qbd QJ QbL Qb3p Qwm Qq7 Qdw Q4L Qhg QceB Qhq QaCr QaH Qam QaJ Qad Qbk QaS Qdp.
Open Scope N_scope.

Import alignment.
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem payment_mutable_jdel {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->reg s ->
evaluate(del,s)=(Some(panSem.Return rv),t) ->
caller_table_links s ->reg t /\caller_table_links t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg M Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Room Spec Mut Slot Tab Key R Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Ali & Max & BL & TL & MF & Ff & Fh & Gbs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len B;apply Base;now left).
assert(Tables:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(runtime_table_restriction s bs tx msg fence first owns _ Cover (proj1 R))).
destruct(runtime_jdel_prepares_table_delete_frame_named del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia) J Cap Tab Key(reached_root _ _)Run)
as[Early|(en & last & v & At & Del & Frame & _ & Arg & _ & Fields & _ & hp & top & H & Next & Al & Span & Bs & Txs & Acc & Ix & Dom & Byte & Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R (Base _ _ (or_intror(conj eq_refl eq_refl))) Room Fr _ _);now rewrite Gl|split;[exact(payment_runtime_frame s t bs tx msg fence first owns h h (proj1 R) Fr Links)|intros;now rewrite Mem]].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
assert(Older:journal_older_frame s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log journal_bytes)by(apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm [<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 (proj1 R) H Next
(proj1 Span) ltac:(right;split;lia) (or_introl Own) Bs Txs Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
intros a _ FitA Away;apply Older;lia. }
assert(Link:linked_transaction_target en dst).
{ intros hp0 row Heap Eq Ready.
rewrite <-Bs in Gbs;rewrite <-Txs in Ts.
destruct(proj1(proj2(L bs tx Gbs Ts)) spec Spec)as(h0 & other & Heap0 & Cell & Live).
unfold heap_ptr_at in Heap,Heap0;rewrite Heap in Heap0;injection Heap0 as <-.
assert(E:row=other)by(apply(reusable_address_unique en hp0 hp0 row other Ready (proj1 Live));congruence).
subst row;exact(proj2 Live). }
destruct(registered_mutable_delete en last bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns spec dst v Cover (proj1 Ren)(proj2 Ren)
Spec Mut Field (path_mapped _ _ _ _ M At) Arg Del)as(G & C & Words).
+ intros _ h0 row H0 ((_ & Sel) & _) Ready;exact(Link _ row H0 ltac:(congruence) Ready).
+ split;[exact(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
split.
{ apply(caller_table_links_frame last t Frame).
exact(payment_runtime_delete en last bs tx msg fence first owns spec dst v (proj1 Ren)
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
L Spec Field (path_mapped _ _ _ _ M At) Arg Del). }
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_ & _ & Hi);destruct Cell;lia|exact Away].
Qed.
End QWN.

Module QWZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw Qfy QbI Qas QT Qani QU Qbn QbY QQ Qab QJ QbeQ QaGZ Qdw QN Qam Qaz QaJ QaS Qdp.
Open Scope N_scope.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F) key:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->has_word s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qani.storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(reached_incoming ProofBatch0074.Qani.set_entry (fun _=>false) ProofBatch0074.Qani.is_set
Decl Parents destroy en s mark M Root Off At Mark)
as(p & u & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(clear_storage_mark_entry_key en u p args key ls rt M Buf Fit Path Called Entry).
Qed.

Theorem payment_storage_mark {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let key:=block_key_address bs in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->(forall b len,base b len ->owns b len) ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->
caller_table_links s ->caller_table_links t.
Proof.
intros key base reg M Cover Name At Init Run Links.
assert(Own:owns key 64)by(apply Cover;left;left;apply Qfy.active_key_region).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(clear_storage_set_operands en s tx (proj1 M) At Ts)as(dst & k & _ & Cell & T & K & V).
pose proof(reached_mark_key en s key (proj1 M) Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
refine(payment_runtime_set s t bs tx msg fence first owns false spec dst key (n2w 1) ret (proj1 Init)
ltac:(apply Cover;left;left;left;left;auto) ltac:(apply Cover;left;left;right;auto)
Links ltac:(intro E;discriminate E) _ Cell (path_mapped _ _ _ _ M At) T Key V Fit _ Run).
- unfold tx_rows;cbn[List.In];tauto.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address key 52 j Fit J).
pose proof(N.div_mod (w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod (w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n key+j)8 ltac:(discriminate));lia.
Qed.
End QWZ.

Module Qb6y.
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
Import alignment.
Import panLang.
Import Qaw Qfy Qit Qh4 Qas QY QT QL9 Qd5 Qbn QcS QZ QQ QR9 Qab QaY Qac Qwm QWN Qq7 QWZ Qdw QWA Qhg QR3 Qam Qaz QaJ Qad Qbk QaS Qwx Qdp.
Import QbiK Qbp5 QaQ Qhq Qae.
Open Scope N_scope.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Local Abbreviation mark:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem history_clear_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
let key:=block_key_address bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
forall watch,((exists region size,owns region size /\contained_word region size watch /\w2n arr+128<=w2n region) \/
scratchStart<=w2n watch) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->(reg t /\caller_table_links t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room (J & Cap) Geo Buf End watch Watch Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qfy.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
assert(Above:w2n arr+128<=w2n watch).
{ destruct Watch as[(region & size & _ & (LoW & _) & L0)|H];[lia|change(w2n h<=scratchStart)in Max;lia]. }
set(P:=fun s:state 64 F=>reg s /\caller_table_links s /\gas_cell s tx 32=gas_cell en tx 32 /\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0 & B0 & _ & C0);exact(conj(conj A0 B0)C0)).
refine(observed_destroy_return en t P ret Map Run _ _ _ (conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E (R & W & Cell & Kept);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(caller_table_links_frame s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte (R & W & Cell & Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W)|unfold gas_cell;rewrite Mem;auto].
- intros b u v value Kind At Eval (R & W & Cell & Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
pose proof(runtime_tables_with_packet u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction u bs tx msg fence first owns base Base (proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+ destruct(registered_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|split;[exact(payment_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ destruct Watch as[(region & size & Held & Piece & _)|High].
- now rewrite(Cells region size watch Held Piece).
- exact(eq_trans(returning_clear_storage_mark_keeps_high_cell en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first value watch Map Layout At Eval High)Kept). }
unfold gas_cell;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold contained_word;lia].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(storage_key_range u v key value (proj1 Mu) KeyName ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(registered_key_scratch_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End52))) Low ltac:(lia) OwnKey G D B Cells).
* split.
{ pose proof(proj1 R)as(hp & o & f & w & H & _).
assert(Next:heap_ptr_at v hp)by(unfold heap_ptr_at;now rewrite G).
refine(payment_links_window u v bs tx msg fence first hp hp owns key 64 0 (proj1 R) H Next (N.le_refl _)
ltac:(right;split;lia) (or_introl OwnKey) _ _ D B (N.le_0_l _) (or_introl eq_refl) _ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|right;lia]].
unfold gas_cell;rewrite Cells;[exact Cell|right;lia].
+ destruct(clear_storage_delete_operands en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:gas_cell u tx 32=Word tab)by(now rewrite Cell).
assert(Names:creation_journal_names u log)by(split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(payment_mutable_jdel u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto) ltac:(vm_compute;intuition discriminate) Field
Tab Arg R Eval W)as(Rt & L & Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ destruct Watch as[(region & size & Held & Piece & _)|High].
- rewrite(Cells region size watch Held Piece);[exact Kept|lia].
- exact(eq_trans(returning_clear_storage_delete_keeps_high_cell en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first value watch Map Layout Ts Cell Lo ltac:(lia)
(proj1 Names)(proj2 Names) At Eval High)Kept). }
unfold gas_cell;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold contained_word;lia|lia].
Qed.
End Qb6y.

Module QcfF.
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
Import alignment.
Import panLang.
Import Qaw Qit Qas QT Qzy QyY QU Qd5 Qbn QQ Qab QcT QJ QaY Qwm QUP Qdw Qhg QRV QEh Qad Qbk QaS Qwx Qdp.
Import Qam Qac.
Import QbiK Qbp5 QaQ Qhq Qae.
Open Scope N_scope.

Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem history_commit_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
forall watch,((exists region size,owns region size /\contained_word region size watch /\w2n arr+128<=w2n region) \/
scratchStart<=w2n watch) ->
(forall u v value,reached commit en clear_storage u ->reg u ->caller_table_links u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
(reg v /\caller_table_links v) /\memory v watch=memory u watch) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->(reg t /\caller_table_links t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room (J & Cap) Geo watch Watch Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s /\caller_table_links s) /\memory s watch=memory en watch).
refine(observed_commit_return en t P ret Map Run _ _ _ (conj (conj Init Links) eq_refl)).
- intros s z E ((R & W) & Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s z E W).
- intros s z Ms Data Dom Byte ((R & W) & Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W).
- intros b u v value Kind At Eval ((R & W) & Kept).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(runtime_tables_with_packet u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction u bs tx msg fence first owns base Base (proj1 R)))as Layout.
destruct Kind as[->| ->].
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(commit_jset_operands en u tx Code At Ts)as(tab & arg & val & _ & Slot & Tab & Key0 & Value).
pose proof(modify_state_commit_journal_key en u key Code Key At)as Ku.
change(has_word u(strlit "key")key)in Ku.
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code At)as Bind.
assert(Names:creation_journal_names u log).
{ split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(payment_mutable_jset u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns commit_account_spec tab key val value
(path_mapped _ _ _ _ Map At) Base Names Geo ltac:(unfold tx_rows,commit_account_spec;cbn[List.In];tauto)
ltac:(unfold commit_account_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
destruct Watch as[(region & size & Held & Piece & Above)|High].
* rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(_ & JB & BA & _);destruct Piece;lia].
* destruct Geo as(Lo & Hi & Arr & Tx & _).
exact(eq_trans(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first value watch Map Layout Lo ltac:(lia)
(proj1 Names)(proj2 Names) At Eval High)Kept).
+ destruct(Clear u v value At R W Eval ltac:(lia))as(New & Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End QcfF.

Module Qdzk.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qacz Qaw Qb7 QfZ QbG Qas QT Qd7 QU Qbdp Q1n Q8n Qbly Qax Qbn Qap Qaq QbSW QaV QaK Qak Qbr QQ Qcc QqG Qbi QKD QpH Qab Qai QcT QGK Qct Qaf QJ QP5 QRM Qdw QgP Qaa QN QG Q5M QdJ Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Parameters.
Import QrJ Q8v Q33.
Theorem history_getter_protected input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start getter en ->reached QG.entry_call start getter en ->
(exists fp sp,FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
setter_protected en mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root (fp & sp & Fp & Sp & Le) Run Time Room Sub Addr Operand Init top Top.
rewrite Top in Sp;injection Sp as <-.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Ce.
assert(M:mapped en)by exact(path_mapped _ _ _ _ (conj C(declaration_domain guestAst _ s0 D)) Root).
split.
- intros a High Above.
assert(Order:scratch_order(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
exact(output_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root (fun x At=>getter_witness_order en x _ Ce Order At) High Run Time Room Sub Addr Operand Init).
- split.
+ intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
* rewrite Top;exact(get_account_returns_scratch en mid top val M Top Run).
* apply(get_account_frame_keys en mid _ Ce Run);cbn in I;intuition congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low A;exact(get_account_heap_grows en mid low val Ce A Run).
Qed.
End Qdzk.

Module Qazk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qas Qlf QT QaW QU Qd5 Qbn Qap Qak QQ Qab Qai QcT QJ Qb6y QcfF Qdzk QP7 QQR QrJ Qdw Qaa QN QG Qaz QdJ Qdp.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate guest_table guestAst.

Definition history_keys {F}(x y:state 64 F):=
forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Definition history_order {F}(x:state 64 F)(watch:word 64):=
exists fp sp,FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp /\w2n sp<=w2n watch.

Lemma commit_journal_keys {F} b (x y:state 64 F) v:
b=function_body guestFn_modify_state_commit \/b=function_body guestFn_jset ->
code x=guest_table ->evaluate(b,x)=(Some(panSem.Return v),y) ->history_keys x y.
Proof.
intros Kind C Run k I.
refine(full_globals_sound k _ (preserves_key_sound k 14)b _ x y _ C Run).
destruct Kind as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\caller_table_links s).

Definition history_protected_accounts:=
forall wide:word 64->N->Prop,(forall b l,owns b l ->wide b l) ->
forall body x out v key,(body=function_body guestFn_get_account \/body=function_body guestFn_modify_state_commit) ->
reached root entry body x ->has_word x(strlit "addr")key ->owned_query 20 wide key ->
Good wide x ->evaluate(body,x)=(Some(panSem.Return v),out) ->lower<=clock out ->
history_order x watch ->Good wide out /\history_keys x out /\memory out watch=memory x watch.

End Updates.

Theorem history_accounts_high input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->under_output start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall watch,scratchStart<=w2n watch ->
history_protected_accounts root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room watch High.
intros wide More body x out v key Kind Get Name Query (R & Prev) Run Time (fp & sp & Fp & Sp & Le & Top).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->wide b n)
by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
pose proof(commit_journal_keys _ x out v (or_introl eq_refl) (proj1(path_mapped _ _ _ _ M To)) Run)as Keys.
refine ((fun H:(_ /\memory out watch=memory x watch)=>conj(proj1 H)(conj Keys(proj2 H))) _).
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To) Name Query Sub Room Names Geo watch (or_intror High) _ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0 & Out & Sub0).
destruct(output_storage_key_binding input ctxt s0 k out0 _ u D Out (reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(creation_journal_reached root entry _ u log (proj1 M) Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU) Sub Room Ju Geo Buf0 KeyEnd watch (or_intror High) Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:under_output start (function_body guestFn_get_account)x).
{ destruct Packet as(out0 & Out & Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia) Room Sub (ex_intro _ key(conj Name Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) x lower bs tx msg fence first wide key (path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R Prev).
- destruct(history_getter_protected input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v key
D U P Nib Sponge Bl Arr Floor O To (ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Le)))) Run Time Room Sub Name Query R sp Sp)
as(Keep & Keys & _).
exact(conj Keys(Keep watch High Top)).
Qed.
End Qazk.

Module QWg.
Import Qgu Qb1 QbF Qag.
Import QdZ Qan QbC Qgc QZ0 QeM.
Import QSB QGY QH6 QKL Qa7 QZK Qbfo Qbfm Q0E Q0q Qbfn Qvx QI0.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).

Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


 
Definition light_call f :=
bool_decide(f=strlit "set_retdata") || bool_decide(f=strlit "rollback_child_access") ||
bool_decide(f=strlit "incorporate_child_on_success").
Lemma other_light f:finish_allow f=true ->classify_finish f=finish_other ->
f<>strlit "state_restore" ->f<>strlit "create_finish" ->light_call f=true.
Proof.
assert(Test:List.forallb (fun g=>match classify_finish g with
|finish_other=>bool_decide(g=strlit "state_restore") || bool_decide(g=strlit "create_finish") || light_call g
|_=>true end) finish_names=true)by(vm_compute;reflexivity).
unfold finish_allow;rewrite List.existsb_exists;rewrite List.forallb_forall in Test.
intros (g & In & E) Class A B;apply bool_decide_spec in E;subst g.
specialize(Test f In);rewrite Class in Test.
apply orb_true_iff in Test as[T|T];[|exact T].
apply orb_true_iff in T as[T|T];apply bool_decide_spec in T;contradiction.
Qed.

Definition light_writers(en:state 64 HostMemory.HostMemory) lower :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach QcX.finish_body en site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->G call ->
match classify_finish f with
|finish_other=>light_call f=true ->forall ev,active_child x ev ->
if bool_decide(f=strlit "set_retdata") then
args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
registered_return_buffer bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev
else if bool_decide(f=strlit "rollback_child_access") then
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
payment_rollback_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z
else ~empty_merge_input call ev ->payment_merge_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call
|finish_stack=>forall ev,active_child x ev ->writable_stack x ev
|finish_copy=>finish_copy_layout x args
|_=>True end.

Lemma light_sound start pre a ep en lower:
mapped a ->state_frame pre=state_frame a ->banked_buffer_head start pre ->
epilogue_protected a ep ->eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->
mapped en ->light_writers en lower ->
payment_finish_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros Ma Same Bank Protected Kind Entry M Sites.
pose proof(epilogue_trans pre a en(epilogue_frame pre a(eq_sym Same))
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as Through.
destruct(selected_parent start pre ep en Bank Kind Entry Through)
as(child & rec & parent & prev & kind & pm & rest & Chain & Link & _ & Fc & _ & _ & _ & Fp & _ & Act & Cur & Par & _).
intros site f args x body ls rt r z Pick Lex Here Enter call Eval End Time.
destruct(finish_frame_lexical en x site child rec parent(proj1 M) Act Cur Par Fc Fp Lex)as(ev & Ev & Fr).
pose proof(Sites site f args x body ls rt r z Pick Lex Here Enter Eval End Time)as Site.
unfold finish_layout;destruct(classify_finish f)eqn:Class;try exact Logic.I.
- intro R;exists ev;exact(conj Ev(conj Fr(Site R ev Ev))).
- exact Site.
- intros Diff No;pose proof(other_light f Pick Class Diff No)as Allowed.
unfold payment_other_finish.
pose proof(fun R=>Site R Allowed ev Ev)as S.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+ intros R;exists ev;exact(conj Ev(conj Fr(S R))).
+ destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Undo.
* intros Snap R;exact(S R Snap).
* unfold light_call in Allowed;rewrite Ret,Undo in Allowed;cbn in Allowed;rewrite Allowed.
intros R;exists ev;exact(conj Ev(conj Fr(S R))).
Qed.

Definition light_inputs (start s ep:state 64 HostMemory.HostMemory) lower :=
forall pre,live_history L s pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached child_arm ep QcX.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) QcX.finish_body en ->state_frame en=state_frame ep ->
epilogue_protected pre en ->mapped en ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
light_writers en lower /\driver_stack_placed z.

Lemma light_inputs_sound start s a ep lower:
mapped s ->reached driver s frame_finish_select a ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall u,payment_origin L s u lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first u frames) ->
payment_origin L s a lower ->L a ->evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->light_inputs start s ep lower ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M At Geo Heads Stored Origin Live Epi Kind Inputs en r z Here Edge Entry Run End Time Ge.
destruct(Stored a Origin)as(frames & Head).
destruct Origin as(pre & Past & On & Cut & Same & Hist).
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(Heads pre Hist On Cut)as Ready.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor
Ma Geo (proj2(proj1 Live)) Head Epi)as(_ & Protected & _).
pose proof(epilogue_trans pre a en(epilogue_frame pre a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as Through.
pose proof(path_mapped _ _ _ _ (mapped_preserved _ _ _ _ Epi Ma) Here)as Men.
destruct(Inputs pre Hist On Cut Ready en r z Here Edge Entry Through Men Run End Time Ge)as(Writers & Stack).
exact(conj(light_sound start pre a ep en lower Ma (eq_sym Same) (proj1(proj1 Ready)) Protected Kind Entry Men Writers) Stack).
Qed.
End Driver.
End QWg.

Module QbBb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJl QKL Qa7 QxW QdS QAl Qdy Ql8 QjD Qrh QnI QsO Qnz Qwu QY QmE Qaq QaK Qan QdP QdZ QQ Qct QbM Qad QN QT QJ Ql5 QU Qab Qaa Qci QbE QgD.
Import QNo QaZ QzB QyB Qac.

Import QLU QUY Qt9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Q7t Q8I Q1V.
Import mlstring.
Import ListNotations.

Lemma failed_zero_capacity {F}(ds a b c:state 64 F) parent ev:
mapped ds ->active_child ds parent ->frame_record parent ->gas_cell ds parent 216=panSem.Word(n2w 0) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent ->
evaluate(child_merge_call,a)=(None,b) ->evaluate(refund_if_charged,b)=(None,c) ->
active_child c ev ->gas_cell c ev 216=panSem.Word(n2w 0).
Proof.
intros M A Fr Zero Roll Keep Merge Refund Ev.
assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
pose proof(pre_keys rollback_child_call _ _ _(proj1 M) ltac:(cbn;tauto) Roll)as Ka.
pose proof(pre_keys failed_accounting _ _ _(proj1 Ma) ltac:(cbn;tauto) Acc)as Kc.
pose proof(accounting_parent_fields a c parent None(proj1 Ma)(kept_active _ _ _ Ka A) Fr Acc)as Pc.
pose proof(kept_active _ _ _(keys_trans _ _ _ Ka Kc) A)as E.
unfold active_child in E,Ev;rewrite E in Ev;injection Ev as <-.
rewrite(Pc 216 ltac:(cbn;tauto)),(Keep 216 ltac:(cbn;tauto));exact Zero.
Qed.

 
Lemma nonliteral_capacity {F}(fin x:state 64 F) site args rec parent ev:
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell fin rec 0=panSem.Word parent ->frame_record parent ->
gas_cell fin parent 216=panSem.Word(n2w 0) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)fin site x ->calls_here site(strlit "set_retdata")args ->
active_child x ev ->args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
gas_cell x ev 216=panSem.Word(n2w 0).
Proof.
intros M Cur Word Fr Zero Roll Merge Creation CRoll At Here Ev Nonliteral.
destruct(finish_retdata_message_reach fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & Pre)].
- destruct(finish_retdata_creation fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Pre).
destruct Pre as[(a & b & c & Ea & Eb & Ec & -> & Hq)|(a & Ea & -> & Hq)].
+ pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Ms.
refine(failed_zero_capacity (set_var(strlit "empty")v ds) a b c parent ev
(conj(proj1 Ms)(proj2 Ms)) (F7 rec parent Cur Word) Fr _ Ea (CRoll ds v a F5 Ea) Eb Ec Ev).
change(gas_cell ds parent 216=panSem.Word(n2w 0));unfold gas_cell;rewrite F6;exact(Creation sn mid F1 F2 F3 F4).
+ rewrite Hq,creation_set_retdata_shape in Here;destruct Here as(_ & <-);contradiction.
- pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Md.
assert(Z:gas_cell ds parent 216=panSem.Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact Zero).
destruct Pre as[(a & b & c & Ea & Eb & Ec & -> & Hq)|(a & Ea & Pa & -> & Hq)].
+ exact(failed_zero_capacity ds a b c parent ev Md(EvF rec parent Cur Word) Fr Z Ea(Roll ds a Pds Mem Ea)Eb Ec Ev).
+ pose proof(pre_keys incorporate_success_call _ _ _(proj1 Md) ltac:(cbn;tauto) Ea)as Ka.
pose proof(kept_active ds a parent Ka(EvF rec parent Cur Word))as E.
unfold active_child in E,Ev;rewrite E in Ev;injection Ev as <-.
rewrite(Merge ds a Pds Mem Ea 216 ltac:(cbn;tauto));exact Z.
Qed.
End QbBb.

Module Qb6z.
Import Qgu Qb1 QbF Qag.
Import QdZ Qan QbC Qgc QZ0 QeM.
Import QSB QGY QH6 QKL Qa7 QZK Qbfo Qbfm Q0E Q0q Qbfn Qvx QI0.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import QWg QbBb QC0 QR8 QUY QzB QKj Qa4u QqB Qaev Qd7 Qai Qae Qak QdP.
Local Opaque guestAst.

Import extra.
Import QyB Q6B QAJ QnI Qbg QEc QbP Qgh.
Local Opaque guestAst.
Lemma rollback_site_operand(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args:
finish_entry_facts fin child rec parent prev ->
lreach QcX.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
extra.OPT_MMAP(eval x)args=Some[ValWord child] /\rollback_ready x child /\
active_child x parent /\(memory x=memory fin \/exists sn mid,
lreach QcX.finish_body fin creation_finish_prefix sn /\state_frame sn=state_frame fin /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\memory x=memory mid).
Proof.
intros Facts At Here.
destruct Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38).
rename H1 into M,H2 into Ev,H36 into ReadyFin,H37 into ReadyC.
destruct(finish_rollback_message_reach fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & -> & Hq)].
- destruct(finish_rollback_creation fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & -> & Hq).
rewrite Hq in Here;unfold rollback_child_call,unary_statement in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite F2;exact(proj1 M)).
assert(Rx:rollback_ready(set_var(strlit "empty")v ds)child).
{ apply(rollback_ready_frame mid _ child).
- exact F6.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(state_frame sn)=ordinaryDomain);rewrite F2;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(mapped_preserved _ _ _ _ F4 Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ F5)),(evaluated_byte_order _ _ _ _ F4).
change(be fin=be(state_frame sn));rewrite F2;reflexivity.
- exact(ReadyC sn mid F1 F2 F4). }
refine(conj Args(conj Rx(conj(F7 rec parent H3 H5)(or_intror _))));exists sn,mid;auto.
- rewrite Hq in Here;unfold rollback_child_call,unary_statement in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(dispatch_child fin ds Pds),Ev;reflexivity).
assert(Rd:rollback_ready ds child)by(apply(rollback_ready_frame fin ds child Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ Pds))|exact ReadyFin]).
exact(conj Args(conj Rd(conj(EvF rec parent H3 H5)(or_introl Mem)))).

Qed.

Lemma rollback_site_rows(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt:
finish_entry_facts fin child rec parent prev ->
lreach QcX.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
has_word call(strlit "child")child /\active_child x parent /\
exists hp ac sk,child_access_rows call hp child ac sk /\w2n hp<=w2n child.
Proof.
intros Facts At Here Enter call Diff.
destruct(rollback_site_operand fin x child rec parent prev site args Facts At Here)as(Args & Ready & Active & _).
destruct Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct Enter as(vs & A0 & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP guest_table(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & ->).
rewrite A0 in Args;injection Args as Hm;subst m.
assert(Ch:has_word call(strlit "child")child)by exact Lm.
refine(conj Ch(conj Active _)).
destruct(rollback_ready_frame x call child eq_refl eq_refl eq_refl Ready)as[Snap|Rows];[|exact Rows].
exfalso;apply Diff;exists child;exact(conj Ch Snap).
Qed.
End Qb6z.

Module QaZw.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 QaS QaX QaQ.
Import QkL QiJ Qil.
Import QgZ.
Import Qads Qdh QIl QagG QhT Qde Qcr.
Import Qdq.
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
Import alignment.
Import Qcw Qaw Qim QPr Qby Qas QhT QfI QT QaW QU Qde Qv6 Qre QgZ QoW QiL QQ QqW QadM Qac QaQ2 QbHI QbMi QHq Qdw Qia QkB QkA QaQ QN Qam Qar Qad QaX.
Import Qds QjV QBp.
Import Qbj Qdq Qaro QkC QaH QiI Qd5 Qaz Qae.
Import QlA QaE.
Import QbL QbV QiB QTe.

Import Qii Qr1 Qil.
Open Scope N_scope.
 
Theorem frozen_cold_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->

history_frozen s dir ceiling more others zs ix ->
(forall b len,directory_read_piece s hp dir more others zs b len \/instance_segments ix b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & os & fs & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway)
(Ptr & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds) Cold Stop Grow Accounts Key Dom Byte (m & Alt & AltLimit & Id & Live) Keep.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Full:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
assert(EqB:os=old).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }

pose proof(proj1 Alt)as A;unfold heap_ptr_at in A;rewrite Ptr in A;injection A as <-.
assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in Id;now injection Id. }
subst ix.
pose proof(history_protected_meet parts records others zones)as Shrink.
set(common:=fun v=>records v /\others v).
pose proof(history_directory_meet s hp dir parts records zones more others zs Dir Alt)as Both.
assert(Pieces:forall b len,directory_read_piece s hp dir parts common zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len P;apply Keep;left.
apply(directory_read_piece_origin s s hp hp dir more parts others zs Alt (fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
- now left.
- right;left;auto.
- right;right;exists v,k;auto. }
pose proof(catalog_directory_piece_frame s t hp top dir parts parts common zones Both M Dom Byte Stop Grow (or_introl eq_refl)Accounts Pieces)as Dt.
exists top,parts,common,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact(runtime_group_data_frame s t hp top _ _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
* intros r I Case;refine(joint_ready_frame s t hp top r _ Grow Dom Byte (fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Cold;right;left.
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.

* split;[intros r I b len P;exact(Shrink b len (Sep r I b len P))|].
split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(joint_ready_frame s t hp top index Ready Grow Dom Byte (fun b len a S=>Keep b len(or_intror S)a)).
-- split;[exact Apart|split;[exact Scratch|split]].
++ intros b len P;exact(Shrink b len (Safe b len P)).
++ split.
** destruct Floor as(L & R & Z);split;[exact L|split].
--- intros ad [AA _];exact(R ad AA).
--- intros ad k b len [AA _];exact(Z ad k b len AA).
** split;[exact(N.le_trans _ _ _ Bound Grow)|split].
--- destruct Regions as(C & D & E & G & I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
--- exact(conj(Shrink _ _ Registered)IndexAway).
Qed.
End QaZw.

Module Qc0u.
Import QU Qaq Qgh Qc5 Qae.
Import Qr1 QaZw QaE.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qa3 QY QT QaW QZ Qdh QQ Qa9E QaN QbL Q0q Qdw Qads QN Qam Qar QaF QaJ Qad Qgo Qbe QaS Qd4 Qb2 Qdp.
Open Scope N_scope.

Import QaIa.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Theorem frozen_access_rollback z rv ch h ac sk:
mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
has_word call(strlit "child")ch ->frame_record ch ->
child_access_rows call h ch ac sk ->child_message_links call ch msg ->
covered_reads dir lo ceiling owns call ->
evaluate(function_body guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->
reg call /\caller_table_links call ->reg z /\caller_table_links z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links (p & parts & records & zones & ix & Ptr & Frozen & Span) Run ((Tables & Catalog) & Prev).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)call)as(k & Work).
destruct(owned_access_rollback call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)
as(_ & Post & Keep & _ & hp & old & fresh & Layout & Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ call z _ (proj1 M) Run);vm_compute;reflexivity. }
split;[split;[exact Post|]|exact(payment_cold_links call z bs tx msg fence first hp old fresh [ac;sk] owns Layout Cold Keys Dom Byte Prev)].
pose proof(proj1 Layout)as HP;unfold heap_ptr_at in Ptr,HP;rewrite HP in Ptr;injection Ptr as <-.
refine(frozen_cold_catalog call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh [ac;sk]
ceiling parts records zones ix M Catalog Layout Cold _ (N.le_refl _) (Keys _) (Keys _) Dom Byte Frozen _).
- unfold heap_ptr_at;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End Qc0u.

Module Qdzl.
Import QdM.
Import Qgu Qb1 QbF Qag.
Import QdZ Qan QbC Qgc QZ0 QeM.
Import QSB QGY QH6 QKL Qa7 QZK Qbfo Qbfm Q0E Q0q Qbfn Qvx QI0.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import QWg QbBb QC0 QR8 QUY QzB QKj Qa4u QqB Qaev Qd7 Qai Qae Qak QdP.
Local Opaque guestAst.

Import extra.
Import QyB Q6B QAJ QnI Qbg QEc QbP Qgh.
Local Opaque guestAst.

Import Qb6z Qc0u Qc5 Qgh.
Section Rollback.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Theorem history_rollback_changed(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r z:
finish_entry_facts fin child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
child_message_links fin child msg ->
lreach QcX.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->G call ->
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
(forall sn mid,lreach QcX.finish_body fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
memory x=memory mid ->child_message_links mid child msg) ->
covered_reads dir (w2n arr+128) (w2n tx) owns call ->
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,has_word call(strlit "child")kid /\frame_record kid /\
child_access_rows call h kid ac sk /\child_message_links call kid msg /\G z.
Proof.
intros Facts Cover Links At Here Enter call Body End R Diff Creation Reads.
destruct(rollback_site_rows fin x child rec parent prev site args body ls rt Facts At Here Enter Diff)as(Ch & _ & h & ac & sk & Rows & _).
destruct(rollback_site_operand fin x child rec parent prev site args Facts At Here)as(_ & _ & _ & Source).
destruct Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & _ & _ & _ & _ & Fr & _).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(L:child_message_links call child msg).
{ destruct Source as[Same|(sn & mid & Path & Eq & Local & Run & Same)].
- exact(child_message_links_frame fin call child msg Same Links).
- exact(child_message_links_frame mid call child msg Same (Creation sn mid Path Eq Local Run Same)). }
split;[exact Bs|split;[exact Tx|split;[exact Msg|]]].
exists child,h,ac,sk;split;[exact Ch|split;[exact Fr|split;[exact Rows|split;[exact L|]]]].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(frozen_access_rollback call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns (w2n arr+128) (w2n tx) z rv child h ac sk Mx Bs Tx Msg Ch Fr Rows L Reads Body R).
Qed.
End Rollback.
End Qdzl.

Module QcFv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJl QKL Qa7 QxW QdS QAl Qdy Ql8 QjD Qrh QsO Qnz Qwu QY QmE Qaq QaK Qan QdP QdZ QQ Qct QbM Qad QN QT QJ Ql5 QU Qab Qaa Qci QbE QgD.
Import QNo QaZ QzB QyB Qac.


Import Q7t QLU QUY Qt9 QnI.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma rollback_creation_failed {F}(e u:state 64 F) q args child:
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "rollback_child_access")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
gas_cell u child 160<>panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(dispatch_unique e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.

lazymatch type of P with lreach _ _ _ ?d=>
assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(dispatch_child e d P);exact Active)
end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
lazymatch type of ATest with eval ?y _=_ =>
assert(K:has_word y(strlit "child")child)by
(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);
change(eval y(Cmp asm.NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;
cbn[eval]in ATest;
destruct(eval y(child_gas_load 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;
pose proof(read_cell_word _ _ _ _ (QU.increment_eval y _ _ (n2w 160) K) E)as W
end.
intro Zero;unfold gas_cell in Zero;rewrite Zero in W;injection W as <-.
injection ATest as <-;vm_compute in Failed;discriminate.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End QcFv.

Module QalO.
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
Import Qakd Qake Q5D Qakc Q1L Q7x Qas Qc5 QAJ QY QT Qt9 QQP QU Qwu QZ Qaq QaK Qcq Qmg Qp9 QQ QnI QaN QN QaF QbD QhV QFe QQk QLN.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Import Qb2 QwC QKc Qgh Qac.
Theorem debit_rollback {F}(s u z:state 64 F) child parent previous k bs pl rows n bo arr tx log builder msg fence first:
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(rollback_child_call,u)=(None,z) ->source_work statement_steps rollback_child_call u=Some k ->
indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\
forall a,scratchStart<=w2n a ->memory z a=memory s a.
Proof.
intros (_ & (ev & rec & a & b & Fc & _ & _ & (Ev & _) & _ & (floor & Rows) & Links) & _)
Ch Fp Low Gap M Name Active Buf Valid View Call W.
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Mem:memory u=memory s)by exact(f_equal (fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:child_access_rows u floor child a b).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u floor a Mem Dom Byte Ra)(conj(truncate_row_data s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(child_message_links_frame s u child msg Mem Links)as Lu.
destruct(changed_rollback_valid_index u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first
M Name Fc Fp Ru Lu Active Valid Call)as(Post & Vz).
split;[exact Post|split;[exact Vz|]].
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Active))as(hp & old & fresh & warm & L).
destruct(changed_rollback_indexed_layout u z child floor a b k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
M Name Fc Ru Lu L Call W)as(_ & _ & Keep).
pose proof(proj1 L)as(_ & _ & Limit & _);change(w2n hp<=scratchStart)in Limit.
intros addr Hi;rewrite Keep by lia;now rewrite Mem.
Qed.

Theorem history_failed_debit (s u t:state 64 HostMemory.HostMemory) child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
w2n child+280<=w2n parent ->
spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf Bank Zero View Run Flow Above.
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(debit_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap M Name Active Buf Valid View Roll W)as(Ia & Va & High).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(failed_accounting_index a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(accounting_valid_buffer a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account)as Vc.
pose proof(mapped_preserved _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:gas_cell c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->gas_cell c parent i=gas_cell u parent i).
{ intros i I;unfold gas_cell;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Word:forall q,scratchStart<=w2n q ->outside_refund parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i J;unfold gas_cell;apply Word.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }

destruct(result_meter bs pl rows n bo arr tx log builder msg fence first c t failed_message_result parent previous r
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC End Flow)as(Len & Pay).
rewrite Pay.
assert(Na:has_word a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return u a _ _ (Var Local(strlit "child")) child _ Fn Name Roll)as(ret & last & Body & ->);exact Name. }
assert(Keep:forall p,frame_record p -> spendable a p=spendable u p).
{ intros p (Lo & Hi & _);change(w2n p+280<=2965299200)in Hi.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(failed_repayment_meter a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite (Keep parent Fr),(Keep child Fc)in H.
Qed.
End QalO.

Module Qal8.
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
Import Qas Qc5 QY QU Qnz QZ Qaq QaK Ql5 Qcq QaG Qmg Qp9 QKc QQ Q6f QsO QnI Qagg QaN QzB QJ QbE QVm QN QLM QaF QgD Q1V Qr5 QQk Qczt QLN.
Import QalO.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem history_output_range {F}(s u v:state 64 F) child parent previous rec p bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n child+280<=w2n parent ->
owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->has_word u(strlit "out_size")(load_table(memory s)rec 80) ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(None,v) ->
w2n child+280<=w2n previous ->placed_frame_buffer s parent ->
selected_output_range v scratchStart(w2n previous).
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf SO View Above Sites Hoff Hsize Which Arm Ahead Original.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero & _ & Win).
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)
by(left;unfold gas_cell;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=rollback_child_call \/f=incorporate_success_call) ->evaluate(f,u)=(None,z) ->
indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\parent_memory_preserved u z parent).
{ intros f z Case Run.
assert(Post:indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\
(forall i,buffer_offset i ->gas_cell z parent i=gas_cell u parent i)).
{ destruct Case as[->| ->].
- destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(debit_rollback s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap M Name Active Buf Valid View Run W)as(Iz & Vz & High).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold gas_cell;rewrite Mem;apply High;destruct Off as[->|[->| ->]];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Active))as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout u z child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
M Fr Above Name (proj1 Active) L (Sites _ _ _ _ L) Run)as(top & _ & New & St & Fields & _).
pose proof(conj St (proj2 New))as Iz.
split;[exact Iz|split].
+ left;rewrite Fields by(unfold success_parent_fields;cbn;tauto);unfold gas_cell;rewrite Mem;exact Zero.
+ intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold success_parent_fields;cbn;tauto. }
destruct Post as(Iz & Vz & B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(buffer_fields_transfer u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M) ltac:(destruct Case as[->| ->];cbn;tauto) Run _ (or_introl eq_refl)). }
destruct(message_arm_parent_memory u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm (or_introl eq_refl))as(Fields & Transfer).
assert(Pair:indexed_stack_state v parent previous bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(valid_message_arm p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name (reached_root _ _) Active Valid _ Arm (or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto) Run)as(A & B & _);auto. }
destruct Pair as(((Ev & Cur & Emp & StackP) & Handles) & Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(frame_slot_sound key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
refine(arm_exit_copy_range v parent previous (load_table(memory s)rec 80) (load_table(memory s)rec 72)
(mapped_preserved _ _ _ _ Arm M) Fr Ev _ _ _ _).
- unfold buffer_below_rec,load_table;unfold gas_cell in Fields.
rewrite !Fields by(unfold buffer_offset;auto);rewrite Mem.
destruct Original as(fp & Fp & Lo & Room & End).
destruct Joint as(_ & (e & rr & aa & ak & _ & _ & _ & (Ac & _ & _ & Stack0) & _) & _).
unfold active_child in Ac,Ch;rewrite Ch in Ac;injection Ac as <-.
destruct Stack0 as(base & sp & cap & cursor & top & _ & _ & _ & _ & _ & _ & _ & _ & Fc & _ & Ct & Bound).
rewrite Fp in Fc;injection Fc as <-.
exact(conj Lo(conj Room(N.le_trans _ _ (w2n previous) End ltac:(lia)))).
- unfold has_word;rewrite Words by auto;exact Hsize.
- unfold has_word;rewrite Words by auto;exact Hoff.
- destruct Win as[Z|Fit];[now left|right;right].
unfold load_table;unfold gas_cell in Fields;rewrite Fields by(unfold buffer_offset;auto);rewrite Mem;exact Fit.
Qed.
End Qal8.

Module Qal9.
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
Import Qai1 Qake Q1L Q7x Q25 Qas QY Qt9 QU Qwu Qrh Qnz Qaq Qih Qmg QKc QQ QsO Qagg QNG Qhf QN QhV Q1V.
Import Qalq QacV QNj QbD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_returned_debit (u v:state 64 HostMemory.HostMemory) child parent previous o tail
bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->
((tail=cleanup_result /\gas_cell u parent 216=Word(n2w 0)) \/tail=create_success_tail) ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Seq incorporate_success_call tail,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Cases Cu Pu Logs Fu Site Arm Ok.
destruct(cleanup_step_then incorporate_success_call tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch (proj1 Iu) L (Site _ _ _ _ L) Succ)as(top & _ & New & St & Fields & _).
assert(Ic:indexed_stack_state c parent previous bs pl rows n bo arr tx log builder msg fence first)
by exact(conj St (proj2 New)).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(successful_repayment_meter u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
destruct Cases as[(-> & Zero)| ->].
- assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
destruct(result_meter bs pl rows n bo arr tx log builder msg fence first c v cleanup_result parent previous o
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ Mu) Fr Low Gap Bc Ic ZeroC Tail Ok)as(_ & Same).
now rewrite Same.
- pose proof(creation_result_slots c v parent previous o (mapped_preserved _ _ _ _ Succ Mu)
Fr St Low Gap Bc Tail Ok)as Slots.
unfold spendable,cell_nat in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End Qal9.

Module Qak7.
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
Import QN Qaq Qc5 Qp9 Qcq Qct.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QaH QasU Qgh QY QwC QkC QbE QbL Qad Qaw Qar Q21.
Import QxZ.
Lemma rejoin_history_reads {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
beacon_reads s bs tx msg ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
joint_live bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables (Cache & Idx & Aa & Ak) Fr Low Gap St Buf Links.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & Bt & Tf & Fm & _ & _ & _ & _ & _ & _ & W & Group & _).
split.
{ refine(handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Tables _).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
exists bs,tx;auto. }
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_ & WordA) & Wa & _);change(gas_cell s msg 152=Word(table_address a))in WordA.
destruct BindB as((_ & WordB) & Wb & _);change(gas_cell s msg 160=Word(table_address b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' & Sa & Ta);destruct(Ak hp H)as(b' & Sb & Tb).
assert(a'=a)by(apply(reusable_address_unique s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(reusable_address_unique s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:load_table(memory s)msg 152=table_address a)by(change(theWord(gas_cell s msg 152)=table_address a);now rewrite WordA).
assert(B:load_table(memory s)msg 160=table_address b)by(change(theWord(gas_cell s msg 160)=table_address b);now rewrite WordB).
assert(Apart:a<>b)by(intro Same;subst b;change(table_bytes a=20)in Wa;change(table_bytes a=52)in Wb;lia).
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L & _);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB (fun E=>Apart(reusable_address_unique s hp hp a b RA RB E)))
(conj(older_instance_apart_child s hp a child RA Floor)(older_instance_apart_child s hp b child RB Floor))))))).
Qed.
End Qak7.

Module QaMb.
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
Import Qaw Qit QbDr QmL Qas QY QgU QU Qd5 QKR Qr7 Qre QaEj QaE QcM QoG QiL QQ Qac QpP QCl QkA QN QaJ Qdp.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem history_undo_reads {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:
let builder:=BuilderKeyBuffer buf in
mapped w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->replay_extension w u bs tx msg.
Proof.
intros builder Mw LiveW Guard Nz B.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & (h & os & fs & ws & Lay) & _ & Ext & Cv).
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
refine(replay_trans w fin u bs tx msg _ (replay_frame fin u bs tx msg FrU)).
intro R.
refine(beacon_replay_reads w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- assert(Mem:memory en=memory w)by exact(f_equal (@memory _ _)FrEn).
destruct Known as[(off & I & _ & Sl)|[Eq|Rg]].
+ left;exists off;split;[cbn in I|-*;tauto|unfold gas_cell;rewrite Mem;exact Sl].
+ pose proof LiveW as(_ & _ & _ & _ & (hp1 & outer1 & members1 & _ & _ & Id & (_ & Slot & _) & _) & _).
left;exists 32;split;[cbn;auto|unfold gas_cell;rewrite Mem,Eq,<-Id;exact(proj2 Slot)].
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval].
Qed.

Theorem history_undo_loop {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
replay_extension en last bs tx msg.
Proof.
intros builder M Links (Before & After & Bo & Arr & _) (rn & prior & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
enough(H:mapped last /\replay_extension en last bs tx msg)by exact(proj2 H).
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M (replay_frame en en bs tx msg eq_refl)).
- destruct IH as(Mw & Prev).
pose proof(restore_head_live_p en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(mapped_preserved _ _ _ _ B Mw)|].
exact(replay_trans en w u bs tx msg Prev
(history_undo_reads w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Live Guard Nz B)).
Qed.

Lemma history_epilogue_replay {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(QgU.epilogue_call,x)=(None,ep) ->
replay_extension x ep bs tx msg.
Proof.
intros M Bounds Links H Run.
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(replay_frame x ep bs tx msg Eq). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
refine(replay_trans x e ep bs tx msg (replay_frame x e bs tx msg Fe)
(replay_trans e last ep bs tx msg _ (replay_frame last ep bs tx msg Fl))).
exact(history_undo_loop e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds
(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))) W).
Qed.
End QaMb.

Module Q7O.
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
Import QaeW Qamg QaRF Q9t Qc1 QGm QmL Q25 QbpX Qc5 QOm Qpj QZ Qaj Qcq QaG Qp9 QE1 QkC QNG Qct QNx Qi0 QaH QG7 Qr5.
Import Qaw QkP QGL QaDX QaNu Qa0K Qgu Qas QY QgU QU Qd5 Qh3 QjD QcX Qc6 Qaq Qih Qdl QaK Qa4 QQ QcQ QzB QJ Qac Q4l QcFu QLZ QtK QaOx QbbX QaSS QYS QaOw Q1y QZF QpP Qtr Qhf QaQ QN QbD QvY Ql7 Qdp Qae.
Import QRh QdP.
Import Qit Q6D QOt QxZ Qak7 QaMb Qaz0 QNX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Section ParkedReturn.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition history_parked_entry (s:state 64 F):Prop:=
joint_live bs pl rows n bo arr tx log builder msg fence first s /\
exists child rec parent previous kind message,
startup_stack s child rec /\frame_link s rec parent previous kind message /\
w2n child+280<=w2n parent /\suspended_operand_stack s parent /\frame_record parent /\
scratchStart<=w2n previous /\w2n previous+104<=w2n parent /\
placed_frame_buffer s parent /\holds(suspended_output parent rec)(memory s) /\
reserved_chain s bs tx msg fence first [(parent,previous)] /\full_packet s parent previous /\
reserved_log s bs tx msg fence first parent.

End ParkedReturn.

Theorem history_parked (start x mid ep en:T) child rec parent prev rest kind message
bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->banked_buffer_head start x ->
return_parent x en child rec parent prev kind message rest ->
payment_packet start bs tx msg fence first x ->
receipt_journal x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first x ((child,rec)::(parent,prev)::rest) ->
state_frame mid=state_frame x ->evaluate(QgU.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->
holds(suspended_output parent rec)(memory x) ->
parked_journal en [(parent,prev)] bs pl rows n bo arr tx log buf msg fence first /\
history_parked_entry bs pl rows n bo arr tx log buf msg fence first en.
Proof.
intros M Bank (Chain & _ & _ & Fc & Rlo & Ord & Ahead & Fr & Room & _ & _ & Lk)
(Full & Floor & Own & Order) (Tables & _ & _ & _ & Warm & Core & Links & _) Geo Storage Mid Call End Out.
set(builder:=BuilderKeyBuffer buf)in *.
assert(MidM:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
pose proof(history_epilogue_replay mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
MidM Geo (caller_table_links_frame x mid Mid Links)
(storage_head_eq _ _ _ _ _ _ _ _ _ _ _ _ x mid _ Mid Storage) Call)as Rep.
pose proof(replay_trans x mid en bs tx msg (replay_frame x mid _ _ _ Mid)
(replay_trans mid ep en bs tx msg Rep(replay_frame ep en _ _ _ End)))as Replay.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _ & _ & ActiveBuf & fp & Fm & Buf).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.

assert(Above:w2n child+280<=w2n parent)by lia.
assert(Low:scratchStart<=w2n prev)by lia.
assert(Older:forall p r,List.In(p,r)rest ->frame_record p).
{ intros p r Old;exact(proj2(nested_records_above _ _ _ _ _ N p r (or_intror Old))). }
destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent prev (or_introl eq_refl))as Before.
assert(Ready:parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ destruct Storage as(_ & _ & _ & address & lo & prior & Low0 & State & Floor0 & Gap).
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own)) child rec _ Chain)as All.
refine(registered_parked x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor0 _ _).
+ refine(reserved_chain_sub _ _ _ _ _ _ _ _ All _);intros p I;now right.
+ intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_ & p & r & I & Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
split.
{ assert(All:parked_journal en ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ refine(parked_journal_end x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ Packets Links Geo Mid Call End Ready).
intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)]. }
destruct All as(Live & Sep);split;[exact Live|].
intros p q [Hit|[]];exact(Sep p q (or_introl Hit)). }
destruct(pop_epilogue_call start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia) Older Links Geo Mid Call End (fun _ _ _ _ _ _=>Ready))as(_ & _ & Pres & _ & High & Transfer).
assert(Resources:pop_resources en parent prev rest bs tx msg fence first).
{ refine(parked_resources x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & MorePackets & _) & _) & _);exact MorePackets. }
pose proof Transfer as(_ & (D0 & G0 & W0 & _) & _).
pose proof(full_packet_frame x en parent prev Before D0 G0 W0)as Packet.
destruct Resources as(C0 & Logs).
assert(C:reserved_chain en bs tx msg fence first [(parent,prev)]).
{ refine(reserved_chain_sub _ _ _ _ _ _ _ _ C0 _);intros p [Hit|[]];left;exact Hit. }
pose proof(child_has_parked_bank start x child rec parent prev rest (proj1 Full) Chain)as Bk.
pose proof(proj1 Ex)as(Act & Cur & (ew & Empty) & Pl).
pose proof(proj1(parked_stack_placement x x child parent prev rest Pl ltac:(lia) Bk(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(parked_parent_placed x fp child rec parent prev rest Fm Buf)as PB.
pose proof High as(Hi & Keys & _).
assert(Keys4:forall k,List.In k [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals en)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fc as(_ & Roof & _);lia).
assert(St:startup_stack en child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(placed_stack_kept x en child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Jx:joint_live bs pl rows n bo arr tx log builder msg fence first x).
{ split;[exact(handles_from_core x _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)|].
split;[exact Warm|exists child,rec;exact(conj Fc(conj Ord(conj(proj1 Ex) ActiveBuf)))]. }
destruct(Replay(joint_to_reads x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads & Cells).
assert(Active:child_message_links x child msg).
{ destruct Jx as(_ & (ev0 & r0 & a & b & _ & _ & _ & (Ev & _) & _ & _ & ChildLinks) & _).
unfold active_child in Ev,Act;rewrite Act in Ev;now injection Ev as <-. }
split.
- exact(rejoin_history_reads en child rec bs pl rows n bo arr tx log builder msg fence first
(Pres (message_table_regions bs pl rows n bo arr tx log builder fence first) Tables) Reads Fc Rlo Ord St
(placed_buffer_kept x en child rec Hi Keys4 Fc Rlo Top ActiveBuf)
(restored_links x en child msg Fc High Cells Active)).
- exists child,rec,parent,prev,kind,message.
refine(conj St(conj Lk(conj Above(conj _ (conj Fr(conj Low(conj Room(conj _ (conj _ (conj C(conj Packet Logs))))))))))).
+ apply suspend_placed_stack;exact(placed_stack_kept x en parent rec Hi Keys4 Fr Rlo Top PlP).
+ exact(placed_buffer_kept x en parent rec Hi Keys4 Fr Rlo Top PB).
+ exact(suspended_kept x en parent rec Hi Fr Rlo Top Out).
Qed.

Lemma parked_log_fields {F}(en:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent prev:
frame_record parent ->full_packet en parent prev ->
reserved_chain en bs tx msg fence first [(parent,prev)] ->
reserved_log en bs tx msg fence first parent ->
parent_log_owned en parent bs pl rows n bo arr tx log builder msg fence first /\log_above en parent fence.
Proof.
intros Fr Packet C Logs.
pose proof C as(owns & (hp & os & fs & ws & _ & _ & Limit & _ & _ & FM & MF & FH & _) & _).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
exact(reserved_log_facts en bs pl rows n bo arr tx log builder msg fence first parent prev Fr Packet FM FS Logs).
Qed.
End Q7O.

Module Qama.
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
Import QakD QajO Q6D Q1L Q7x QNX Q25 Qby Qas QY QcX Qih QaK Qcq Qmg QQ QE1 QafO QIO Qagg QNG Qac Qal8 Qal9 Qlp Qhf QN QeH QbD QhV QgD.
Import QalO Q7O.
Import Qnz Qrh.
Import QnI QsO Qaq Ql8 QU QbE QLM Qp9 Qct QaG Qr5 QNj QacV Qalr QajP.
Import QjA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition history_arm_ready (s:S) bs pl rows n bo arr tx log buf msg fence first child rec parent previous :=
let builder:=BuilderKeyBuffer buf in
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
startup_stack s child rec /\w2n child+280<=w2n previous /\
suspended_operand_stack s parent /\frame_record parent /\
scratchStart<=w2n previous /\w2n previous+104<=w2n parent /\
placed_frame_buffer s parent /\holds(suspended_output parent rec)(memory s) /\
reserved_chain s bs tx msg fence first [(parent,previous)] /\full_packet s parent previous /\
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first /\log_above s parent fence.

Lemma history_arm_debit (s u v:S) bs pl rows n bo arr tx log buf msg fence first
child rec parent previous arm o:
history_arm_ready s bs pl rows n bo arr tx log buf msg fence first child rec parent previous ->
((arm=failed_message_arm \/arm=returned_message_arm) ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s) ->
return_bank s parent previous ->mapped u ->has_word u(strlit "child")child ->
state_frame u=state_frame(switch_parent s parent previous) ->
(arm=failed_message_arm \/arm=returned_message_arm \/arm=successful_create_result) ->
evaluate(arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
spendable v parent<=spendable s parent+spendable s child /\
((arm=failed_message_arm \/arm=returned_message_arm) ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->
has_word u(strlit "out_size")(load_table(memory s)rec 80) ->o=None ->
selected_output_range v scratchStart(w2n previous)).
Proof.
intros (Handles & Stack & Ahead & Saved & Fr & Low & Gap & Buf & SO & Chain & Pk & Logs & Floor)
Joint Bank Mu Ch Frame Cases Arm Ok.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Above:w2n child+280<=w2n parent)by lia.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved Handles)). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as Lu.
assert(Site:Qagg.owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm Layout.
refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Lu Fu hp old fresh warm Layout (fun _=>False) _ _ _ _ _).
- intros q Hit;left;now left.
- intros q [].
- intros l d k T U0 V0 W X q [].
- intros base len Seg q []. }
assert(BankU:return_bank u parent previous).
{ apply(return_bank_frame s u parent previous);[intros;unfold gas_cell;now rewrite Mem|exact Bank]. }
split.
2:{ intros Which Off Size Eq;subst o;exact(history_output_range s u v child parent previous rec arm bs pl rows n bo arr tx log buf msg fence first
(Joint Which) (proj1 Stack) Fr Low Gap Mu Ch Iu Bu SO View Above Site Off Size Which Arm Ahead Buf). }
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
replace (spendable s parent+spendable s child) with (spendable u parent+spendable u child)
by(unfold spendable,cell_nat,gas_cell;now rewrite Mem).
destruct Cases as[->|[->| ->]].
+ exact(history_failed_debit s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
(Joint (or_introl eq_refl)) (proj1 Stack) Fr Low Gap Mu Ch Iu Bu BankU Zero View Arm Ok Above).
+ exact(history_returned_debit u v child parent previous o cleanup_result bs pl rows n bo arr tx log buf msg fence first
Mu Fr Low Gap Above Ch Iu BankU (or_introl(conj eq_refl Zero)) Cu Pu Lu Fu Site Arm Ok).
+ rewrite create_success_structure in Arm.
exact(history_returned_debit u v child parent previous o create_success_tail bs pl rows n bo arr tx log buf msg fence first
Mu Fr Low Gap Above Ch Iu BankU (or_intror eq_refl) Cu Pu Lu Fu Site Arm Ok).
Qed.

Theorem history_message_debit (before s t:S) bs pl rows n bo arr tx log buf msg fence first
child rec parent previous kind message rest result:
return_parent before s child rec parent previous kind message rest ->
kind<>n2w 2 ->return_bank s parent previous ->mapped s ->
history_parked_entry bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_body,s)=(Some result,t) ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Ready Flow Run.
pose proof Head as(C & L & _ & _ & _ & _ & Ahead & _ & _ & A & R & EnLink).
set(builder:=BuilderKeyBuffer buf)in *.
destruct Ready as(Joint & e & r & p0 & prev & k & m & Stack & Link &
Above & Saved & Fr & Low & Gap & Buf & SO & Chain & Pk & Reserve).
destruct(parked_log_fields s bs pl rows n bo arr tx log builder msg fence first p0 prev Fr Pk Chain Reserve)as(Logs & Floor).
pose proof Stack as(Ev0 & Cur0 & _);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & P16 & P40).
pose proof EnLink as(L0 & L8 & L16 & L40).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
rewrite L16 in P16;injection P16 as <-;rewrite L40 in P40;injection P40 as <-.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK (proj1(proj2 Stack))(proj1 Stack) EnLink Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(Credit:=fun z:S=>spendable z parent<=spendable s parent+spendable s child).
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
change(Credit(state_frame t));rewrite <-End;change(Credit last).
refine(meter_message_dispatch parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
- intros x y Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto.
- intros p v o Which J Arm Ok.
destruct(history_arm_debit s u v bs pl rows n bo arr tx log buf msg fence first child rec parent previous p o
(conj (proj1 Joint)(conj Stack(conj Ahead(conj Saved(conj Fr(conj Low(conj Gap(conj Buf(conj SO(conj Chain(conj Pk(conj Logs Floor))))))))))))
(fun _=>Joint) Bank Mu Ch Frame ltac:(tauto) Arm Ok)as(Pay & Range).
exact(conj Pay (Range Which Off Size)).
Qed.
End Qama.

Module QaBe.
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
Import QakD QajO Q6D Q1L Q7x QNX Q25 Qby Qas QY QcX Qih QaK Qcq Qmg QQ QE1 QafO QIO Qagg QNG Qac Qal8 Qal9 Qlp Qhf QN QeH QbD QhV QgD.
Import QalO Q7O.
Import Qnz Qrh.
Import QnI QsO Qaq Ql8 QU QbE QLM Qp9 Qct QaG Qr5 QNj QacV Qalr QajP.
Import QJ Qama Qakb QjD Qaf9 QcP Qab.
Import Q9t Q0r QZ8 Qc1 QGm QmL Qc5 QZ Qaw Qc6 Qak7 QaaT Qi0.
Import Q0t QaeM Qaal Q3p QafP QV1.
Import Qaz Qdp QjA QLx QxZ QaJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition deposit_reads (s mid:S) bs tx msg child :=
replay_extension s mid bs tx msg \/
(gas_cell mid child 160=panSem.Word(n2w 0) /\caller_table_links mid /\w2n(block_key_address bs)+59<=w2n tx).

Definition history_deposit_effect (s:S) bs tx msg fence first child rec parent prev message cut :=
forall sn mid,reached QcX.finish_body s creation_finish_prefix sn ->
state_frame sn=state_frame s ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->cut<=clock mid ->
history_deposit_frame s mid child rec parent prev [] bs tx msg fence first /\
deposit_reads s mid bs tx msg child /\
spendable mid parent+spendable mid child<=spendable s parent+spendable s child.

Definition history_deposit_credit (s:S) bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut :=
forall sn mid,reached QcX.finish_body s creation_finish_prefix sn ->
state_frame sn=state_frame s ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->cut<=clock mid ->
gas_cell mid rec 8=panSem.Word prev /\return_bank mid parent prev /\
(gas_cell mid child 160<>panSem.Word(n2w 0) ->joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first mid) /\
history_arm_ready mid bs pl rows n bo arr tx log buf msg fence first child rec parent prev /\
spendable mid parent+spendable mid child<=spendable s parent+spendable s child.

Lemma history_deposit_rejoin (before s:S) bs pl rows n bo arr tx log buf msg fence first
child rec parent prev message rest cut:
return_parent before s child rec parent prev (n2w 2) message rest ->mapped s ->return_bank s parent prev ->
history_parked_entry bs pl rows n bo arr tx log buf msg fence first s ->
history_deposit_effect s bs tx msg fence first child rec parent prev message cut ->
history_deposit_credit s bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut.
Proof.
intros (_ & _ & _ & Fc & Rlo & Rhi & Ahead & _ & _ & A & R & EnLink) M Bank
(Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Buf & SO & Chain & Full & Log)
Effect sn mid Path Eq Knd Ch Msg Body Time.
destruct(Effect sn mid Path Eq Knd Ch Msg Body Time)as((Keep & Keys & Regions & Park) & Replay & Paid).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
pose proof(regions_to_reserved s mid bs tx msg fence first Regions)as Pres.
destruct(deposit_prefix_growth s sn mid M Eq Body)as(D & Mono).
assert(Packets:forall p r,List.In(p,r)[(parent,prev)] ->
frame_record p /\w2n child+280<=w2n r /\full_packet s p r).
{ intros p r [Hit|[]];injection Hit as <- <-;auto. }
destruct(deposit_packet_frame s mid child parent prev [] bs tx msg fence first Packets
(deposit_high_from_record s mid child rec Fc ltac:(lia) Keep Keys) D Mono Regions Park)
as((_ & (_ & _ & K & _) & _) & _).
assert(Dim64:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Field:forall i,List.In i [8;16;24;32;40;168;176;232] ->
memory mid(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;destruct Fc as(L & H & _).
assert(B:i<=232)by(cbn in I;lia).
apply Keep;[rewrite frame_slot_offset by lia;lia|].
intros j J Q;apply(f_equal w2n)in Q;cbn in I,J;rewrite !frame_slot_offset in Q by lia;lia. }
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a ltac:(lia)(recovery_away child a Fc(or_intror L)))).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- destruct Pl as(base & sp & cap & fp & top & W);exists base,sp,cap,fp,top;unfold gas_cell in W|-*.
rewrite(Field 8),(Field 16),(Field 232) by(cbn;tauto).
rewrite(Keys(strlit "scratch_ptr")), (Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W. }
set(builder:=BuilderKeyBuffer buf)in *.
assert(Both:lookup_handles mid bs pl rows n bo arr tx log builder msg fence first /\
(gas_cell mid child 160<>panSem.Word(n2w 0) ->joint_live bs pl rows n bo arr tx log builder msg fence first mid)).
{ destruct Replay as[Replay|(Flag & Caller & Limit)].
2:{ pose proof(Pres (message_table_regions bs pl rows n bo arr tx log builder fence first) (proj1(proj1(proj1 Joint))))as Tables.
split;[|intros NZ;exact(False_rect _ (NZ Flag))].
split;[exact(receipt_lookup_indexes mid _ _ _ _ _ _ _ _ _ _ _ _ Tables Caller Limit)|split].
- exact(runtime_handle_order mid bs pl rows n bo arr tx log builder msg fence first Tables (Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(runtime_handle_order mid bs pl rows n bo arr tx log builder msg fence first Tables (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
destruct(Replay(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:joint_live bs pl rows n bo arr tx log builder msg fence first mid).
{ refine(rejoin_history_reads mid child rec bs pl rows n bo arr tx log builder msg fence first
(Pres (message_table_regions bs pl rows n bo arr tx log builder fence first) (proj1(proj1(proj1 Joint))))
Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-.
unfold placed_frame_buffer,load_table in B|-*.
rewrite(Field 24),(Field 32),(Field 40) by(cbn;tauto).
rewrite Keys by(cbn;tauto);exact B.
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-.
unfold child_message_links,load_table in Links|-*;unfold gas_cell in Cells.
rewrite(Field 168),(Field 176)by(cbn;tauto);rewrite !Cells by auto;exact Links. }
exact(conj(proj1 Jm)(fun _=>Jm)). }
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
assert(Rec:forall i,i<=80 ->gas_cell mid rec i=gas_cell s rec i).
{ intros i I;unfold gas_cell;apply Keep.
- destruct Fc as(_ & Roof & _);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia.
- apply(recovery_away child _ Fc);left;destruct Fc as(_ & Roof & _).
assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(Out:holds(suspended_output parent rec)(memory mid)).
{ refine(holds_local _ _ _ _ SO);intros a [(i & I & ->)|(i & I & ->)].
- apply Slot;cbn in I;lia.
- apply Rec;cbn in I;lia. }
assert(Pack:reserved_chain mid bs tx msg fence first [(parent,prev)] /\full_packet mid parent prev /\
reserved_log mid bs tx msg fence first parent).
{ destruct Chain as(owns & R0 & Seg).
split.
- exists owns;split;[exact(Pres owns R0)|].
intros q u [Hit|[]] b len T;injection Hit as <- <-.
exact(Seg parent prev (or_introl eq_refl)b len(relocated_back s mid parent prev b len Full K T)).
- split;[exact(full_packet_frame s mid parent prev Full D Mono K)|].
intros l data cap Pub Data Cap Small Heap.
destruct Full as(tab & keys & nodes & ord & max & size & stride & Tab & _).
assert(P:gas_cell s parent 88=panSem.Word l).
{ rewrite <-Pub;unfold gas_cell;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i [0;8;16] ->gas_cell mid l i=gas_cell s l i).
{ intros i I;unfold gas_cell;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B & X & T & O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
}
destruct Pack as(Cm & Pm & Lm).
destruct(parked_log_fields mid bs pl rows n bo arr tx log builder msg fence first parent prev Fr Pm Cm Lm)as(Own & Floor).
split;[rewrite Rec by lia;exact L8|].
split;[apply(return_bank_frame s mid parent prev);[intros i I;apply Slot;cbn in I;lia|exact Bank]|].
split;[exact(proj2 Both)|split;[|exact Paid]].
refine(conj (proj1 Both)(conj St(conj Ahead(conj Placed(conj Fr(conj Low(conj Gap(conj _ (conj Out(conj Cm(conj Pm(conj Own Floor)))))))))))).
unfold placed_frame_buffer,load_table in Buf|-*;unfold gas_cell in Slot.
rewrite(Slot 24),(Slot 32),(Slot 40)by lia;rewrite Keys by(cbn;tauto);exact Buf.
Qed.

Theorem history_creation_return (before s t:S) bs pl rows n bo arr tx log buf msg fence first
child rec parent prev message rest result cut:
return_parent before s child rec parent prev (n2w 2) message rest ->mapped s ->
history_deposit_credit s bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(QcX.finish_body,s)=(Some result,t) ->cut<=clock t ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & Fr & Gap & A & C & Link) M Deposit Flow Run Time.
destruct(creation_cut s t child rec parent prev message result (proj1 M) Flow C A Link Run)
as(sn & mid & Path & Eq & K & Ch & Msg & Body & Resume).
destruct(Deposit sn mid Path Eq K Ch Msg Body
(N.le_trans _ _ _ Time (reached_subrun_clock _ _ _ _ _ _ _ _ Path Run Body)))
as(Slot & Bank & Joint & Ready & Paid).
destruct(Resume Slot)as(u & last & Visit & Ev & Cur & Name & Kind & _ & Switch & Dispatch & End & _).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Visit).
pose proof Ready as(_ & (_ & _ & (empty & Empty) & _) & _).
pose proof(pop_switched_empty mid u parent prev empty Switch Empty)as Eu.
set(Credit:=fun z:S=>spendable z parent<=spendable mid parent+spendable mid child).
assert(Frame:forall x y:S,(forall i,List.In i [32;64;192] ->gas_cell y parent i=gas_cell x parent i) ->
Credit x ->Credit y).
{ intros x y Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto. }
refine(N.le_trans _ _ _ _ Paid).
change(Credit(state_frame t));rewrite <-End;change(Credit last).
destruct(classic(gas_cell u child 160=panSem.Word(n2w 0)))as[Flag|Flag].
- refine(meter_normal_creation parent prev Gap Credit Frame u last child empty result Mu Kind Name Eu Flag Fr Ev _ Flow Dispatch).
intros x y o Same Child _ Arm Ok.
exact(proj1(history_arm_debit mid x y bs pl rows n bo arr tx log buf msg fence first child rec parent prev successful_create_result o
Ready ltac:(intros [H|H];discriminate H) Bank ltac:(change(mapped(state_frame x));now rewrite Same) Child (eq_trans Same Switch)
(or_intror(or_intror eq_refl)) Arm Ok)).
- refine(meter_failed_creation parent prev Gap Credit Frame u last child empty result Mu Kind Name Eu Flag Fr Ev _ Flow Dispatch).
intros x y o Same Child Arm Ok.
exact(proj1(history_arm_debit mid x y bs pl rows n bo arr tx log buf msg fence first child rec parent prev failed_message_arm o
Ready (fun _=>Joint ltac:(unfold gas_cell in Flag|-*;rewrite(f_equal memory Switch:memory u=memory mid)in Flag;exact Flag)) Bank ltac:(change(mapped(state_frame x));now rewrite Same) Child (eq_trans Same Switch)
(or_introl eq_refl) Arm Ok)).
Qed.
End QaBe.

Module Qc0v.
Import QbE.
Import QZ.
Import QdM.
Import Qgu Qb1 QbF Qag.
Import QdZ Qan QbC Qgc QZ0 QeM.
Import QSB QGY QH6 QKL Qa7 QZK Qbfo Qbfm Q0E Q0q Qbfn Qvx QI0.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import QWg QbBb QC0 QR8 QUY QzB QKj Qa4u QqB Qaev Qd7 Qai Qae Qak QdP.
Local Opaque guestAst.

Import extra.
Import QyB Q6B QAJ QnI Qbg QEc QbP Qgh.
Local Opaque guestAst.

Import Qb6z Qc0u Qc5 Qgh.

Import Qdzl QcFv QaBe QasU QV1 Q0t.
Section Rollback.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Theorem history_rollback_replay(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r z:
finish_entry_facts fin child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
child_message_links fin child msg ->
lreach QcX.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->G call ->
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
w2n rec<=w2n child ->beacon_reads fin bs tx msg ->
(forall sn mid,lreach QcX.finish_body fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
memory x=memory mid ->gas_cell mid child 160<>panSem.Word(n2w 0) ->
history_deposit_frame fin mid child rec parent prev [] bs tx msg fence first /\deposit_reads fin mid bs tx msg child) ->
covered_reads dir (w2n arr+128) (w2n tx) owns call ->
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,has_word call(strlit "child")kid /\frame_record kid /\
child_access_rows call h kid ac sk /\child_message_links call kid msg /\G z.

Proof.
intros Facts Cover Links At Here Enter call Body End R Diff Below Reads Effect Covered.
refine(history_rollback_changed bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
fin x child rec parent prev site args body ls rt r z Facts Cover Links At Here Enter Body End R Diff _ Covered).
intros sn mid Path Same Kid Run Mem.
destruct Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _ & _ & _ & Fr & _).
destruct(finish_rollback_message_reach fin x site args At Here)as[Kind|(ds & _ & Eq & _ & _ & -> & _)].
2:{ exact(child_message_links_frame fin mid child msg (eq_trans(eq_sym Mem)Eq) Links). }
pose proof(rollback_creation_failed fin x site args child Active At Here Kind)as Fail.
unfold gas_cell in Fail;rewrite Mem in Fail.
destruct(Effect sn mid Path Same Kid Run Mem Fail)as((Keep & _) & [Replay|(Zero & _)]).
2:{ contradiction. }
destruct(Replay Reads)as(_ & Cells).
assert(Dim64:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Field:forall i,i=168 \/i=176 ->memory mid(child+n2w i)%w=memory fin(child+n2w i)%w).
{ intros i I;destruct Fr as(L & H & _).
apply Keep;[rewrite frame_slot_offset by lia;lia|].
intros j J Q;apply(f_equal w2n)in Q;cbn in J;rewrite !frame_slot_offset in Q by lia;lia. }
unfold child_message_links,load_table in Links|-*;unfold gas_cell in Cells.
rewrite(Field 168),(Field 176)by auto;rewrite !Cells by auto;exact Links.
Qed.
End Rollback.
End Qc0v.

Module Qdzm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkI Qaj Qab Qan QN QT Qel QJh Q0D QjH Qbt QeR Qbl Qag Qac Qa4 QbC Qaa QG QQ QJ.
Open Scope N_scope.
Import QGY QlY QuT Qa7 Qbg Qab Qaa Qaf.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.
Import Q2c QjD.
Definition creation_writer f:=bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish").
Definition creation_leaf(p:prog 64):bool:=match p with
|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&
invariant_check return_handler(writes_or_reads creation_writer)h
|_=>base_leaf p end.
Example creation_checked:invariant_check creation_leaf(writes_or_reads creation_writer)creation_finish_prefix=true.
Proof. vm_compute;reflexivity. Qed.

Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->ProofBatch0063.QlY.preserves_lexical_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,creation_writer f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.QlY.preserves_lexical_phrase root start P p) ->
invariant_check leaf(writes_or_reads creation_writer)q=true ->ProofBatch0063.QlY.preserves_lexical_phrase root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Route))as Ms.
refine(mapped_lexical_check q s P leaf (writes_or_reads creation_writer) Ms (fun x y _=>transfer x y) _ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(join_lexical_paths _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(join_lexical_paths _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Path)))as C.
destruct En as(vs & _ & Lookup & _);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _).
exact(transfer x t(arithmetic_reader_sound 5 f Read vs body ls rt Lookup (set_locals ls(dec_clock x))t o C R) D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.QlY.preserves_lexical_phrase root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Read x z r(proj1(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)))E).
Qed.
Theorem lexical_creation_effects:ProofBatch0063.QlY.preserves_lexical_phrase root start P creation_finish_prefix.
Proof.
refine(checked_finish_phrase creation_leaf _ _ creation_checked).
intros p Test.
assert(Cases:base_leaf p=true \/exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args /\
tag=strlit "EvmErr" /\f=strlit "create_finish" /\invariant_check return_handler(writes_or_reads creation_writer)h=true).
{ destruct p;try (left;exact Test).
destruct o as[[[a|] [[tag [key h]]|]]|];try (left;exact Test).
cbn[creation_leaf]in Test;apply andb_true_iff in Test as[T H];apply andb_true_iff in T as[T F0].
apply bool_decide_spec in T,F0;right;exists tag,key,h,m,l;auto. }
destruct Cases as[B|(tag & key & h & f & args & -> & Tg & -> & H)].
- exact(lexical_read p B).
- subst tag;apply ProofBatch0078.Q2c.lexical_handled_call;[exact framed|reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase return_handler h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[return_store]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Qdzm.

Module Qc0w.
Import Qac.
Import Qdzm QjD QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdM QSB QGY QcX QbM Qa4u QbS Qa4 Q2c QH6 QKL QQ QkI Qgc Qab Qan QJ QaY Qag QtJ QGF QapA QlY Qdw QN QIV QkS Qa7 QbK Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition creation_mutators (en:state 64 F) lower (watch:word 64):=
forall site f args x body ls rt r z,(f=strlit "state_restore" \/f=strlit "create_finish") ->
lreach QcX.finish_body en site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
G call ->memory call watch=memory en watch ->G z /\memory z watch=memory call watch.

Theorem creation_prefix_word (en z sn mid:state 64 F) r lower watch:
mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n watch+8<=scratchStart ->payment_finish_frames en bs tx msg fence first ->
creation_mutators en lower watch ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
lreach QcX.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory mid watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation) Other Run Flow Cut Init Path Same0 Prefix.
set(Hold:=fun x:state 64 F=>G x /\memory x watch=memory en watch).
set(step:=fun x y=>Hold x ->Hold y).
assert(Scratch:forall p x y o,mapped x ->scratch_frame x y ->evaluate(p,x)=(o,y) ->step x y).
{ intros p x y o Mx Effect E (Rx & Same).
split;[exact(payment_scratch_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p x y o Mx Owned Room Effect E Rx)|].
exact(eq_trans(proj2 Effect watch BelowWatch)Same). }
set(P:=fun x:state 64 F=>exists y,mapped y /\Hold y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Hold x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->Hold x).
{ intros x(y & My & ((Ry & W) & Same) & E & D & B);injection E as Mem Gl.
split;[|now rewrite Mem].
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _ (conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached QcX.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QlY.preserves_lexical_phrase QcX.finish_body en P creation_finish_prefix).
{ refine(lexical_creation_effects QcX.finish_body en P M Move _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
- intros de dv H x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
split.
2:{ destruct(finish_frame_lexical en x _ kid rec parent(proj1 M) Active Cur Par Fk Fp Lex)as(ev & Ev & Fr).
destruct(reached_global_word _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval x de k ev dst Off Ev Dst);cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry (set_locals ls(dec_clock x)) y (mapped_preserved _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ assert(Cases:classify_finish f=finish_local \/f=strlit "state_restore" \/f=strlit "create_finish").
{ unfold creation_writer in Pick;repeat rewrite orb_true_iff in Pick.
destruct Pick as[[[H|H]|H]|H];apply bool_decide_spec in H;subst f;auto;left;reflexivity. }
destruct Cases as[Local|Mut].
- left;unfold finish_layout;rewrite Local;exact(finish_frame_lexical en x site kid rec parent(proj1 M) Active Cur Par Fk Fp Lex).
- right;intros (Rg & Same).
destruct(Other site f args x body ls rt o y Mut Lex Here Enter Body End (Time _ _ _ _ Inside Body) Rg Same)as(Gy & W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body (set_locals ls(dec_clock x)) y o Mx
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Ps:P sn).
{ apply(Move en sn);[exact(f_equal (@memory_globals F) Same0)|exact(f_equal (@memaddrs 64 F) Same0)|exact(f_equal (@be 64 F) Same0)|exact(Intro en M(conj Init eq_refl))]. }
exact(proj2(Get mid(Plan sn None mid Path Ps Prefix I))).
Qed.
End Body.
End Qc0w.

Module QcFw.
Import Qc0w Q4l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qas QjH Qd5 QdM Qbn QSB QGY QcX QbM QbS Qa4 QQ Qab Qan QJ QayP Qbow QbJq QHy Qbff QGF QapA Qdw Qaa QN Qam Qa7 QG Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem creation_prefix_mutators initial (ep en:state 64 F) lower base len watch:
mapped initial ->reached QG.entry_call initial child_arm ep ->mapped ep ->
reached child_arm ep QcX.finish_body en ->
empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->
payment_finish_frames en bs tx msg fence first ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->contained_word base len watch ->
history_creation_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch ->
creation_mutators bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Low Size High Cell Create site f args x body ls rt o y Pick Lex Here Enter call Body End Time R Same.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct Pick as[->| ->].
- split.
+ exact(history_child_restores ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(history_child_restore_word ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y (strlit "create_finish") args).
{
destruct(payment_creation_at_finish en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx) Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+ pose proof(entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(payment_other_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt (strlit "create_finish") args o y lower M0 (reached_trans _ _ _ _ _ _ Root Hit) Here Time Mx Owned Room
(reached_global_word _ _ _ _ _ At Empty) Enter Body End
(payment_publications_reach ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm body _ Inside All) Other R).
+ exact(Create site args x body ls rt o y Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End QcFw.

Module QaUZ.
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
Import Qit Qas QgU Qd5 QKR Qre QQ Qac QaIf Q5B QpP QN Qam Qad Qdp.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem history_epilogue_words {F}(a ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(QgU.epilogue_call,a)=(None,ep) ->
forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
forall p,contained_word b len p ->memory ep p=memory a p.
Proof.
intros M Links Bounds (_ & _ & _ & addr & lo & prior & Low & State & Floor & _) Epi b len L Size End p Cell.
destruct(epilogue_exit a ep (proj1 M) Epi)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- exact(f_equal(fun x=>memory x p)Eq).
- assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(caller_table_links_frame a e Fe Links)as Le.
pose proof(rollback_live_p_frame a e bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first prior Fe State)as Live.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf addr msg fence first floor
Me Le Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log(n2w 0) addr (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & _ & _ & Pass).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _) & _).
assert(Below:forall q,heap_ptr_at e q ->w2n b+len<=w2n q).
{ intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first prior b len
Live (fun t I=>N.le_trans _ _ _ Low (Floor t I)) Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl)
(eq_trans(proj2(Pass b len (fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End QaUZ.

Module QaCF.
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
Import Qit Qas QgU Qd5 QKR Qre QQ Qac QaIf Q5B QpP QN Qam Qad Qdp.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qr1 QaUZ Qaz0 QaP Qby QaW QmL.
Section Frame.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered := (covered_reads dir lo (w2n tx) owns).

Lemma covered_band (s t:state 64 F):
mapped s ->covered s ->
(forall h,heap_ptr_at s h ->exists top,heap_ptr_at t top /\w2n h<=w2n top) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,owns b len ->lo<=w2n b ->w2n b+len<=w2n tx ->
forall a,contained_word b len a ->memory t a=memory s a) ->covered t.
Proof.
intros M Read Grow Dom Byte A I Keep.
pose proof Read as(h & parts & records & zones & ix & Ptr & Frozen & Span).
destruct(Grow h Ptr)as(top & End & G).
refine(covered_step dir lo (w2n tx) owns s t h top parts records zones ix Read Frozen M Ptr End G Dom Byte A I _).
intros b len P;destruct(Span b len P)as(O & L & H);exact(Keep b len O L H).
Qed.

Theorem covered_epilogue (a ep:state 64 F)bs pl rows n bo arr log buf msg fence first frames floor:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(QgU.epilogue_call,a)=(None,ep) ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
covered a ->covered ep.
Proof.
intros M Links Bounds Storage Epi Sizes Read.
destruct(evaluate_invariants _ _ _ _ Epi)as(Dom & _ & Byte & _).
refine(covered_band a ep M Read _ Dom Byte _ _ _).
- intros h H.
pose proof Storage as((ws & item & _ & _ & _ & hp & _ & _ & _ & Q & _ & Max & _) & _).
unfold heap_ptr_at in Q,H;rewrite H in Q;injection Q as <-.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Bounds Links Storage Epi)as(_ & (_ & _ & _ & Lift) & _).
destruct(Lift (w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Stop & G & _).
exists top;auto.
- refine(full_globals_sound _ _ (preserves_key_sound _ 18) _ _ a ep _ (proj1 M) Epi);vm_compute;reflexivity.
- refine(full_globals_sound _ _ (preserves_key_sound _ 18) _ _ a ep _ (proj1 M) Epi);vm_compute;reflexivity.
- intros b len O _ Hi;destruct(Sizes b len O)as(L & Size).
exact(history_epilogue_words a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Links Bounds Storage Epi b len L Size Hi).
Qed.
End Frame.
End QaCF.

Module Qb6A.
Import Qan.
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
Import Qit Qas QgU Qd5 QKR Qre QQ Qac QaIf Q5B QpP QN Qam Qad Qdp.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qr1 QaCF Qby Qab Qaa Qa7 QKL QcX QjD Q44 Q6B Qbg QEc.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered := (covered_reads dir lo (w2n tx) owns).

Lemma covered_switch (s x:state 64 F):
mapped s ->mapped x ->be x=be s ->memory x=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) ->
covered s ->covered x.
Proof.
intros M X Byte Mem Keys C.
refine(covered_band dir tx lo owns s x M C _ (eq_trans(proj2 X)(eq_sym(proj2 M))) Byte _ _ _).
- intros h H;exists h;split;[unfold heap_ptr_at;rewrite Keys by discriminate;exact H|lia].
- apply Keys;discriminate.
- apply Keys;discriminate.
- now rewrite Mem.
Qed.

Definition creation_coverage (en:state 64 F):=
forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->covered mid.

Lemma covered_finish_sites (en x:state 64 F) site f args:
mapped en ->covered en ->creation_coverage en ->
f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success" ->
lreach QcX.finish_body en site x ->calls_here site f args ->covered x.
Proof.
intros M C Pre K At Here.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbg.reached_byte_order _ _ _ _ Path)as Byte.
assert(Step:forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory x=memory mid ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k) ->covered x).
{ intros sn mid Lex E Ch Run Mem Keys.
assert(S:mapped sn)by(change(mapped(state_frame sn));now rewrite E).
refine(covered_switch mid x (mapped_preserved _ _ _ _ Run S) X _ Mem Keys (Pre sn mid Lex E Ch Run)).
rewrite Byte,(QEc.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym E)). }
destruct K as[->| ->].
- destruct(finish_rollback_message_reach en x site args At Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
+ destruct(finish_rollback_creation en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & _ & Keys & -> & _).
exact(Step sn mid Lex E Ch Run Mem Keys).
+ exact(covered_switch en ds M X Byte Mem Keys C).
- destruct(finish_incorporate_message_reach en x site args At Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
+ destruct(finish_incorporate_creation en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & _ & Keys & -> & _).
exact(Step sn mid Lex E Ch Run Mem Keys).
+ exact(covered_switch en ds M X Byte Mem Keys C).
Qed.
End Switch.
End Qb6A.

Module Qa3o.
Import Qby Qde.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QbL QaJ Qeh.

Import QaZw Qr1 QaIa Qads Qdw Qdp QdE Q5C.
Lemma keep_lookup_rows {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns:
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
forall (t:state 64 F) stop,heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.




Theorem success_registered_cells {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent:
mapped s ->owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
caller_table_links s ->covered_reads dir (w2n arr+128) (w2n tx) owns s ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence a ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links t.
Proof.
intros M Layout (_ & Cat) Links (h & parts & records & zones & ix & Ptr & Frozen & Span) End Al Grow Keys Dom Byte Keep.
pose proof Layout as(H & _ & _ & _ & Fit & _ & _ & _ & Bs & Ts & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep;left;left;left.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+ refine(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;apply Keep;left;left;now left.
+ refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm
(w2n tx) parts records zones ix M Cat Layout Cold End (proj1 Grow) (Keys _ _) (Keys _ _) Dom Byte Frozen _).
* cbn;tauto.
* cbn;tauto.
* intros b len P a C;apply Keep;right;pose proof(Span b len P)as(_ & _ & Hi).
unfold contained_word in C;lia.
- exact(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns Layout Cold End (proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links).
Qed.
End Qa3o.

Module Qc0x.
Import QjA.
Import Qbjp Qdh Qads.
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
Import QbP QGm Q5C Q25 QT QU QI0 QdM Qnz Qaq Qih QaK Q44 Qmg Qa4 QKc QQ Qgc Qt6 QeM Q4v Qan QJ QGF Qdw Qhf QN Qa7 Qa4e Q1V QFe Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qct Qbad QaOw.
Import extra.
Import SourceSemantics.

Import Qaw Qit Qc1 Qas QbM QdP QxZ QLx Qhq QaH Qaz QaJ.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma history_success_cells(u z:state 64 F) child parent ls rv hp old fresh warm:
let en:=set_locals ls(dec_clock u)in
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->
has_word u(strlit "child")child ->has_word en(strlit "child")child ->
active_child u parent ->empty_word u ->lookup_handles u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
history_parent_packet bs tx msg fence first u parent ->
owned_rollback_layout en bs tx msg fence first hp old fresh warm owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached incorporate_success_call u(function_body guestFn_incorporate_child_on_success)en ->
evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->
forall watch,beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles (previous & rest & Pl & Cur & Pk & C & Logs) Rows Cover Visit Run.
assert(Stack:startup_stack u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:indexed_stack_state u parent previous bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)by exact(conj Stack Handles).
assert(L:indexed_lookup_layout u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr & Al & Max & _).
refine(runtime_lookup_layout_frame en u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm
_ Ptr Al (conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl)).
destruct Rows as(H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
unfold runtime_lookup_layout;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready & Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(reserved_log_facts u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first parent previous Fr Pk FM
ltac:(change(w2n hp<=scratchStart)in Limit;lia) Logs)as(Own & Floor).
destruct(beacon_success_sites u child parent previous bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
((parent,previous)::rest) C (or_introl eq_refl) Pk M Fr Gap Ch I Own Floor hp old fresh warm L)as(Log & Union).
set(R:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence).
assert(Entry:owned_merge_log en parent R).
{ destruct Log as(l & data & count & cap & Slot & Vec & Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(success_layout_away u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [B|B];[exact(parent_log_band u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[Read| ->]|Early].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all: change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|lia]|
apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]]. }

exact(success_body_owned_log_frame u en z parent child hp rv R M Visit Fr Gap (proj1(proj1 I)) (proj1(proj1 I)) Ch'
Ptr Limit Band (or_introl(or_intror eq_refl)) Away Entry Union Run).
Qed.

End Body.
Import QbkQ QbMm QbW1 Qa5v Q3y Qdw QaH Qar Qam QQ QG QN QJ Qaf Qaa Qab Qan Qa7 QU QdM QY Qaq Qae QaG Qad QT.
Open Scope N_scope.
Import Qa5v Qatw QbW Qi9 QaK Qnz Qah QaBy.
Import Qb3u Qa4e QKS QFe QZ Qax Q3z.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++success_heap_helpers).
Local Example body_checks:arena_check success_heap_table success=true /\
forallb(fun key=>forallb(Qah.entry_ok key merge_allow)(functions guestAst) &&
Qah.keeps_key key merge_allow success)log_registered_keys=true.
Proof. vm_compute;split;reflexivity. Qed.


Import Qbjp Qa3o Qr1 Qaa Qae Q4l QC0 QyB QbS QjA Qads Qhq.
Section Body.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma nonempty_success (en x z:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r:
finish_entry_facts en child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
lreach (function_body guestFn_finish_child) en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links call ->
covered_reads dir (w2n arr+128) (w2n tx) owns call ->
forall ev,active_child x ev ->
(frame_record ev ->history_parent_packet bs tx msg fence first x ev) ->
payment_merge_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet.
destruct Facts as(_ & _ & _ & ew & _ & _ & _ & _ & _ & M & Ev & Cur & _ & Slot & _ & Placed & Low & High & _ & _ & _ & _ & _ & _ & _ & Emp & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(reached_global_word _ _ _ _ _ (lreach_reached _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:has_word x(strlit "child")child /\active_child x parent /\site=incorporate_success_call).
{ destruct(finish_incorporate_message_reach en x site args Lex Here)as[Arm|(ds & P & _ & Switch & _ & -> & Eq)].
- destruct(finish_incorporate_creation en x site args Lex Here Arm)as(sn & mid & ds & v & _ & _ & _ & _ & P & _ & Switch & _ & -> & Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child en ds P);exact Ev.
- split;[unfold has_word;rewrite(dispatch_child en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch & Actual & ->).
unfold active_child in Actual,Active;rewrite Actual in Active;injection Active as <-.
destruct Here as(_ & <-).
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") _ body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
assert(Name:has_word call(strlit "child")child).
{ pose proof Enter as(vs & A & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & _).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:lookup_handles x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ exact(preserve_reservations_frame call x bs tx msg fence first eq_refl _
(runtime_table_restriction call bs tx msg fence first owns _ Cover (proj1(proj1 R)))). }
split.
- exact(receipt_lookup_indexes x _ _ _ _ _ _ _ _ _ _ _ _ Rx (caller_table_links_frame call x eq_refl (proj2 R)) KeyGap).
- split.
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }

pose proof(proj1(proj1 R))as(hp & old & fresh & warm & L).
change(owned_rollback_layout call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Lim & _).
assert(Gap:w2n child+280<=w2n parent)by lia.

assert(Visit:reached incorporate_success_call x success call)by exact(reached_child _ _ _ _ _ _ (reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(checked_success_heap_growth success call z hp _ (proj1 body_checks) Mx H Al Lim Body Logic.I)as(top & Stop & Align & Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(history_success_cells bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles (Packet Placed) L Cover Visit Body)as Keep.
split.
2:{ intros a LowA;apply Keep;right;pose proof L as(_ & _ & _ & _ & F & _);lia. }
refine(success_registered_cells call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent
Mx L (proj1 R) (proj2 R) Reads Stop Align Grow _ Dom Byte Keep).
- intros key I;pose proof(proj1(forallb_forall _ _)(proj2 body_checks)key I)as OK.
apply andb_true_iff in OK as(Closed & Check);exact(Qah.run_keeps_key key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body).
Qed.
End Body.
End Qc0x.

Module QbTl.
Import Qgu Qb1 QbF Qag.
Import QdZ Qan QbC Qgc QZ0 QeM.
Import QSB QGY QH6 QKL Qa7 QZK Qbfo Qbfm Q0E Q0q Qbfn Qvx QI0.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import QWg QbBb QC0 QR8 QUY QzB QKj Qa4u QqB Qaev Qd7 Qai Qae Qak QdP.
Local Opaque guestAst.



Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition finish_rows(en:state 64 HostMemory.HostMemory) lower :=
forall site f args x body ls rt r z,
(f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success") ->
lreach QcX.finish_body en site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->G call ->
forall ev,active_child x ev ->
if bool_decide(f=strlit "rollback_child_access") then
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
payment_rollback_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z
else ~empty_merge_input call ev ->payment_merge_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.



End Driver.
End QbTl.

Module QcFx.
Import Qbf QgM Qef Qmi.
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
Import Qaw Qit Qcx QaeW QhY Qc1 QmL QaKL Qas Qd5 QKR Qr7 QbF Qak Qeq QaE Qb1 QbA QQ QaR QdF Qab QJ Qac Qkf Q5B QmD Qqi QbTj QpP QbNU QBT QN QG Qad Qdp.
Import QgU QaIK.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qa2Y Qc5 Qaq QoC QtJ QOt QaK QY QWg Qdw Qer.

Lemma history_epilogue_child {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor child:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(QgU.epilogue_call,x)=(None,ep) ->
frame_record child ->child_message_links x child msg ->child_message_links ep child msg.
Proof.
intros M Bounds Links H Run Fc Link.
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(child_message_links_frame x ep child msg (f_equal memory Eq) Link). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as Live.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds Live W)as(_ & _ & High & _ & Groups).
apply(child_message_links_frame last ep child msg (f_equal memory Fl)).
exact(journal_message_links e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first child
Live High Groups Fc (child_message_links_frame x e child msg (f_equal memory Fe) Link)).
Qed.

Lemma history_entry_child {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child
(Live:state 64 F->Prop) lower:
mapped head ->reached driver head frame_finish_select a ->
creation_journal_bounds bs tx log bo arr floor ->caller_table_links a ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall u,payment_origin Live head u lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first u frames) ->
payment_origin Live head a lower ->(forall x,state_frame x=state_frame a ->Live x) ->
evaluate(QgU.epilogue_call,a)=(None,ep) ->state_frame en=state_frame ep ->
epilogue_protected a ep ->active_child en child ->child_message_links en child msg.
Proof.
intros M Site Geo Links Heads Stored Origin Prev Epi Eq High Act.
destruct(Stored a Origin)as(frames & Data).
destruct Origin as(x & Past & On & Cut & Same & Hist).
destruct(Heads x Hist On Cut)as(_ & _ & _ & J).
destruct(J Past (Prev x(eq_sym Same)) a Same)as(_ & _ & _ & _ & Warm & _).
destruct Warm as(ev & rec & aa & ak & Fc & _ & _ & (Ev & _) & _ & _ & L).
unfold active_child in Act,Ev.
change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child))in Act;rewrite Eq in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 High))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
exact(child_message_links_frame ep en ev msg (f_equal memory Eq)
(history_epilogue_child a ep bs pl rows n bo arr tx log buf msg fence first frames floor ev (path_mapped _ _ _ _ M Site)
Geo Links Data Epi Fc L)).
Qed.
End QcFx.

Module QNp.
Import Qur QaY.
Import Qdx.
Import Qgu Qb1 QbF Qag.
Import QdZ Qan QbC Qgc QZ0 QeM.
Import QSB QGY QH6 QKL Qa7 QZK Qbfo Qbfm Q0E Q0q Qbfn Qvx QI0.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import QWg QbBb QC0 QR8 QUY QzB QKj Qa4u QqB Qaev Qd7 Qai Qae Qak QdP.
Local Opaque guestAst.

Import QbTl QGy QnG QWg QbF Qb1.
Lemma actual_child_path {F}(mid ep:state 64 F):
has_word mid(strlit "done")(n2w 1) ->
evaluate(QgU.epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select mid child_arm ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached frame_finish_select mid finish_when_done mid).
{ change(reached(If finish_condition finish_when_done panLang.Skip)mid finish_when_done mid).
eapply reached_child;[apply reached_root|exact(branch_run finish_condition finish_when_done panLang.Skip mid (n2w 1) On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached frame_finish_select mid(Seq QgU.epilogue_call choose_child)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Ch:reached frame_finish_select mid choose_child ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
eapply reached_child;[exact Ch|];exact(branch_run kind_test root_finish child_arm ep(n2w 0)Kind).
Qed.
Section Driver.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.


Let L:=fun s=>G s /\driver_stack_placed s.
Definition finish_rows_inputs (start s ep:state 64 HostMemory.HostMemory) lower :=
forall pre,live_history L s pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached child_arm ep QcX.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) QcX.finish_body en ->state_frame en=state_frame ep ->
epilogue_protected pre en ->mapped en ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower+1<=clock z ->G en ->
forall child rec parent prev,finish_entry_facts en child rec parent prev ->
gas_cell en parent 216=panSem.Word(n2w 0) ->
finish_rows bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.



End Driver.
End QNp.

Module QY3.
Import QYz QJI QmL Qa0J.
Import Qb6A QaCF.
Import Qc0x Qaz.
Import Qc0v QaBe QasU Q0t QjD.
Import Qhg.
Import Qct.
Import Qur QaY.
Import Qdx.
Import Qgu Qb1 QbF Qag.
Import QdZ Qan QbC Qgc QZ0 QeM.
Import QSB QGY QH6 QKL Qa7 QZK Qbfo Qbfm Q0E Q0q Qbfn Qvx QI0.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import QWg QbBb QC0 QR8 QUY QzB QKj Qa4u QqB Qaev Qd7 Qai Qae Qak QdP.
Local Opaque guestAst.

Import QbTl QGy QnG QWg QbF Qb1.

Import QcFx QNp Q4l Qra Qc5.
Import QxZ QbYe QasU QaMb QbDr.
Lemma history_entry_reads {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child slot
(Live:state 64 F->Prop) lower:
mapped head ->reached driver head frame_finish_select a ->
creation_journal_bounds bs tx log bo arr floor ->caller_table_links a ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall u,payment_origin Live head u lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first u frames) ->
payment_origin Live head a lower ->(forall x,state_frame x=state_frame a ->Live x) ->
evaluate(QgU.epilogue_call,a)=(None,ep) ->state_frame en=state_frame ep ->
epilogue_protected a ep ->active_child en child ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord slot) ->
w2n slot<=w2n child /\beacon_reads en bs tx msg.
Proof.
intros M Site Geo Links Heads Stored Origin Prev Epi Eq High Act Cur.
destruct(Stored a Origin)as(frames & Data).
destruct Origin as(x & Past & On & Cut & Same & Hist).
destruct(Heads x Hist On Cut)as(_ & _ & _ & J).
destruct(J Past (Prev x(eq_sym Same)) a Same)as(Runtime & _ & _ & _ & Warm & Core & _).
pose proof(head_reads a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(conj(handles_from_core a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Runtime Core) Warm))as Read.
split.
2:{ refine(beacon_reads_frame ep en bs tx msg Eq _).
exact(proj1(history_epilogue_replay a ep bs pl rows n bo arr tx log buf msg fence first frames floor
(path_mapped _ _ _ _ M Site) Geo Links Data Epi Read)). }
destruct Warm as(ev & rec & aa & ak & Fc & _ & Gap & (Ev & Cont & _) & _ & _ & L).
unfold active_child in Act,Ev.
change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child))in Act;rewrite Eq in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 High))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
change(FLOOKUP(globals(state_frame en))(strlit "cur_cont")=Some(ValWord slot))in Cur;rewrite Eq in Cur.
change(FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord slot))in Cur.
rewrite(proj1(proj2 High))in Cur by(cbn;tauto);rewrite Cont in Cur;injection Cur as <-;lia.
Qed.
Section Driver.


Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.


Let L:=fun s=>G s /\driver_stack_placed s.

 
Definition replay_finish_rows (en:state 64 HostMemory.HostMemory) (lower:N) :=
forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->lower+1<=clock mid ->
covered_reads dir (w2n arr+128) (w2n tx) owns mid.

Definition prepared_finish_inputs (start s ep:state 64 HostMemory.HostMemory) lower :=
forall pre,live_history L s pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached child_arm ep QcX.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) QcX.finish_body en ->state_frame en=state_frame ep ->
epilogue_protected pre en ->mapped en ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower+1<=clock z ->G en ->
forall child rec parent prev,finish_entry_facts en child rec parent prev ->
gas_cell en parent 216=panSem.Word(n2w 0) ->
child_message_links en child msg ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
(exists stop,bytes=w2n stop-w2n packet /\history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower) ->
replay_finish_rows en lower.


Lemma prepare_finish_inputs start head a b ep lower stop sel:
covered_reads dir (w2n arr+128) (w2n tx) owns a ->
w2n(block_key_address bs)+59<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
bytes=w2n stop-w2n packet ->
mapped head ->reached driver head frame_finish_select a ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall u,payment_origin L head u lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first u frames) ->
has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->lower+1<=clock b ->
payment_origin L head a lower ->L a ->evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns head lower sel ->
(forall en z result child rec parent prev,
state_frame en=state_frame ep ->reached driver head QcX.finish_body en ->mapped en ->caller_table_links en ->
evaluate(QcX.finish_body,en)=(result,z) ->lower<=clock z ->finish_entry_facts en child rec parent prev ->
forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->lower<=clock mid ->
history_deposit_frame en mid child rec parent prev [] bs tx msg fence first /\deposit_reads en mid bs tx msg child) ->
prepared_finish_inputs start head ep lower ->
finish_rows_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros AtReads KeyGap Cover Len M At Geo Heads Stored Done E Cut Origin Live Epi Kind Arm Ge Body Event Provide
pre Hist On T Ready en r z Here Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero.
destruct(Stored a Origin)as(frames & Data);
pose proof(path_mapped _ _ _ _ M At)as Ma;
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Geo (proj2(proj1 Live)) Data Epi)as(_ & Protected & _).
assert(Stable:forall x,state_frame x=state_frame a ->L x).
{ intros x Same;destruct Live as((R & Links) & ev & slot & Fr & Small & Gap & Stack).
split;[split;[exact(registered_message_frame a x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(caller_table_links_frame a x Same Links)]|].
exists ev,slot;refine(conj Fr(conj Small(conj Gap _))).
change(startup_stack(state_frame x)ev slot);rewrite Same;exact Stack.
}
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & Cur & _).
pose proof(history_entry_child start head a ep en bs pl rows n bo arr tx log buf msg fence first floor child L lower
M At Geo (proj2(proj1 Live)) Heads Stored Origin Stable Epi Entry Protected Act)as Kid.
destruct(history_entry_reads start head a ep en bs pl rows n bo arr tx log buf msg fence first floor child rec L lower
M At Geo (proj2(proj1 Live)) Heads Stored Origin Stable Epi Entry Protected Act Cur)as(Rec & Read).
assert(ReadsEn:covered_reads dir (w2n arr+128) (w2n tx) owns en).
{ apply(covered_same _ _ _ _ ep en Entry).
refine(covered_epilogue dir tx (w2n arr+128) owns a ep bs pl rows n bo arr log buf msg fence first frames floor Ma
(proj2(proj1 Live)) Geo Data Epi _ AtReads).
destruct(proj1(proj1(proj1 Live)))as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low & Size & _);auto. }
assert(Packed:history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower).
{ destruct Origin as(x & Past & Enabled & Tick & Same & H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank & Keys).
pose proof(payment_finish_head start x a ep en bs tx msg fence first (proj1 Ma) Same Bank
(payment_active_key bs tx msg fence first x Keys) Epi Kind Entry Protected)as Frames.

unfold L,G in Live,Ge,Gn,H;rewrite Len in Live,Ge,Gn,H.
exact(proj1(Body a b At Done E ltac:(lia)
(ex_intro _ x(conj Past(conj Enabled(conj Tick(conj Same H))))) Live ep Epi Kind
(actual_child_path a ep Done Epi Kind) Arm Ge en r z Here Edge Entry Run Flow ltac:(lia) Gn Frames)).
}
enough(Prep:replay_finish_rows en lower).
{ assert(Advance:forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
covered_reads dir (w2n arr+128) (w2n tx) owns mid /\
(gas_cell mid child 160<>panSem.Word(n2w 0) ->
history_deposit_frame en mid child rec parent prev [] bs tx msg fence first /\deposit_reads en mid bs tx msg child)).
{ intros sn mid Lex E0 Ch R0.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[v|]eqn:K.
- exact(skip_branch sn mid v K ltac:(congruence) R0).
- rewrite (proj1 creation_shape),evaluate_eqn in R0;cbn[evaluate_body eval]in R0;rewrite K in R0;discriminate. }
subst mid;split;[exact(covered_same _ _ _ _ en sn E0 ReadsEn)|].
intro Nonzero;split;[|left;exact(replay_frame en sn bs tx msg E0)].
split;[intros a0 _ _;exact(f_equal(fun z0=>memory z0 a0)E0)|].
split;[intros key _;exact(f_equal(fun z0=>FLOOKUP(globals z0)key)E0)|].
split.
- intros O X;exists O;split;[exact(owning_state_frame en sn _ _ _ _ _ _ E0 X)|auto].
- intros p0 q0 _ b0 len _ addr _;exact(f_equal(fun z0=>memory z0 addr)E0). }
pose proof(reached_return_time _ _ _ _ (lreach_reached _ _ _ _ Lex))as Tm.
rewrite Run,R0 in Tm;cbn[snd]in Tm.
split;[exact(Prep sn mid Lex E0 K Ch R0 ltac:(lia))|].
intro Nonzero.
exact(Event en z r child rec parent prev Entry (reached_trans _ _ _ _ _ _ At
(reached_trans _ _ _ _ _ _ (actual_child_path a ep Done Epi Kind) Here)) Men (proj2 Gn)
Run ltac:(lia) Facts sn mid Lex E0 K R0 ltac:(lia)). }
assert(Switch:creation_coverage dir tx (w2n arr+128) owns en)
by(intros sn mid Lex E0 Ch R0;exact(proj1(Advance sn mid Lex E0 Ch R0))).
intros site f args x body ls rt o last [->| ->] Lex Named Enter call Eval End Cost Reg ev Ev.
- assert(B:bool_decide(strlit "rollback_child_access"=strlit "rollback_child_access")=true)by(apply bool_decide_spec;reflexivity).
rewrite B;intro Diff.

refine(history_rollback_replay bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
en x child rec parent prev site args body ls rt o last Facts Cover Kid Lex Named Enter Eval End Reg Diff Rec Read _ _).
+ intros sn mid Path E0 Ch R0 _;exact(proj2(Advance sn mid Path E0 Ch R0)).
+ exact(covered_same _ _ _ _ x call eq_refl (covered_finish_sites dir tx (w2n arr+128) owns en x site _ args Men ReadsEn Switch (or_introl eq_refl) Lex Named)).
- assert(B:bool_decide(strlit "incorporate_child_on_success"=strlit "rollback_child_access")=false)by(vm_compute;reflexivity).
rewrite B;intro Nonempty.
pose proof(covered_same _ _ _ _ x call eq_refl (covered_finish_sites dir tx (w2n arr+128) owns en x site _ args Men ReadsEn Switch (or_intror eq_refl) Lex Named))as ReadCover.
refine(nonempty_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
en x last child rec parent prev site args body ls rt o Facts Cover KeyGap Lex Named Enter Eval End Reg ReadCover ev Ev _).
intro Placed;unfold G in Reg;rewrite Len in Reg.
exact(Packed site args x body ls rt o last Lex Named Enter Eval End Cost Reg ev Ev Placed Nonempty). }
refine(Provide pre Hist On T Ready en r z Here Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn (ex_intro _ stop(conj Len Packed))).
Qed.
End Driver.
End QY3.

Module Qaij.
Import Qad.

Import QmD Qc0v Qra.
Import Qc0w QcFw Q4l QY3 QaCF Qaal Qb6A QoC QmL QjD QaP Qby QaW.
Import SourceSemantics.
Import QbA.
Import Qgu Qb1 QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaw Qit Qas QjH QgU QU Qd5 Qbn QcX Qpj Qre Qbf Qa4 QQ QaR Qab Qer QJ Qac QbY1 Qaz0 QaCc QaQ2 QaT8 Qr1 QtJ QGF QpP Qhu Qdw Qhg QN Qam Qdp.
Import QLb QbJq QapA QbS QbM Qaa.
Import QbTk QayP Qbfv QHy Qahn QVW QaIK QG QaK.
Import QbY2 Qan Qa7.
Import Qaz Qbjp QI0 Qaq.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem creation_covered start s lower (sel:word 64->N->Prop):
mapped start ->reached QG.entry_call start driver s ->
(forall a,reached driver s frame_finish_select a ->creation_journal_names a log ->
payment_publications a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns frame_finish_select) ->
(forall base len,sel base len ->88<=w2n base /\24<=len) ->(forall base len,sel base len ->owns base len) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower+1<=clock b ->payment_origin L s a lower ->
L a ->covered_reads dir (w2n arr+128) (w2n tx) sel a ->
forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
prepared_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s ep lower.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Body Heads a b At Done E Cut Origin (Ga & Sa) Read ep Epi Kind Path Arm Ge
pre Hist On T Ready en r z HereEn Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn Packet
sn mid Lex E0 K Ch R0 Cost.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Storage a Origin)as(frames & Head).
pose proof(covered_limit _ _ _ _ _ Read)as Keep.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds (proj2 Ga) Head Epi)
as(Links & Protected & Move).
assert(Frames:payment_finish_frames en bs tx msg fence first).
{ destruct Origin as(x & Past & Enabled & Tick & Same & H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank & Keys).
exact(payment_finish_head start x a ep en bs tx msg fence first (proj1 Ma) Same Bank
(payment_active_key bs tx msg fence first x Keys) Epi Kind Entry Protected). }
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_ & _ & _ & _ & _ & _ & _ & Empty & _);exact Empty).
assert(Cov:covered_reads dir (w2n arr+128) (w2n tx) sel en).
{ apply(covered_same _ _ _ _ ep en Entry).
exact(covered_epilogue dir tx (w2n arr+128) sel a ep bs pl rows n bo arr log buf msg fence first frames floor Ma
(proj2 Ga) Bounds Head Epi Sizes Read). }
enough(C:covered_reads dir (w2n arr+128) (w2n tx) sel mid).
{ destruct C as(h0 & ps & rs & zs & ix & Ptr & Fr & RegionSpan).
exists h0,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick & RegionBounds).
exact(conj(Incl p len Pick)RegionBounds). }
destruct(deposit_prefix_growth en sn mid Men E0 R0)as(Dom & Grow).
destruct(evaluate_invariants _ _ _ _ R0)as(_ & _ & Byte & _).
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite E0).
refine(covered_band dir tx (w2n arr+128) sel en mid Men Cov _ Dom
(eq_trans Byte(f_equal be E0)) _ _ _).
- intros h H.
destruct(proj1(proj1 Gn))as(hp & _ & _ & _ & Ptr & _ & Max & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Grow (w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Stop & Gt & _).
exists top;auto.
- rewrite <-(f_equal globals E0:globals sn=globals en).
refine(full_globals_sound _ _ (preserves_key_sound _ 18) _ _ sn mid _ (proj1 Ms) R0);vm_compute;reflexivity.
- rewrite <-(f_equal globals E0:globals sn=globals en).
refine(full_globals_sound _ _ (preserves_key_sound _ 18) _ _ sn mid _ (proj1 Ms) R0);vm_compute;reflexivity.
- intros base len Pick LowBase High p Cell.
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max;unfold contained_word in Cell;lia. }
refine(creation_prefix_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z sn mid r lower p
Men (reached_global_word _ _ _ _ _ ToEn Empty) (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Below Frames _
Run Flow ltac:(lia) Gn Lex E0 R0).
assert(Restore:history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma (proj2 Ga) Bounds Head (proj2(proj1 Ga)) Keep Epi)as Seed0.
pose proof Sa as(ev & slot & Fr & _ & _ & Act & _).
assert(Ae:active_child ep ev).
{ unfold active_child;rewrite (proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(mapped_preserved _ _ _ _ Epi Ma) Bounds Seed0
(operand_heap_frame ep site call eq_refl (@child_restore_prefix HostMemory.HostMemory ep ev q site args (mapped_preserved _ _ _ _ Epi Ma) Ae Fr Hit Here0))). }
assert(Names:creation_journal_names a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(payment_publications_reach a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
frame_finish_select child_arm ep Path (Publish a At Names))as All.
refine(creation_prefix_mutators bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0 (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Path))
(mapped_preserved _ _ _ _ Epi Ma) HereEn (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Cover Bounds Restore All Frames (proj1(Sizes base len Pick))
(proj2(Sizes base len Pick)) High Cell _).
exact(proj2(Body a b At Done E ltac:(lia) Origin (conj Ga Sa) ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow ltac:(lia) Gn Frames)base len p Pick LowBase High Cell).
Qed.
End Driver.
End Qaij.

Module QaUa.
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
Import Qaw Qit QaAP QaDT Q7w QaaR QV1 Qaa3 Qaa4 QZ8 Q0r Qc1 QmL Qas QY QT QU QJj Qd5 Q1K QxC QN5 QjD QcX Qr7 QZ Qaq QpW Qdl QaK Ql5 QiL QQ Qbz QJ Qac Qag QaBe Q0t QaD5 QaMb Q5B QYS QaMQ QaNF Qhf QkA QN QbD QhV Qdp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma history_replay_effect (x y:T) bs pl rows n bo arr tx log buf msg fence first floor address:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first ->
(exists e last,state_frame e=state_frame x /\witer journal_guard journal_body e last /\state_frame y=state_frame last) ->
replay_extension x y bs tx msg /\epilogue_protected x y /\preserves_reservations x y bs tx msg fence first.
Proof.
intros M Links Bounds Live (e & last & Xe & W & Ye).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
pose proof(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
pose proof(caller_table_links_frame x e Xe Links)as L.
split.
- exact(replay_trans x e y bs tx msg (replay_frame x e bs tx msg Xe)
(replay_trans e last y bs tx msg
(history_undo_loop e last bs pl rows n bo arr tx log buf address msg fence first floor Me L Bounds Le W)
(replay_frame last y bs tx msg Ye))).
- destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me L Bounds Le W)as(_ & _ & High & Move & _).
split;[exact(epilogue_trans x e y (epilogue_frame x e Xe)(epilogue_trans e last y High (epilogue_frame last y Ye)))|].
intros O U.
exact(preserve_reservations_frame last y _ _ _ _ _ Ye O (Move O (preserve_reservations_frame x e _ _ _ _ _ Xe O U))).
Qed.

Lemma replay_balance (x y:T) child:
frame_record child ->epilogue_protected x y ->spendable y child=spendable x child.
Proof.
intros (L & Roof & _) (High & _).
change(w2n child+280<=2965299200)in Roof.
change(forall a,scratchStart<=w2n a ->memory y a=memory x a)in High.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.

Lemma history_failed_effect (x sn y:T) child (rec parent prev:word 64) rest bs pl rows n bo arr tx log buf msg fence first floor:
frame_record child ->mapped x ->scratchStart<=w2n rec ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
reserved_chain x bs tx msg fence first ((parent,prev)::rest) ->
parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first ->
state_frame sn=state_frame x ->has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->
gas_cell x child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,sn)=(None,y) ->
history_deposit_frame x y child rec parent prev rest bs tx msg fence first /\
replay_extension x y bs tx msg /\spendable y child<=spendable x child.
Proof.
intros Fr M Low Links Bounds Chain Park Eq K C NZ Run.
split;[exact(history_failed_frame x sn y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Low Links Bounds Chain Park Eq K C NZ Run)|].
destruct Park as((address & Live) & _).
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
assert(Err:gas_cell sn child 160<>panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(failed_replay_path sn y child Ms K C Err Run)as(e & last & Fe & W & Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct(history_replay_effect x y bs pl rows n bo arr tx log buf msg fence first floor address M Links Bounds Live
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye)))))as(Replay & High & _).
split;[exact Replay|rewrite(replay_balance x y child Fr High);reflexivity].
Qed.

Theorem history_caught_effect (s en z h last t:T) child (rec parent prev:word 64) rest tail err empty bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
scratchStart<=w2n rec ->reserved_chain s bs tx msg fence first ((parent,prev)::rest) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
parked_journal s ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first ->
current_chain s child rec tail ->separated_records child rec tail ->
history_deposit_frame s t child rec parent prev rest bs tx msg fence first /\
replay_extension s t bs tx msg /\spendable t child<=spendable s child.
Proof.
intros M Fr Act Empty Links Bounds Low Reserve Pre Run Caught Err Handler End Park Chain Geo.
split;[exact(history_caught_frame s en z h last t child rec parent prev rest err empty bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Empty Links Bounds Low Reserve Pre Run Caught Err Handler End Park)|].
destruct Reserve as(owns & Rt & Seg);destruct Park as((address & Live) & Sep).
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(recovery_held s h child bs tx msg fence first owns Fr Fee Rt)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).

destruct(recovery_seed s h child bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first floor
Fr Fee Bounds Live)as(L & MoveSep).
destruct(history_replay_effect h u bs pl rows n bo arr tx log buf msg fence first floor address
Mh (Lh Links) Bounds L (handler_replay_path h u Mh Restore))as(Replay & High & Move).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }

split.
{ set(builder:=BuilderKeyBuffer buf)in *.
pose proof Live as(_ & _ & _ & _ & _ & _ & _ & Tables & _).
destruct(recovery_resources s h bs pl rows n bo arr tx log builder msg fence first child Fr Fee Tables)
as(Pass & _ & FirstReplay).
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
destruct(recovery_resources u t bs pl rows n bo arr tx log builder msg fence first child Fr Change
(Move O (Pass O Tables)))as(_ & _ & FinalReplay).
exact(replay_trans s h t bs tx msg FirstReplay(replay_trans h u t bs tx msg Replay FinalReplay)). }
pose proof(recovery_credit u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
pose proof(replay_balance h u child Fr High)as U.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Pre;exact M).
assert(Eq:memory_globals en=memory_globals s)by(change(memory_globals(state_frame en)=memory_globals(state_frame s));now rewrite Pre).
pose proof(proj1(same_memory_chain s en child rec tail Eq Chain))as Ce.
pose proof(raised_credit en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(state_frame t)child<=spendable(state_frame s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(state_frame h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.

Theorem deposit_effect_from_normal (s:T) bs pl rows n bo arr tx log buf msg fence first floor
child rec parent prev message tail empty cut:
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
scratchStart<=w2n rec ->w2n child+280<=w2n parent ->frame_record parent ->
reserved_chain s bs tx msg fence first [(parent,prev)] ->
parked_journal s [(parent,prev)] bs pl rows n bo arr tx log buf msg fence first ->
current_chain s child rec tail ->separated_records child rec tail ->
(forall sn mid,reached QcX.finish_body s creation_finish_prefix sn ->
state_frame sn=state_frame s ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->cut<=clock mid ->
returned_deposit s s mid child message ->
history_deposit_frame s mid child rec parent prev [] bs tx msg fence first /\
deposit_reads s mid bs tx msg child /\spendable mid child<=spendable s child) ->
history_deposit_effect s bs tx msg fence first child rec parent prev message cut.
Proof.
intros M Fr Act Empty Links Bounds Low Above Fp Reserve Park Chain Geo Normal sn mid Path Eq K Ch Msg Run Time.
enough(Step:history_deposit_frame s mid child rec parent prev [] bs tx msg fence first /\
deposit_reads s mid bs tx msg child /\spendable mid child<=spendable s child).
{ destruct Step as(Frame & Replay & Pay);refine(conj Frame(conj Replay _)).
apply N.add_le_mono;[|exact Pay].
assert(Keep:forall i,i<=192 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i I;apply(proj1 Frame).
all:destruct Fp as(_ & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- destruct Geo as(_ & Gap & _);rewrite frame_slot_offset by lia;lia.
- apply(recovery_away child _ Fr);right;rewrite frame_slot_offset by lia;lia. }
unfold spendable,cell_nat;rewrite !Keep by lia;reflexivity. }
destruct(classic(gas_cell s child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ destruct(history_failed_effect s sn mid child rec parent prev [] bs pl rows n bo arr tx log buf msg fence first floor
Fr M Low Links Bounds Reserve Park Eq K Ch Fail Run)as(F & Re & P);exact(conj F(conj (or_introl Re) P)). }
assert(Z:gas_cell sn child 160=panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory s)).
destruct(deposit_frames _ _ _ _ _ _ Path (proj1 M) K Ch Msg Z Run)
as(d & done & Site & C & N & Same & [(rv & Body & End)|(err & h & last & Body & _ & Err & H & Handler & End)]).
- apply(Normal sn mid Path Eq K Ch Msg Run Time);split;[exact Zero|].
exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Body End))))).
- destruct(history_caught_effect s d done h last mid child rec parent prev [] tail err empty bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Empty Links Bounds Low Reserve (eq_trans Same Eq) Body H Err Handler End Park Chain Geo)as(F & Re & P);exact(conj F(conj (or_introl Re) P)).
Qed.
End QaUa.

Module QblO.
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
Import Qaw QlA QaSJ QaaR QaDX QagL Qc1 QmL Q3p QNX Qgu Qas QY QT QU Qd5 QjD QcX QZ Qaq QaK QQ QJ Qac Qag QaBe QaUa Q7O Q0t QHy QapA Qwm QYS Qhf Qi0 QaH Qqy QN Qam QbD QhV Qs0 Qad Qbk Qdp Qae.
Import Qaz Q8Q.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition history_publication_effect (en mid:T) child (rec:word 64) message bs tx msg fence first (frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached QcX.finish_body en (function_body guestFn_set_code)x ->
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) ->mapped x ->active_child x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=FLOOKUP(globals en)(strlit "frame_mem_ptr") ->
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") ->
gas_cell x child 160=panSem.Word(n2w 0) ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->has_word x(strlit "addr")key ->
gas_cell x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
preserves_reservations en x bs tx msg fence first ->caller_table_links x ->payment_code_target bs tx msg fence first x ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
memory_globals mid=memory_globals y ->memaddrs mid=memaddrs y ->be mid=be y ->
(forall a,w2n rec<=w2n a ->memory y a=memory x a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
caller_table_links y /\w2n(block_key_address bs)+59<=w2n tx /\preserves_regions x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment en p b len ->
forall a,contained_word b len a ->memory y a=memory x a).

Lemma history_returned_effect (en mid:T) child (rec parent prev:word 64) rest message bs pl rows n bo arr tx log builder msg fence first:
w2n rec<=w2n child ->runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
scratchStart<=w2n rec ->mapped en ->active_child en child ->frame_record child ->
reserved_chain en bs tx msg fence first ((parent,prev)::rest) ->caller_table_links en ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
history_publication_effect en mid child rec message bs tx msg fence first ((parent,prev)::rest) ->
history_deposit_frame en mid child rec parent prev rest bs tx msg fence first /\
deposit_reads en mid bs tx msg child /\spendable mid child<=spendable en child.
Proof.
intros Ord Tables Low M A Fr (owns & R & Seg) Links Ret (target & Read & Above0 & Held) Publish.
pose proof R as(hp & os & fs & ws & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(returned_setter_credit en en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Debit & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }

destruct(install_resources en x bs pl rows n bo arr tx log builder msg fence first _ _ Step Tables)
as(Pass & _).
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
assert(Tgt:payment_code_target bs tx msg fence first x).
{ rewrite (Msg Above0),Read in Cell;injection Cell as ->.
destruct(payment_reserved_query en bs tx msg fence first key Held)as(wide & T & Query).
exists key,wide;exact(conj Addr(conj(Pass wide T)Query)). }
destruct(Publish x y rv hp len key At Step Mx Ax (proj2 Safe (strlit "scratch_ptr") ltac:(cbn;tauto))
(proj2 Safe (strlit "frame_mem_ptr") ltac:(cbn;tauto))
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity) Zero Code Len Addr Cell Msg Small Bound Pass
(payment_runtime_frame en x bs tx msg fence first owns _ _ R Step Links) Tgt Body MG D B)
as(Wy & Ky & Caller & Limit & Reg & Park).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
2:{ split.
- right;split.
+ unfold gas_cell;rewrite Mem,Wy;[exact Zero|].
destruct Fr as(_ & Roof & _);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia.
+ exact(conj(caller_table_links_data y mid MG D B Caller)Limit).
- refine(N.le_trans _ _ _ _ Debit).
assert(Keep:forall i,i<=192 ->gas_cell mid child i=gas_cell x child i).
{ intros i I;unfold gas_cell;rewrite Mem;apply Wy.
destruct Fr as(_ & Roof & _);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
unfold spendable,cell_nat;rewrite !Keep by lia;reflexivity. }
split;[intros q Above Off;rewrite Mem,(Wy q Above);apply(proj1 Safe);[lia|exact Off]|].
split;[intros k I;rewrite Glb,(Ky k I);exact(proj2 Safe k I)|].
split.
- intros Q Tq;destruct(Reg Q (Pass Q Tq))as(Q1 & R1 & Sub).
exists Q1;split;[|exact Sub].
exact(runtime_tables_heap_frame y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb) ltac:(intros;now rewrite Mem)).
- intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _ (proj1(Seg p r I b len0 Part)))as(_ & _ & End).
destruct Cell0;lia.
Qed.

Lemma deposit_effect_at_finish (start x en:T) bs pl rows n bo arr tx log buf msg fence first floor
child rec parent prev message rest cut:
mapped en ->banked_buffer_head start x ->epilogue_protected x en ->
return_parent x en child rec parent prev (n2w 2) message rest ->
caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
history_parked_entry bs pl rows n bo arr tx log buf msg fence first en ->
parked_journal en [(parent,prev)] bs pl rows n bo arr tx log buf msg fence first ->
payment_finish_frames en bs tx msg fence first ->
(forall sn mid,reached QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->cut<=clock mid ->
returned_deposit en en mid child message ->
history_publication_effect en mid child rec message bs tx msg fence first [(parent,prev)]) ->
history_deposit_effect en bs tx msg fence first child rec parent prev message cut.
Proof.
intros Me Bank High (Chain & _ & _ & Fc & Low & Gap & Ahead & Fr & Room & A & R & Link) Links Geo
(Joint & ev & r & p & pr & k & m & Stack & Lk & Above & _ & _ & _ & _ & _ & _ & Reserve & _) Park Frames Create.
destruct(epilogue_chain start x en child rec _ Bank Chain Low High)as(Ce & Sep).
pose proof Stack as(Ev0 & Cur0 & (empty & Empty) & _);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Lk as(P0 & P8 & _).
pose proof Link as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
refine(deposit_effect_from_normal en bs pl rows n bo arr tx log buf msg fence first floor child rec parent prev message
_ empty cut Me Fc (proj1 Ce) Empty Links Geo Low Above Fr Reserve Park Ce Sep _).
intros sn mid Path Eq K Ch Msg Run Time Ret.
refine(history_returned_effect en mid child rec parent prev [] message bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
ltac:(lia) (proj1(proj1(proj1 Joint))) Low Me (proj1 Ce) Fc Reserve Links Ret _ (Create sn mid Path Eq K Ch Msg Run Time Ret)).
pose proof(proj1 Ret)as Zero.
destruct Frames as(kid & slot & par & Active & Current & _ & _ & _ & kind & pm & Tag & Msg0 & Target).
unfold active_child in Active;rewrite (proj1 Ce) in Active;injection Active as <-.
rewrite (proj1(proj2 Ce)) in Current;injection Current as <-.
rewrite (proj1(proj2(proj2 Link))) in Tag;injection Tag as <-.
rewrite (proj2(proj2(proj2 Link))) in Msg0;injection Msg0 as <-.
exact(Target eq_refl Zero).
Qed.
End QblO.

Module QYU.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_setter_at (en:state 64 HostMemory.HostMemory) lower (GoalAt:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->Prop):=
forall u v hp len rv,reached QcX.finish_body en(function_body guestFn_set_code)u ->
payment_code_target bs tx msg fence first u ->
has_word u(strlit "code")hp ->has_word u(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
G u ->GoalAt u v.

Definition history_setter_heap (u v:state 64 HostMemory.HostMemory):=
preserves_reservations u v bs tx msg fence first /\
forall more,runtime_tables_owning u bs tx msg fence first more ->
forall b l watch,more b l ->w2n arr+128<=w2n b ->contained_word b l watch ->
memory v watch=memory u watch.

Definition history_setter_cells (u v:state 64 HostMemory.HostMemory):=
forall w,scratchStart<=w2n w ->history_order u w ->history_keys u v /\memory v w=memory u w.

Lemma history_finish_from_creation start s lower sel:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver s ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall b len,sel b len ->owns b len) ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall en,reached driver s QcX.finish_body en ->creation_journal_names en log ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->
history_code_accounts QcX.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
(forall en,reached driver s QcX.finish_body en ->creation_journal_names en log ->
history_setter_at en lower history_setter_heap) ->
(forall en,reached driver s QcX.finish_body en ->creation_journal_names en log ->
history_setter_at en lower history_setter_cells) ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel.
Proof.
intros M0 Addr Root Sponge Floor Arr M Owned Room Geo Cover Heads Storage Incl Stored Words Heap Cells a b At Done E Cut Origin Ga ep Epi Kind Path Arm Ge
en r z Here Edge Entry Run Flow Time Gn Frames.
split.
2:{ intros base len p Sel Low Top Cell.
refine(history_creation_from_code en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _ Path Here))
Owned Room _ _).
2:{ refine(history_set_code_word start en lower QcX.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Here)))
Sponge Floor Arr _ _ _ _).
- destruct Cell;lia.
- exists base,len;exact(conj(Incl base len Sel)Cell).
- intros q size [Reg|[-> ->]];[exact(Cover q size Reg)|exact Owned].
- intros wide Sub.
assert(At0:payment_origin L s a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a At0)as(frames & Head).
assert(Names:creation_journal_names a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(history_code_updates QcX.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p (path_mapped _ _ _ _ Ma Hit) _ Geo
(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) Hit Names)
ltac:(split;reflexivity) Room base len (Sub _ _ (Incl base len Sel)) Low Cell _).
+ intros q size [Reg|[-> ->]];apply Sub;[exact(Cover q size Reg)|exact Owned].
+ intros more Next.
exact(Words en (reached_trans _ _ _ _ _ _ At Hit)
(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) Hit Names)
base len p Sel Low Top Cell more (fun b n O=>Next b n(Sub b n O))). }
pose proof(proj1(proj1 Gn))as(hp & os & fs & ws0 & _ & _ & _ & _ & Tx & Fence & _).
destruct Cell;lia. }
destruct Origin as(x & Pr & On & Low & Same & Hist).
destruct(Heads x Hist On ltac:(lia))as((Bank & _) & Packet & _).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite <-Same;exact Ma).
pose proof(caller_table_links_frame a x (eq_sym Same) (proj2(proj1 Ga)))as Links.
assert(High:epilogue_protected x en).
{ destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(A & C & _).
pose proof(Storage x Hist On ltac:(lia) ev rec tail (conj A(conj C Spill)))as Head.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo (proj2(proj1 Ga)) (storage_head_eq _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head) Epi)as(_ & Protected & _).
exact(epilogue_trans x a en(epilogue_frame x a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry))). }
destruct(selected_parent start x ep en Bank Kind Entry High)
as(child & rec & parent & prev & kind & pm & rest & Chain & _).
pose proof(Storage x Hist On ltac:(lia) child rec _ Chain)as Head.
refine(history_success_from_head start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames (proj2 Gn) Mx Bank Chain Packet Links Geo Head Same Epi Entry
(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ Path Here))
(proj1(proj1 Gn)) Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
assert(Gu:G u).
{ refine(conj(registered_table_heap_frame en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me (proj1 Gn) Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
assert(Names:creation_journal_names a log).
{ pose proof(storage_head_eq _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)as H.
destruct H as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
destruct(Heap en (reached_trans _ _ _ _ _ _ At Hit)
(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) Hit Names)
u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move & Keep).
pose proof(Cells en (reached_trans _ _ _ _ _ _ At Hit)
(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) Hit Names)
u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->history_order u w).
{ intros w Bound.
destruct Bank as(ev & slot & tail & root & stack & Ex & _).
destruct(proj1 Ex)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & _).
destruct Cursor as(sp & Ptr & Limit0).
rewrite (proj1(proj2 High)) in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as <-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High)) by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High)) by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec (Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O & R & Seg).
destruct(Seg p q I base size Rel)as(Held & Above).
refine(Keep O (Pass O R) base size w Held _ Cell).
destruct Geo as(_ & _ & _ & Tx & _).
destruct R as(h & os & fs & ws0 & _ & _ & _ & _ & TF & FM & _);lia.
Qed.
End Driver.
End QYU.

Module Q4T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qcx QmQ QaDW QY QaT Qfm Qbf QcY Qaj Qeq Qab QaN Qer QrD Qac QUD QnH Q8R Qar QaF Qad.
Import Qap QbF QaE Qb1 QbA QQ QaR QdF Qai QJ QbYZ QMO QbY0 QaT9 QBa QmD Qqi QQD QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QSp QWC QYo.

 
Theorem inclusive_prefix_relocations input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
payment_meter_origin head lower Live ->storage_buffers head (lower+1+1) Live ->
motion_writer_steps start head (lower+1) bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
live_history Live head x ->protected_driver start bs pl rows n bo arr tx log buf msg fence first x) ->
forall last,live_history Live head last ->lower<clock last ->history_relocations head (clock last-1).
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads last Past Time.
set(cut:=clock last-1).
assert(Bound:lower<=cut)by(unfold cut;lia).
assert(Ready:forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
cut<clock x ->live_history Live head x).
{ intros x Pr _ C;exact(earlier_history Live head last Past x Pr ltac:(unfold cut in *;lia)). }
refine(history_after_workspace input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D Site _ _ Front Before After _ _).
- intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia)).
- intros tag s scratch frame A T;exact(P tag s scratch frame A ltac:(lia)).
- intros x Pr On T;exact(Heads x Pr On ltac:(lia) (Ready x Pr On T)).
- clear Past;intros x y j Past On Run Next Low W Old hp ws item next Hp X Y Change.
pose proof(Ready y (prefix_next _ _ _ Past On Run) Next Low)as Hy.
destruct(history_live_edge Live head x y Past On Run Next Hy)as(Lx & Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Diff:state_frame y<>state_frame x).
{ intro E;revert Change;unfold descriptor_change,gas_cell.
rewrite(f_equal (@memory 64 HostMemory.HostMemory) E:memory y=memory x).
intros[N|(? & _ & N)];exact(N eq_refl). }
pose proof(Ready x Past On ltac:(lia))as Hist.
destruct(Writers x y j Past On Run Next ltac:(lia) W Lx Hist Ly Old Diff)as(End & Call).
split;[intro C;exact(proj2(End C) hp ws item next Hp X Y)|].
intros pc u op a NC Pc Visit Fetch Exec Back No Rest.
assert(TimeX:lower+1<=clock x)by lia.
destruct(QdF.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Visit))as Code.
assert(LocalSite:reached driver head frame_dispatch_call a)
by exact(reached_iteration_dispatch _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
refine(proj2(Call pc u op NC Pc Visit Fetch Exec Back No LocalSite _) hp ws item next Hp X Y).
apply(packet_remaining_byte a op);[|exact No|].
+ intros[[[Ar|B]|T]|Mem];apply Rest;unfold placed_workspace.
* now left.
* right;now left.
* right;right;now left.
* right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(lia) Lx Hist a op eq_refl LocalSite Fetch No Mem)].
+ intros Range;exact(payment_dispatch_ranges start a x (proj1 M) Visit eq_refl
(Fuel x Past On TimeX Hist a op eq_refl LocalSite Fetch (or_introl Range))).
Qed.
End Q4T.

Module QHQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBn Qy1 Qs3 QqJ QC8 Qgu QY Qbf QbF QaK Qak Qeq Qb1 QbA QQ QaR QdF Qai QaN QJ QmD QBa QaLA QN QG QaF QZS Qay QT Qav QbYZ QaO Qdv Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition history_meter_edges {F}(start head:state 64 F) lower (Live Extra:state 64 F->Prop):=
forall x y,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->live_history Live head x ->Live x ->Live y ->
past_meter head (clock y) ->Extra x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Lemma history_meter_sites {F}(head:state 64 F) lower Live:
past_meter head lower ->payment_meter_origin head lower Live.
Proof.
intros Past x Prefix On Time _ a b _ _ _ _.
destruct(Past x Prefix On ltac:(lia))as(base & n & (G & ev & rec & E & _ & Al & _) & Cap).
split;[exists n;split;[exact G|unfold spill_row_cap;lia]|].
intros child H;unfold active_child in H,E;rewrite E in H;injection H as <-;exact Al.
Qed.

Theorem history_meter_cut input ctxt s0 k head lower Live limit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
metered_head(initial_frames head) ->lower<=limit ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->limit<clock x ->
live_history Live head x /\local_block x) ->
(forall cut,lower<=cut ->payment_meter_origin head cut Live ->
forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut<clock x ->banked_buffer_head start x) ->
history_meter_edges start head lower Live (banked_buffer_head start) ->past_meter head limit.
Proof.
intros D start M Root U P Seed Low Earlier Banks Due.
assert(Go:forall n cut,clock head<=cut+n ->limit<=cut ->meter_steps head cut).
{ induction n as[|n IH]using N.peano_ind;intros cut Bound Le.
- intros x y Past On Run Next Time.
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached head y
(Qb1.prefix_next head x y Past On Run)));lia.
- pose proof(IH (cut+1) ltac:(lia) ltac:(lia))as Older.
pose proof(meter_past head (cut+1) Seed Older)as Prev.
assert(LocalSteps:local_meter_steps start head cut).
{ apply(writer_meter_sound input ctxt s0 k head cut D M Root
(fun x Pr On Time=>proj2(Earlier x Pr On ltac:(lia)))).
intros x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(proj1(Earlier y (Qb1.prefix_next head x y Pr On Run) Next ltac:(lia)))as H.
destruct(history_live_edge Live head x y Pr On Run Next H)as(A & B).
refine(Due x y Pr On Run Next ltac:(lia) (proj1(Earlier x Pr On ltac:(lia))) A B
_ Bank Arena base credit Meter Cap j Work Pending).
rewrite Eq;exact Prev.
+ destruct(Older x y Pr On Run Next ltac:(lia) base credit Meter Cap)as(m & (Gas & Al) & Max).
split;[exact Al|intros e _ _ _ _;exists m;auto]. }
intros x y Pr On Run Next Time base credit Meter Cap.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(Banks (cut+1) ltac:(lia) (history_meter_sites head _ Live Prev) x
(proj1(Earlier x Pr On ltac:(lia))) On ltac:(lia))as Bank.
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Pr))as At.
pose proof(consumer_arenas start x frame_loop lower M (declaration_base _ _ _ D) U P eq_refl At ltac:(lia))as Ar.
destruct(LocalSteps x y Pr On Run Next Time Bank Ar base credit Meter Cap)as(Al & Other).
destruct(banked_debit start x y credit (path_mapped _ _ _ _ M At) Ar Bank Run (proj1 Meter) Other)as(m & Gas & Max).
exists m;exact(conj(conj Gas Al)Max). }
exact(meter_past head limit Seed (Go (clock head) limit ltac:(lia) (N.le_refl _))).
Qed.
End QHQ.

Module Q1N.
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
Import alignment.
Import Qcw Qcx Qby Qde Qil QbL Qac QiB QN Qam Qar Qad QbV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Ql2 QKp QJ7 Qdq Qbj Qdo.


Import QlR Qj1 Qlg QjV QrE Qii.

Import QHl Qpi QkV Qzz Qtj.

Import Qmf QDn QQ.

 
Lemma prior_reads_step {F}(s t:state 64 F)dir bound hp top parts records zones ix:
history_reads_within s dir (heap_reads bound) ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall c l,directory_read_piece s hp dir parts records zones c l \/instance_segments ix c l ->
forall a,contained_word c l a ->memory t a=memory s a) ->
history_reads_within t dir (heap_reads bound).
Proof.
intros(h & ps & rs & zs & Old & Read & Idx & Lists) D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold heap_ptr_at in H,P;rewrite H in P;now injection P).
subst h.
set(req:=necessary_record s hp dir).
pose proof(minimize_directory _ _ _ _ _ _ Old)as Mini.
assert(Seen:history_frozen s dir (w2n bound) ps req zs ix).
{ exists hp;split;[exact Mini|split;[split;[|exact Idx]|auto]].
intros c l J;exact(Read c l (necessary_piece _ _ _ _ _ _ _ _ _ _ Old J)). }
assert(W:forall c l,directory_read_piece s hp dir ps req zs c l ->
forall a,contained_word c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l (or_introl(necessary_piece _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(history_frozen_step s t dir _ ps req zs ix hp top Seen M (proj1 D) Ptr Grow Dom Byte A I
ltac:(intros c l [J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))
as(stop & New & (R & Ix) & _).
exists stop,ps,req,zs;refine(conj New(conj R(conj Ix _))).
refine(resident_reads_frame s t hp dir ps req zs _ _ W).
intros ad J;exact(Lists ad (J _ _ _ Old)).
Qed.

Lemma prior_reads_seed (s:S)dir bound:
history_reads_within s dir (heap_reads bound) ->
(forall hp,heap_ptr_at s hp ->w2n bound<=w2n hp) ->
history_read_seed s (bounded_reads (heap_reads bound)).
Proof.
intros(h & ps & rs & zs & D & Read & Idx & Lists) Low hp name Ptr G.
rewrite(proj1(proj2 D))in G;injection G as <-.
specialize(Low hp Ptr).
assert(Ext:forall p k,heap_reads bound p k ->bounded_reads(heap_reads bound)hp p k).
{ unfold bounded_reads,heap_reads;intros;split;lia. }
exists h,ps,rs,zs;refine(conj D(conj _ (conj _ _))).
- intros p k J;exact(Ext p k(Read p k J)).
- intros ix N R p k J;exact(Ext p k(Idx ix N R p k J)).
- intros ad J k;exact(resident_list_enlarge s _ _ ad _ _ Ext (Lists ad J k)).
Qed.

Lemma prior_reads_limits (s:S)dir bound:
history_reads_within s dir (heap_reads bound) ->
history_read_limit s dir (w2n bound) /\history_zone_gap s dir bound (dimword 64).
Proof.
intros(h & ps & rs & zs & D & Read & Idx & Lists).
split;[exists h,ps,rs,zs;exact(conj D(conj Read Idx))|].
exists h,ps,rs,(common_list_zones zs (fun _ _=>heap_reads bound)).
split;[exact(resident_directory s h dir ps rs zs _ D Lists)|].
intros ad j b n Known [_ (p & len & Bound & Lo & Hi)].
unfold heap_reads in Bound;left;lia.
Qed.
End Q1N.

Module QaeZ.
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
Import extra.
Import HostMemory.
Import Qik Qcx Qbqt QaDW Qah Qbf QbF Qeq Qb1 QbA QQ Qab QnH QN Qam Qar Qad.
Import Qbfl Qew QhY Qdo QbL Qeh.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QpF.
 
Theorem history_cache_prefix (head:S) lower tx packet old:
mapped head ->w2n tx<=w2n packet ->
(exists ws,witness_storage_cache head tx ws old) ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
exists ws item,live_cache x ws item) ->
packet_growth head lower packet ->
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
forall ws item,live_cache x ws item ->cache_separation_step tx old item.
Proof.
intros M C (w0 & First) Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next (hp & _ & _ & _ & _ & New).
rewrite(same_history_item head tx hp w0 w old next First New).
intros p k _ _ _ Clear;exact Clear.
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws & item & Cache).
intros w next New.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a P))as Ma.
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock a) (proj1 Ma) eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct(classic(descriptor_change a b ws (table_address item)))as[Change|Same].
+ destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit & Carry).
intros p k L W Bound Clear.
exact(Carry p k L W ltac:(lia)(IH ws item Cache p k L W Bound Clear)).
+ pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End QaeZ.

Module Qbjq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QZ Qcdp QyN Qh1 QqS Qsg.
Import Qub QDn QPM Qii QgZ QbiC QcWQ QaKK QkC Quk QbSL Qr2 Qpm Qac QaQ Qhz QiB QrA Qas Qaw Qam.
Import HostMemory.
Import Qbn Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma history_limits_frame (s t:S) dir tx:
state_frame t=state_frame s ->history_scan_limits s dir tx ->history_scan_limits t dir tx.
Proof.
intros E (L & h & ps & rs & zs & D & Gap).
split;[exact(history_limit_same s t dir _ E L)|].
exists h,ps,rs,zs;split;[exact(catalog_directory_same_frame s t h dir ps rs zs E D)|exact Gap].
Qed.

 
Theorem history_scan_slab (s:S)bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64)
msg fence first hp sources:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let bytes:=w2n stop-w2n packet in
runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
history_scan_limits s dir tx ->
runtime_tables_owning s bs tx msg fence first(fun b len=>owns b len \/storage_iterator_segments sources b len) ->
(forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p) ->
heap_ptr_at s hp ->w2n msg+176<=w2n packet ->message_warm_order s msg ->
source_carry s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp-w2n fence)
(storage_iterator_segments sources).
Proof.
intros owns bytes Packet (Reads & h & ps & rs & zs & D & End) Tables Above Ptr Room (A & K).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & _).
pose proof(history_catalog_meet s bs pl rows n bo arr tx log buf cell dir floor packet bytes (w2n tx) (w2n fence)
Packet Reads ltac:(lia))as Together.
assert(Gap:history_zone_gap s dir fence (dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(End ad j b len R Z);pose proof(w2n_lt b);unfold segment_apart in *;lia. }
split.
- exact(register_scan_from_warm_order_slab s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp
(runtime_base s bs tx msg fence first owns _ Tables) (or_intror(conj eq_refl eq_refl)) ltac:(lia) Ptr
(history_bounded_scan s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap) A K).
- split;[exact Tables|split;[intros b k a J C;reflexivity|]].
refine(kai_seed s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) sources _ Above).
destruct Together as(top & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (_ & Limit) & _).
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]);exact Limit.
Qed.
End Qbjq.

Module Qum.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaw Qas Qbn Qn4 QgZ Qdh QkC Quk QaZh QyN Qac Qub Qbjq QaQ Qar Qpm QEx Qad QapQ QBp.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition history_source_publication (t before:S)bs pl rows n bo arr tx log buf msg fence first packet stop :=
runtime_tables_owning t bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) /\
memaddrs before=memaddrs t /\be before=be t /\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals t)k).

Theorem history_source_seed (tailfin before b:S)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 sources:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
runtime_lookup_layout tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
storage_iterator_rows tailfin hp0 sources(storage_iterator_segments sources) ->
heap_ptr_at tailfin hp0 ->
(forall r,List.In r sources ->table_bytes r=32 ->
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))r) ->
(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) ->
96<=bytes ->w2n msg+176<=w2n packet ->
runtime_registered_packet b bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
history_scan_limits before dir tx ->message_warm_order b msg ->
state_frame b=state_frame before ->
(forall p k,storage_iterator_segments sources p k ->w2n packet+96<=w2n p /\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp0-w2n fence) (storage_iterator_segments sources).
Proof.
intros owns bytes (Tables & Db & Bb & Keep & Keys) Layout Rows H0 Sep Floor Len Msg Packet Limits Warm Frame.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:heap_ptr_at before hp0)by(unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/ storage_iterator_segments sources p k).
pose proof(tailfin_ext_runtime tailfin tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm sources hp0 _ owns
Tables Layout eq_refl eq_refl eq_refl Sep Rows H0)as Et.
pose proof(publish_runtime_tables tailfin before bs tx msg fence first ext packet bytes Et (or_introl Own) Len ltac:(lia) ltac:(lia) Msg Fit
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Db Bb Keep)as Eb.

assert(Above:forall p k,storage_iterator_segments sources p k ->w2n packet+96<=w2n p).
{ intros p k (r & I & W & J);pose proof(reusable_table_start tailfin hp0 r p k (proj1(Rows r I W)) J);pose proof(Floor r I W);lia. }
split.
- intros p k J;split;[exact(Above p k J)|].
pose proof(proj2(proj2(storage_segments_in_heap tailfin hp0 sources _ Rows H0 p k J))hp0 H0);lia.
- assert(Ptr:heap_ptr_at b hp0).
{ change(heap_ptr_at(state_frame b)hp0);rewrite Frame;exact Hb. }
refine(history_scan_slab b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources
Packet (history_limits_frame before b dir tx Frame Limits)
(runtime_tables_frame before b bs tx msg fence first ext Frame Eb) _ Ptr Msg Warm).
intros p k J;pose proof(Above p k J);lia.
Qed.
End Qum.

Module QvV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QZ Qcdp QyN Qac QaQ Qam Qh1 QqS Qpm Qsg.
Open Scope N_scope.

 
Definition iterator_publication {F}(t before:state 64 F) tx packet :=
storage_outer_snapshot t before tx /\
FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx) /\
forall p len a,segment_apart p len packet 96 ->contained_word p len a ->
memory before a=memory t a.

Lemma publish_history_iterator {F}(t before:state 64 F)bs tx msg fence first owns packet bytes:
runtime_tables_owning t bs tx msg fence first owns ->owns packet bytes ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
memaddrs before=memaddrs t ->be before=be t ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals t)k) ->
iterator_publication t before tx packet.
Proof.
intros Tables Own Len Room Fit Dom Byte Keep Keys.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
split.
- exact(conj Dom(conj Byte(publish_outer_words t before bs tx msg fence first owns packet bytes
Tables Own Len ltac:(lia) ltac:(lia) Room Fit Keep))).
- split;[rewrite Keys by(cbn;tauto);exact Ts|].
intros p len a Gap (Lo & Hi);apply Keep;intros i I E;subst a.
rewrite frame_slot_offset in Lo,Hi by lia;unfold segment_apart in Gap;lia.
Qed.

Theorem history_iterator_at_builder {F}(t before b:state 64 F)tx packet hp outer sources:
iterator_publication t before tx packet ->state_frame b=state_frame before ->
storage_iterator_directory t tx hp outer sources ->
storage_iterator_rows t hp sources(storage_iterator_segments sources) ->
storage_iterator_directory b tx hp outer sources /\
((forall p len,storage_iterator_segments sources p len ->segment_apart p len packet 96) ->
storage_iterator_rows b hp sources(storage_iterator_segments sources)).
Proof.
intros (Snap & Ts & Keep) Frame Directory Rows.
pose proof(storage_iterator_directory_snapshot t before tx hp outer sources Directory Snap Ts)as AtBefore.
split.
- refine(storage_iterator_directory_snapshot before b tx hp outer sources AtBefore
(storage_outer_snapshot_frame before before b tx Frame (storage_outer_snapshot_start before tx)) _).
change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));now rewrite Frame.
- intro Clear;refine(storage_iterator_rows_frame before b hp sources _ Frame _).
refine(storage_iterator_rows_kept t before hp sources _ Rows (proj1 Snap)(proj1(proj2 Snap)) _).
intros p len a J;exact(Keep p len a (Clear p len J)).
Qed.

Lemma history_iterator_after_accounts {F}(b mid:state 64 F)tx hp outer sources (Y:word 64->N->Prop):
storage_iterator_directory b tx hp outer sources ->
storage_iterator_rows b hp sources(storage_iterator_segments sources) ->
storage_outer_snapshot b mid tx ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord tx) ->
(forall p len,storage_iterator_segments sources p len ->Y p len) ->
owns_kept(storage_iterator_segments sources)b mid ->
storage_iterator_directory mid tx hp outer sources /\storage_iterator_rows mid hp sources Y.
Proof.
intros Directory Rows Snap Ts Incl Keep.
exact(conj(storage_iterator_directory_snapshot b mid tx hp outer sources Directory Snap Ts)
(storage_iterator_rows_extend b mid hp sources _ Y Rows (proj1 Snap)(proj1(proj2 Snap)) Incl Keep)).
Qed.
End QvV.

Module QbNV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QbRC Qas Qre QpP QZF Qahd QoW Qar.
Open Scope N_scope.

 
Theorem history_floor_meet {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames low:
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
(exists addr,floored_live x bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first low) ->
exists address lo prior,w2n tx<=lo /\low<=lo /\
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
pointer_floor lo prior /\
registered_gap x prior (packet_observed bs tx msg fence first x frames lo).
Proof.
intros(_ & _ & _ & address & old & prior & Lower & Live & Floor & Gap)
(addr & other & Second & High).
assert(addr=address).
{ pose proof Live as(_ & _ & _ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _).
pose proof Second as(_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(intersect_storage x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior other Live Second)
as(small & Meet & Spec).
exists address,(N.max old low),small;split;[lia|split;[lia|split;[exact Meet|split]]].
- intros p J;destruct(proj1(Spec p)J)as(A & B);exact(N.max_lub _ _ _ (Floor p A)(High p B)).
- intros hp q H R J b len c k Ob S.
refine(Gap hp q H R (proj1(proj1(Spec _)J)) b len c k _ S).
destruct Ob as[A|(Above & Tail)];[now left|right;split;[lia|exact Tail]].
Qed.
End QbNV.

Module QcfG.
Import QbNV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qaw QkF Qcx QmB QaeW Qc1 QmL Qa68 Qas QY QgU Qah QQ Qkf QnH QpP QN Qam Qar QkW Qad.
Import Qit Qd5 QaJ Qre Qa0E QaE QhY QZF Qahd QpJ.
Import Qdp QoW QaH.
Import list.
Import extra.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Theorem history_replay_rows {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->group_pass x y log ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
forall low,(exists addr,floored_live x bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first low) ->
exists address lo,low<=lo /\

selected_live bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first
(fun r=>forall ws item,live_cache x ws item ->apart_from(instance_segments r)item) y lo.
Proof.
intros M Links (Before & After & Bo & Arr & _) Run Pass
Store low Extra.
pose proof Store as((ws & item & Gaps & Placed & Live & Rt) & _).
destruct(history_floor_meet x bs pl rows n bo arr tx log buf msg fence first frames low Store Extra)
as(address & lo & prior & Lower & High & Rx & Floor & Gap).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof Rx as(rn & inner & _ & _ & Dir & _ & Tables & _).
pose proof Tables as(h & os & fs & wm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
pose proof(registered_replay x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia) Ord Low Regs Before ltac:(lia) Run Rx)as Ry.
destruct(registered_replay_rows y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L & Rows & Only).
exists address,lo;split;[exact High|exists L;split;[exact Rows|]].
intros r I w q Fresh c k b len S Seg.
destruct(live_cache_unique x ws item w q Live Fresh)as(-> & ->).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & old & fresh & warm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(proj1(ExtY top old fresh warm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
assert(Prev:forall hp row,heap_ptr_at x hp ->reusable_instance_ready x hp row ->
registered_storage_table prior(table_address row) ->forall u j,instance_segments row u j ->segment_apart b len u j).
{ intros hp row P R Reg u j Part.
destruct(N.le_gt_cases (w2n b+len) lo)as[Small|Large].
- pose proof(proj1(inner_segment_span x hp row u j R Part)).
pose proof(Floor _ Reg);left;lia.
- apply(Gap hp row P R Reg b len u j);[|exact Part].
right;split;[lia|exists ws,item;auto]. }
pose proof(proj2(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len
Rx Rt (or_intror(or_intror Seg)) Pass Prev)top r(proj1 Layout)Ready(Only r I)c k S)as Clear.
unfold segment_apart in Clear|-*;tauto.
Qed.
End QcfG.

Module Qqz.
Import Qre.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qaw QkF Qcx QmB QaeW Qc1 QmL Qa68 Qas QY QgU Qah QQ Qkf QnH QpP QN Qam Qar QkW Qad.
Import QcfG Qa0E QqS Qpm Qdh Qn4 Qur QJ Qac Qdp Qd5 QhY QaH.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition history_iterator_at {F}(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
exists hp0 outer sources hp old fresh warm,
heap_ptr_at t hp0 /\storage_iterator_directory t tx hp0 outer sources /\
storage_iterator_rows t hp0 sources(storage_iterator_segments sources) /\
(forall w q,live_cache before w q ->apart_from(storage_iterator_segments sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
runtime_lookup_layout t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm /\
forall row,List.In row sources ->table_bytes row=32 ->
low<=w2n(table_address row) /\
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))row.

Definition history_iterator {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
forall low,(exists addr,floored_live x bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first low) ->
history_iterator_at low t before bs pl rows n bo arr tx log buf msg fence first.

Lemma history_iterator_back {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:
history_iterator x t t bs pl rows n bo arr tx log buf msg fence first ->
(forall w q,live_cache before w q ->live_cache t w q) ->
history_iterator x t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Initial Back low Extra;destruct(Initial low Extra)as(h & outer & src & hp & o & f & a & Ptr & Dir & Ready & Clear & Other).
exists h,outer,src,hp,o,f,a.
exact(conj Ptr(conj Dir(conj Ready(conj (fun w q Q=>Clear w q(Back w q Q)) Other)))).
Qed.

 
Theorem history_return_rows {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor ws item:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,ep) ->group_pass x ep log ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(root_finish,ep)=(None,fin) ->state_frame t=state_frame fin ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
live_cache x ws item ->live_cache t ws item ->
history_iterator x t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Links Bounds Epi Pass Store Root End Bs Ts Old New low Extra.
destruct(history_replay_rows x ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Epi Pass Store low Extra)
as(address & lo & Low & Live).
pose (Good:=fun r=>forall w q,live_cache x w q ->apart_from(instance_segments r)q).
destruct(selected_live_heap bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first Good t lo
(or_intror(ex_intro _ ep(ex_intro _ fin(conj(mapped_preserved _ _ _ _ Epi M)(conj Live(conj Root End)))))))
as(s & Safe & Mem & Dom & Byte & Heap).
destruct(selected_return_extract bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first Good t s lo Safe Mem Dom Byte Ts)
as(hp0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peers & Floor & Pair & Layout & Sep).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(H:forall p,heap_ptr_at s p ->heap_ptr_at t p)by(unfold heap_ptr_at;now rewrite Heap).
refine(conj(H _ Ptr)(conj Dir(conj Rows(conj _(conj Floor(conj Pair(conj _ _))))))).
- intros w q Q b len c k (r & I & W & S) B.
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
exact(Peers r I W ws item Old b len c k S B).
- pose proof Layout as(P & Al & Lim & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(runtime_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout
(H _ P) Al (conj(N.le_refl _)Lim) _ _ Dom Byte _).
+ now rewrite Bs,Bs0.
+ now rewrite Ts,Ts0.
+ intros;now rewrite Mem.
- intros r I W;destruct(Sep r I W)as(High & Clear & _);split;[lia|exact Clear].
Qed.
End Qqz.

Module QadC.
Import Qj1 Q1N.
Import Qub QDn.
Import QoX.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qcx QaDW Qju Qax Qbf QbF Qcv QbR Qcd Qeq Qb1 QbA QaR Qf2 QgR Qan QJ Qbfl QnH QaP QeO Qaa QN.
Import Qab Qd0 Qah Qby QdF Qii QmD Qde Qad Qam QQ Qac Qae QMO Qaf QiB QjV Qar.
Import QlR Qa0V QTe QpP Qa68 QaeW QmL QgU Qas Qur QBT QyN QZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Q4k.

 
End QadC.

Module QbEQ.
Import Qj1 Q1N.
Import Qgo.
Import QaUZ QBT.
Import QYA.
Import Qgk Qbxx.
Import Qre.
Import Qub QDn.
Import Qqz.
Import QoX.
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
Import Qaw Qit Qcx QaeW QhY Qc1 QmL QaKL Qas Qd5 QKR Qr7 QbF Qak Qeq QaE Qb1 QbA QQ QaR QdF Qab QJ Qac Qkf Q5B QmD Qqi QbTj QpP QbNU QBT QN QG Qad Qdp.
Import Q4k.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma receipt_history_restore {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(epilogue_call,x)=(None,ep) ->
caller_table_links ep /\receipt_cache_owner ep bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
preserves_reservations x ep bs tx msg fence first /\
epilogue_protected x ep /\group_pass x ep log /\
exists ws item,live_cache x ws item /\live_cache ep ws item.
Proof.
intros M Bounds Links H Run.
pose proof H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
pose proof State as(_ & _ & _ & _ & (hp & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits) & _).
assert(Reg:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Limits _ _ Reg))as Low.
enough(Parts:caller_table_links ep /\epilogue_protected x ep /\group_pass x ep log /\preserves_reservations x ep bs tx msg fence first).
{ destruct Parts as(Callee & High & Groups & Pass).
destruct(storage_head_epilogue x ep bs pl rows n bo arr tx log buf msg fence first frames M (proj1 Bounds) Low Run
High Groups Pass H)as(A & B).
exact(conj Callee(conj A(conj Pass(conj High(conj Groups B))))). }
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ split;[exact(caller_table_links_frame x ep Eq Links)|].
exact(conj(epilogue_frame x ep Eq)(conj(pass_frame x ep log Eq)(preserve_reservations_frame x ep _ _ _ _ _ Eq))). }
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds
(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))) W)as(_ & LastLinks & High & Move & Groups).
split;[exact(caller_table_links_frame last ep Fl LastLinks)|].
split;[|split].
- exact(epilogue_trans x e ep (epilogue_frame x e Fe)(epilogue_trans e last ep High(epilogue_frame last ep Fl))).
- apply(pass_end x last ep log Fl).
intros b len extra A B Fit G.
destruct(Groups b len extra A B ltac:(intros p P;apply(Fit p);unfold heap_ptr_at in *;
rewrite (f_equal (@globals 64 F) Fe:globals e=globals x)in P;exact P)
(group_frame x e log b len extra Fe G))as(Next & Keep).
split;[exact Next|intros a I;rewrite Keep by exact I;now rewrite(f_equal (@memory 64 F) Fe:memory e=memory x)].
- exact(preserve_reservations_trans x e ep _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Fe)
(preserve_reservations_trans e last ep _ _ _ _ _ Move (preserve_reservations_frame last ep _ _ _ _ _ Fl))).
Qed.


Import QadC QlR QTe QyN.
Import HostMemory.
End QbEQ.

Module Qc0y.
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
Import lemmas.
Import alignment.
Import Qco Qar Qad QbV.
Open Scope N_scope.

 
Lemma message_reservation_join {F}(s:state 64 F)bs tx msg fence first other top
(base extra:word 64->N->Prop):
message_tables_owning s bs tx msg fence first base ->
message_tables_owning s bs tx msg other top extra ->
message_tables_owning s bs tx msg fence first (fun b len=>base b len \/extra b len).
Proof.
intros(h & os & fs & ws & H & A & Cap & BT & TF & FM & MF & FH & B & T & O & R & W & Group & ND & Bounds)
(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wr & G & _ & Fit).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Group r I)). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->instance_ready s hp r)
by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(bound_instance_list_unique s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(bound_instance_list_unique s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(bound_instance_list_unique s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst old fresh warm.
exists hp,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;split;[exact(proj1(proj1 Group r I))|].
intros b len c k [X|Y];[exact(proj2(proj1 Group r I)b len c k X)|exact(proj2(proj1 G r I)b len c k Y)].
- intros b len [X|Y];[exact(Bounds b len X)|exact(Fit b len Y)].
Qed.
End Qc0y.

Module Qcqp.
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
Import lemmas.
Import alignment.
Import Qaw QkF QhU QxF Qas QY QT QiQ QU QbX Qap QaE QAE QaR Qet Qk0 Qbi Qai QJ Qc9 Qac Qkf Qew Qasj QcfD Qco Qcn QeO Qaa QN Qam Qar QG Qaz QbB Qdd Qdo.
Import Qcx.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_cache_to_launch input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en after last frame msg te fence first,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
reached process_body en process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\
opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\
message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
(exists before returned out entry,
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache after tx world item /\cache_placed after world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
((evaluate(preparation,after)=(Some(panSem.Return(ValWord frame)),last) /\
exists finish,journal_child_exit true after finish last (ValWord frame)) \/
exists u fin,reached process_child_tail after process_launch_tail u /\
evaluate(process_launch_tail,u)=(Some(panSem.Return(ValWord frame)),fin) /\state_frame last=state_frame fin /\
message_tables_owning u bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) /\
witness_storage_cache u tx world item /\cache_placed u world bs).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
destruct(system_cache_open input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & after & last & frame & msg & te & fence & first & En & At & Ret & Time & Names & Layout & Packet &
Link & Empty & _ & Handle & Input & Caller & tx & log & buf & Bound & Log & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Group & Records & Prefix).
exists en,after,last,frame,msg,te,fence,first.
split;[exact En|split;[exact At|split;[exact Ret|split;[exact Time|split;[exact Names|]]]]].
split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Empty|split;[exact Handle|split;[exact Input|split;[exact Caller|]]]]]]].
exists tx,log,buf;split;[exact Bound|split;[exact Log|split;[exact Buf|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cached|split;[exact Pl|split;[exact Gaps|split;[exact Group|split;[exact Records|]]]]]].
pose proof(proj1 Work)as Start.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
 
refine(launch_system_cache input ctxt s0 k sys after last lower frame bs pl rows n bo arr tx log buf msg te fence first world item (n2w 0)
D Sys (reached_trans _ _ _ _ _ _ En At) Prior Saved _ Time Layout Link Empty Input Handle Group
(conj Lo Bound) ltac:(lia) (proj1(proj1 Cat)) Work Cached Pl _ (Prefix _ _) Ret).
- rewrite Run;exact Cut.
- intros b len Seg;exact(proj1(Gaps b len Seg)).
- change(0+32<=w2n world);assert(32<=w2n sponge_frontier)by(vm_compute;discriminate);lia.
Qed.
End Qcqp.

Module QafD.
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
Import Qaw QbAI QkF Q2B Qas QT QU QbX Qap Qdl QaK QbAt QaR QdF Qai QfA QXO Qaf Q9M QJ QaY Qew Qc0y QasD QpP Qcqp Qco Qcn QeO QeB Qaa QN Q4c QG Qaz QSY QPk.
Import Qbqt Qac.
Import Qcx Qdo.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem system_driver_seed input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
has_word after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached process_launch_tail launch driver head ->
(exists tailfin final rv,
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
evaluate(driver,head)=(Some(panSem.Return rv),final) /\state_frame tailfin=state_frame final) /\
(forall packet:word 64,w2n tx<=w2n packet ->packet_clear head packet) /\
(exists w q,live_cache sys w q /\witness_storage_cache head tx w q) /\
forall address,launch_rollback_seed head tx log address ->root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Sys)as C.
destruct(system_cache_to_launch input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & other & last & frame & m & te & lower0 & top & En & Child & Ret & Time & (_ & M) & Layout & Packet &
Link & Empty & Handle & Input & Caller & tx0 & log0 & buf0 & Bound & J & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Tables & Records & Cases).
assert(other=after).
{ apply(unique_system_preparation sys other after C).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ En Child)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Tail(child_tail_preparation_site after)). }
subst other;unfold has_word in M,Msg;rewrite Msg in M;injection M as <-.
rewrite Log in J;injection J as <-.
destruct Cases as[(Fail & _)|(u & z & Launch & Body & Back & Own & W & P)].
{ destruct(driver_requires_prepared after head (path_code _ _ C _ _ Tail)(reached_trans _ _ _ _ _ _ At Head))as(post & Prepared).
destruct(reached_prepared_normal after post (path_code _ _ C _ _ Tail)Prepared)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(unique_system_launch sys u launch C (reached_trans _ _ _ _ _ _ Tail Launch) Site)as Same;subst u.
rewrite Call in Body;injection Body as Ec Ez;subst frame z.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof Own as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0 & _).
rewrite Ts in T0;injection T0 as <-.
assert(Cover:message_tables_owning launch bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)).
{ apply(message_reservation_join launch bs tx msg fence first lower0 top _ _ Group).
exact(narrow_message_tables launch bs tx msg lower0 top _ (cache_regions world item)(fun _ _ R=>or_intror R) Own). }
assert(U:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(S:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Tm:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(Base:sourceBase<=w2n world)
by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (proj1 Work)).
destruct(quiet_launch_storage input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf msg fence first world item
D U S (reached_trans _ _ _ _ _ _ Sys Site) Tm Active Cover Quiet P W Call Base (conj Lo Bound) Records
(fun b len Seg=>proj1(proj2(Gaps b len Seg))))as(h & final & out & Visit & Drive & End & CHead & Storage).
pose proof(unique_system_driver sys h head C (reached_trans _ _ _ _ _ _ Site Visit)(reached_trans _ _ _ _ _ _ Site Head))as E.
subst h;split;[exists last,final,out;exact(conj Ret(conj Drive(eq_trans Back End)))|].
split;[intros packet Size;exact(packet_clear_initial head tx packet world item CHead Size)|split;[exists world,item;exact(conj OriginCache CHead)|exact Storage]].
Qed.

Theorem system_driver_storage input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
has_word after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached process_launch_tail launch driver head ->
launch_rollback_seed head tx log address ->root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed Root Fields ev rec tail Chain.
exact(proj2(proj2(proj2(system_driver_seed input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head))) address Seed Root Fields ev rec tail Chain).
Qed.
End QafD.

Module Qa0W.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import Qaw QbAI QbG QxF Qas QY QT Qah QiQ QbX QFx Q15 Qap QaK QaWq Qcfn QbAt QaR Qa6 Qet Qk0 Qai Qfa QZy QfA Qaf Q9M QJ QaY Qag Qcp4 Qcn QeO Qaa QN Q4c QG QPk.
Import Qac Qd2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Local Example child_tail_ts:keeps_key (strlit "ts") no_fresh_tx process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_seed_at_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
reached process_launch_tail launch driver head ->
(forall msg te buf fence first,opened_child_layout after child ->gas_cell after child 112=Word msg ->
empty_message after msg te ->active_message_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first ->
system_recipient_inputs after msg bs ->message_warm_handle after child msg ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
forall depth dispatch ended v,reached preparation after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body dispatch ->
state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended tx) ->
exists address,launch_rollback_seed head tx log address.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Keep.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ M _ _ Sys)as C.
pose proof(path_code _ _ C _ _ Tail)as A.
destruct(initialized_system_open_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out To U P Cut Run Prior Cell)
as(process & other & last & frame & msg & te & tx0 & log0 & buf & address & fence & first & En & Child & Ret &
Layout & Link & Empty & Tables & Inputs & Handle & Fields & Floor & Order).
assert(other=after).
{ apply(unique_system_preparation sys other after C).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ En Child)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Tail(child_tail_preparation_site after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec & Cur & Gap).
destruct(child_tail_launch after last _ rec A Cur Ret)as[(r & failed & Fail)|(post & u & z & Prep & Launch & Body & _)].
{ destruct(driver_requires_prepared after head A (reached_trans _ _ _ _ _ _ At Head))as(q & Hit).
destruct(reached_prepared_normal after q A Hit)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(unique_system_launch sys u launch C (reached_trans _ _ _ _ _ _ Tail Launch) Site)as Same;subst u.
rewrite Call in Body;injection Body as Eq _;subst frame.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(proj1(forallb_forall _ _)miss_layout_keys (strlit "ts") ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_ & _ & _ & J0 & _).
rewrite(proj1(fixed_journal_pair start out after sys _ _ M Out(reached_trans _ _ _ _ _ _ To Tail) To)),J in J0.
injection J0 as <-.
assert(Time:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exists address.
exact(system_seed_dispatch input ctxt s0 k lower out sys after last launch launched head child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg te fence first address D U1 P1 Out To Tail Ret At Time Active Call Quiet Head Layout Link
Empty Tables Fields (Keep msg te buf fence first Layout Link Empty Tables Inputs Handle Floor Order)).
Qed.
End Qa0W.

Module QadP.
Import Qgo.
Import QYA.
Import Qgk.
Import Qqz.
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
Import Qaw Qcx Q2B QbG Qas QT QU QbX Qp7 QbF QaK QaE Qb1 QbA QaR QdF Qai QfA QJ QaY Qac QSd Qkf Qew Qad9 QbEQ QmD QJJ Qqi QafD Qa0W Qcn QeO QeB Qaa QN Q4c QG Qaz Qdp.
Import Qc1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_storage_initial input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
has_word after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached process_launch_tail launch driver head ->
w2n cell+8<=w2n bs ->
root_structure head ->root_operand_placement head ->beacon_packet_fields head ->
w2n log+QaE.journal_bytes<=w2n tx /\
(lower<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)).
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(Seed:exists address,launch_rollback_seed head tx log address).
{ refine(system_seed_at_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log
D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
intros depth dispatch ended v.
exact(history_header_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v
D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address & Seed).
split;[exact(proj1(proj2(proj2 Seed)))|intro Time].
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Tail (reached_trans _ _ _ _ _ _ At Head)))as Visit.
assert(U1:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exact(placed_storage_initial input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first
D Visit U1 P1 ltac:(lia) Root Place Fields
(system_driver_storage input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed)).
Qed.
End QadP.

Module QbNW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import ListNotations.
Import Qm9 Qcx QmQ QaDW QaT Qfm Qbf QbF QcY Qaj Qb1 QbA QaR QaN Qer QJ Qac QaCA QaT9 QmD QSp Qqi QnH Qayn QN Qar QG QaF Qad.
Import QxE QWC.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Joint.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Theorem history_writer_motion (Live:S->Prop):
motion_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
history_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros Main x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(Main x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(Clean & Op).
split.
- intro C;destruct(Clean C)as(Store & Motion).
split;[exact Store|]. intros _ hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
- intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
destruct(Op pc u op NC Pc Site Fetch Call EndFrame No Here Writer)as(Store & Motion).
split;[exact Store|]. intro More.
intros hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
Qed.
End Joint.
End QbNW.

Module QacX.
Import QoX.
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
Import extra.
Import HostMemory.
Import Qik Qcx Qbqt QaDW Qah Qbf QbF Qeq Qb1 QbA QQ Qab QnH QN Qam Qar Qad.
Import Qbfl Qew QhY Qdo QbL Qeh.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QpF Qy8 Qq9 Ql2.

Lemma history_buffer_high bs buf item (arr:word 64):
88<=w2n bs ->w2n bs<=w2n arr ->cache_buffer_order bs buf item ->
forall p k,scan_high_arrays (history_cut arr) item p k ->w2n buf+64<=w2n p.
Proof.
intros Low Order Gap p k (Seg & High).
specialize(Gap p k Seg);pose proof(history_cut_end arr ltac:(lia));lia.
Qed.

 
Theorem history_buffer_prefix (start sys head:S) lower bs arr tx packet (buf:word 64):
mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->
entry_cache start sys bs arr ->
(forall h w q,heap_ptr_at sys h ->witness_storage_cache sys h w q ->cache_buffer_order bs buf q) ->
(exists w q,live_cache sys w q /\witness_storage_cache head tx w q) ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
exists ws item,live_cache x ws item) ->
packet_growth head lower packet ->
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
forall ws item,live_cache x ws item ->history_bands bs arr tx packet item /\cache_buffer_order bs buf item.
Proof.
intros M Low Ord Arr Before After (h & w & q & H & Work & Cache & Placed & Layout) Order Id Live Grow.
set(base:=n2w(w2n buf-64):word 64).
assert(E:w2n base+128=w2n buf+64).
{ unfold base;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia. }
assert(Entry:entry_cache start sys bs base).
{ exists h,w,q;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros p k Seg;destruct(Layout p k Seg)as[A|[B R]];[now left|].
pose proof(Order h w q H Cache p k Seg);right;split;[lia|exact R]. }
intros x Pr On Time ws item Ready.
pose proof(history_bands_prefix start sys head lower bs base tx packet M Low ltac:(lia) ltac:(lia) After
Entry Id Live Grow x Pr On Time ws item Ready)as Bands.
split;intros p k Seg;specialize(Bands p k Seg);lia.
Qed.
End QacX.

Module QMA.
Import QAH.
Import Qj1 Q1N.
Import Qgo.
Import QYA.
Import Qgk.
Import QnH QaeZ.
Import Qum.
Import Qub QDn.
Import QvV.
Import Qqz.
Import QoX.
Import QlR QTe.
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
Import Qaw Qc1 Q2B QbG Qas QT QU Qd5 QbX Qp7 Qap QbF Qak Qb1 QbA QQ QaR Qai QfA QJ Qkf Qew QadP QbNW QaT9 QOu QBa QoC QmD Qnh QJJ QSp Q8R QQD Qqa Qcn QeO QeB Qaa QaH QaQ QN QG Qaz QbB Qdp.
Import QnG QLs.
Import Qcq QaK Qac.
Import QpP QtJ.
Import QaE Qab QYo Qv8 QMO Qqi.
Import QpF Qcx.
Import QadC.
Import QacX Qdo Qad.
Import Q4k.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma history_storage_motion input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
payment_meter_origin head lower Live ->
receipt_root_query head msg owns ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
payment_light_sites start lower ->launch_storage_ready start lower ->
packet_writer_regions head lower bs tx msg fence first Live ->
rollback_heads_from start(high+1) ->clean_residuals start high ->
payment_packets start head lower bs tx msg fence first Live /\
storage_buffers head (lower+1) Live /\
history_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
motion_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start lower Site U P Front Before After Bound Geo Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Packets:payment_packets start head lower bs tx msg fence first Live).
{ intros x Hist On Time;exact(proj1(proj2(Heads x Hist On ltac:(lia)))). }
assert(Buff:storage_buffers head (lower+1) Live).
{ intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev ActiveAt.
destruct(proj1(proj1(Heads x Hist On ltac:(lia))))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(placed_frame_buffer(state_frame a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold active_child in E,ActiveAt.
rewrite(f_equal (@globals 64 _) Same:globals a=globals x),E in ActiveAt;injection ActiveAt as <-;exact Buf. }
pose proof(storage_from_cleanup input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Clean Site (N.le_refl _) Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))as Actions.
pose proof(dispatch_storage_motion input ctxt s0 k head high high bs pl rows n bo arr tx log buf msg fence first floor owns Live
D Site (N.le_refl _) U P Bound Geo Front Query Journal Tables (fun x H O T=>Heads x H O ltac:(unfold lower;lia)) Light LaunchReady Regions Actions)as Main.
pose proof(history_writer_motion start head lower bs pl rows n bo arr tx log buf msg fence first Live Main)as Writers.
destruct(history_writer_parts start head lower bs pl rows n bo arr tx log buf msg fence first Live
M Fuel Buff Writers)as(Rest & Move).
pose proof(memory_transitions input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site U P Front Before After Rest)as Steps.
exact(conj Packets(conj Buff(conj Writers(conj Main Steps)))).
Qed.
End QMA.

Module QLl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi BBCopy QWz QSZ QBn QaqY QS0 Qr8 Qs3 QqJ QQg QRN QGe Qczz QSR Qas QY QT Qm6 Qav Qiy Qap Qkp QdR QaT Qfm Qbf QbF QcY QaK Qmg Qeq QaE Qb1 QbA QQ QaR QcQ QdF QbO Qab QxZ Qai QaN QJ Qac Qag QHQ QoC QmD QtK Qaa QN QG QaF QgD Qay.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate.

Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition history_pending_edges (start head:S) lower (Inv Extra:S->Prop) (pending:S->S->N->Prop):=
forall x y,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->live_history Inv head x ->Inv x ->Inv y ->
past_meter head (clock y) ->Extra x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Theorem history_account_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active (fun s t j=>tstore_pending s t j bs tx) ->
history_meter_edges start head lower Inv Active.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Journal After Active Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work)as TailDebit.
destruct Heads as((Bank & Keys) & (Full & Floors & Owner & Order) & Target & J).
destruct(packet_owner_reserved start x bs tx msg fence first Full Floors Owner)as((_ & C) & _).
destruct(J Prefix Lx (dec_clock x) eq_refl)as(Tables & _ & _ & _ & Warm & Core & _).
pose proof(handles_from_core _ _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)as Ix.
pose proof(declaration_base _ _ _ D:base_addr start=n2w sourceBase)as Base.
assert(LogStep:log_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit).
{ clear Pending;intro Pending;rename TailDebit into Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (tstore_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(indexed_stack_transfer (dec_clock x)en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame (conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys frame_iteration(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in GlobalTime;exact(N.le_trans _ _ _ GlobalTime(evaluate_clock _ _ _ _ E)). }
assert(A:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(initialized_tstore_dispatch input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first lower
D M Base Sys (reached_trans _ _ _ _ _ _ Iter LocalSite) Low U P Journal After Fr Gap A (proj1(proj1(proj2 IH))) Fe Call).
}
assert(Other:account_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit).
{ clear Pending;intro Pending;rename LogStep into Other.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(proj1(proj1 Pending))as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In & Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (log_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
pose proof(f_equal (@memory_globals _)Frame)as Eq.
pose proof(xinv_data x en root stack ev rec tail l Nest Eq (f_equal (@memaddrs 64 _)Frame)Xs)as Xen.
pose proof(buffer_data_transfer x en ev Eq Buf)as Ben.
assert(Aen:guest_arenas en)by(change(guest_arenas(state_frame en));rewrite Frame;exact Arena).
pose proof(proj1(meter_ranges x en (ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
destruct(copy_cells en ev Ben Aen (Ready ev(proj1(proj1(proj1 Xen)))))as(H32 & H64 & Limit & _).
exact(log_meter_dispatch start en u root stack ev rec tail l (w2n b) _ _ M Caller Log Fe (path_mapped _ _ _ _ M Caller)
Nest Xen Ben Aen (load_cell_word _ _ _) H64 Limit ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned) Call).
}
destruct(classical_dec(cleanup_step(dec_clock x)y j))as[Done|NC].
- apply Other;split;[split;[exact Pending|contradiction]|contradiction].
- destruct(classical_dec(self_pending(dec_clock x)y j bs tx))as[Rest|Hit].
+ clear Pending;rename Rest into Pending.
pose proof(proj1 Pending)as[Done|(_ & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
destruct(classical_dec(exists op,eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(account_opcode op))))as[(op & Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as <-;exact(No(ex_intro _ h H)). }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(indexed_stack_transfer (dec_clock x)en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame (conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys frame_iteration(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(proj1(meter_ranges x en (ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
exact(account_dispatch_metered op input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D M Sys (reached_trans _ _ _ _ _ _ Iter LocalSite) GlobalTime Ready (buffer_data_transfer x en ev (f_equal (@memory_globals _)Frame)Buf) (conj Nest(conj(conj Xa(conj Ca(fun _ _=>eq_refl)))(conj(conj Stack L)(proj2 IH))))
Sponge U P (eq_trans Fe (eq_trans(eq_sym Fetch)Hit)) Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
+ pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct Pending as[Done|(NCl & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
assert(Ready:selfbalance_ready(dec_clock x)bs tx).
{ destruct(classical_dec(selfbalance_ready(dec_clock x)bs tx))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|intros;exact No]. }
assert(F71:eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71))).
{ destruct(classical_dec(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71))))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|].
intros _ p E;rewrite Pc in E;injection E as <-;contradiction. }
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
assert(Id:Some(ValWord(w2w b:word 64))=Some(ValWord(n2w 71)))by exact(eq_trans(eq_sym Fetch)F71);pose proof(eq_trans Fe Id)as Fee.
assert(Rdy:selfbalance_ready en bs tx).
{ intros a A;assert(Ax:active_child x a)by(change(active_child(state_frame x)a);rewrite <-Frame;exact A).
destruct(Ready a Ax)as(cm & target & Lim & Ptr & Tgt & Key).
exists cm,target;split;[exact Lim|].
assert(Mem:memory en=memory x)by exact(f_equal (@memory 64 _) Frame).
unfold gas_cell;rewrite Mem;split;[exact Ptr|split;[exact Tgt|]].
destruct Key as[K|[K|K]];[now left|right;now left|right;right;intros h a0 E;apply(K h a0);now rewrite E,Frame]. }
exact(self_dispatch_metered input ctxt s0 k en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D M Caller Nest Rdy (conj Xa(conj Ca(fun _ _=>eq_refl)))
(indexed_stack_transfer (dec_clock x)en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame (conj(proj1 Live)Ix))
Sponge U P Fee Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
Qed.
End QLl.

Module Q0u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi QBn QEO Qr8 QqJ QQg QGe QaIM QMv QSR Qgu Qas QT QaT Qfm Qbf QbF QcY Qaj QaK Qeq Qb1 QbA QQ QaR QdF QbO Qai QaN Qer QJ Qac Qaa QN QrS QG QaF Qay.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import QQB Qs3 QLl QoC QmD Qqi QpP Qav Qkf QxZ QRH.

Theorem history_sload_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
(forall cut,lower<=cut ->past_meter head cut ->
forall x,live_history Inv head x ->enters_loop frame_guard x=true ->cut<clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
history_pending_edges start head lower Inv Active (fun s t j=>sload_pending s t j bs tx) ->
history_pending_edges start head lower Inv Active (fun s t j=>tstore_pending s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Active Cache Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
pose proof(declaration_base _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (sload_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(proj2(proj2(proj2 Heads)) Prefix Lx (dec_clock x) eq_refl)as(_ & _ & _ & _ & Warm & _).
refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
assert(A:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
assert(Iter:reached main sys frame_iteration(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
unfold w2w in Fe;rewrite Code in Fe.
refine(initialized_sload_dispatch input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak lower
D M Base Sys (reached_trans _ _ _ _ _ _ Iter LocalSite) Fr Gap A L TimeSys U P
_ Fe Call).
pose proof(Cache (clock y) ltac:(lia) Past x Hist On ltac:(lia) ev rec tail Cs)as Stored.
pose proof(proj1(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x en _ Frame Stored))as Owner.
intros kb Kb.
destruct(receipt_cache_at_dispatch input ctxt s0 k en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Caller Owner Kb)
as(_ & ws & item & _ & Workspaces & _ & _ & _ & CacheEn & Apart).
exists ws,item;exact(conj Workspaces(conj Apart(cache_frame_eq en (state_frame en) ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first eq_refl CacheEn))).
Qed.
End Q0u.

Module Qbox.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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

Import Qbl QaUK Qa4l QaDS QaG6 Qblg QbnU Qbn5 Qbdj Qan3 QjU QY QT Qazj QajR QfD Qh3 Qdm QsY QaT QZ Qaq Qb5 QaK Qcq Qak QakC QSC QkO Qa4 QuT Qao7 Qom QuN Qa3l QaRS QQ QcP Qab QeM QJ Qac Qag QlY Qaa QN Qa7 QG QbD QhV Qaz Qbv Qbfe.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_light_meter {F}(s h t:state 64 F) ev rec kb bs lower r:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
table_store_frames s h ev rec lower ->
qbb s ev rec h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->qbb s ev rec t /\spendable t ev<=spendable h ev /\
(forall w,sstore_word ev w ->w2n rec<=w2n w ->memory t w=memory h w).
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
set(P:=fun x:state 64 F=>qbb s ev rec x /\spendable x ev<=spendable h ev /\
(forall w,sstore_word ev w ->w2n rec<=w2n w ->memory x w=memory h w)).
refine(mapped_lexical_check opcode h P sstore_leaf sstore_calls M _ _ _ sstore_checked r t (conj Live (conj (N.le_refl _) (fun _ _ _=>eq_refl))) Run _).
- intros x y Mx Eq D B (Q & Old & Protected);split;[exact(qbb_data s x y ev rec Eq Q)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(conj Old Protected).
- intros q Check x o z L (Q & Old & Protected) Body Flow.
pose proof(proj1(proj1(proj1 Q)))as Px.
split.
{ apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qag.read_only Qac.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
exact(qbb_data s x z ev rec(read_only_sound _ NoCalls q Read x z o (lreach_code _ _ _ _ (proj1 M) L) Body)Q).
- destruct q;try discriminate Sq.
exact(proj1(refund96_keep x z s ev rec _ _ o _ (or_introl eq_refl) Sq Fr Gap Q Body Flow)). }
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply(sstore_leaf_credit_word h x z ev q o _ (proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !frame_slot_offset in E by lia;lia. }
split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
apply(sstore_leaf_credit_word h x z ev q o w (proj1 M)(proj1 Px)Fr Check L Body Flow).
apply Away;cbn[List.In];tauto. }
rewrite(spendable_fields x z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L (Q & Old & Protected) En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
split;[exact(qbb_data s x z ev rec Eq Q)|unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory x);exact(conj Old Protected)].
+ split.
2:{ split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
exact(sstore_frame_word x z ev f args body ls rt o Mx Fr (proj1(proj1(proj1(proj1 Q)))) Gas En Body Flow w Away). }
exact(N.le_trans _ _ _ (sstore_frame_meter x z ev rec site f args body ls rt o Mx Fr (proj1(proj1(proj1 Q))) Gas Here En Body Flow) Old). }
apply member_name_in in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
1-3:refine(stack_inv_q opcode h s ev rec site _ args M Fr Gap _ Here x body ls rt o z At Q En Body Flow);reflexivity.
* exact(credit_inv_light opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
* exact(charge_inv_q opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Keep:forall addr,w2n rec<=w2n addr ->qbb s ev rec z /\memory z addr=memory x addr).
{ intros addr A.
pose proof(executing_stack_floor x ev rec(proj1(proj1 Q)))as Floor.
destruct W as[<-|[<-|W]].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Kb Fit L Here En Body Logic.I)as(G & Words).
split;[|apply Words;right;lia].
refine(high_keys_banks s x z ev rec Fr Gap _ _ (proj1 Q)(proj2 Q));[intros k _;now rewrite G|].
intros a B;apply Words;right;lia.
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)(proj1 Mx) (All _ _ At)
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
split;[|apply Words;right;lia].
refine(high_keys_banks s x z ev rec Fr Gap _ _ (proj1 Q)(proj2 Q));[intros k _;rewrite G;reflexivity|].
intros a B;apply Words;right;lia.
- destruct(Frames site f args x body ls rt v z W L Here Q En Body ltac:(lia))as(G & Words).
exact(conj(high_keys_banks s x z ev rec Fr Gap G Words (proj1 Q)(proj2 Q))(Words addr A)). }
split;[exact(proj1(Keep rec (N.le_refl _)))|].
assert(Kept:forall i,i<=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;refine(proj2(Keep _ _)).
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros w Away High;exact(eq_trans(proj2(Keep w High))(Protected w Away High)). }
rewrite(spendable_fields x z ev (Kept 64 ltac:(lia))(Kept 192 ltac:(lia)));exact Old.
- destruct r;exact Good || contradiction.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem store_initialized_meter input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->
(active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev) /\
(forall w,sstore_word ev w ->scratchStart<=w2n w ->w2n rec<=w2n w ->
handler_outside ev rec w ->memory t w=memory s w).
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(dispatch_key_limits input ctxt s0 k s D Site)as(bs & kb & Bs & Key & Fit & Fits).
assert(Handler:forall h z r,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,z) ->finish_or_error r ->
qbb s ev rec z /\spendable z ev<=spendable h ev /\
(forall w,sstore_word ev w ->w2n rec<=w2n w ->memory z w=memory h w)).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as Live.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(store_light_meter s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _ (Frames h At E) Live Body Flow ltac:(lia)).
- rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key.
- intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & B & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in B;injection B as <-;exact Sk.
}
split.
- refine(sstore_meter_call frame_dispatch_call s s t ev rec (reached_root _ _) Fetch Ms Fr Gap _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q & Pay & _).
exact(conj(proj1(proj1(proj1 Q)))Pay).
- intros w Away High Level Outside.
refine(sstore_word_call frame_dispatch_call s s t ev rec w (reached_root _ _) Fetch Ms Fr Gap Outside _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q & _ & Keep).
exact(conj(proj1(proj1(proj1 Q)))(Keep w Away Level)).
Qed.
End Qbox.

Module QZd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi QBn QEO Qr8 QqJ QQg QGe QaIM QMv QSR Qgu Qas QT QaT Qfm Qbf QbF QcY Qaj QaK Qeq Qb1 QbA QQ QaR QdF QbO Qai QaN Qer QJ Qac Qaa QN QrS QG QaF Qay.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import QQB Qs3 QLl QoC QmD Qqi QpP Qav Qkf QxZ QRH.

Import Qab Qsz BBPc QmQ Qblf QiD Qnh QZN Qhu QvH Qbox Qdm Qcq.
Import ListNotations.

Definition history_store_pending (s t:state 64 HostMemory.HostMemory) j bs tx:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)[71;240;241;242;244;245;250;255] /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Theorem history_store_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
payment_seeds start lower ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active (fun s t j=>history_store_pending s t j bs tx) ->
history_pending_edges start head lower Inv Active (fun s t j=>sload_pending s t j bs tx).
Proof.
intros D start main M Sys Path Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=85))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS(conj _ Self)))))].
cbn[after_sload List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(proj2(proj2(proj2 Heads)) Prefix Lx (dec_clock x) eq_refl)as(_ & _ & _ & _ & Warm & _).
assert(Inside:reached driver head frame_iteration(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop (while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(iteration_launch_results_pc _ head(dec_clock x)y C Inside Run)
as[Fin|(q & result & Q & Loc & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(NoPrice:~priced_stack_at a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(payment_unpriced_byte b _ ltac:(lia) ltac:(lia) ltac:(lia) Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)packet_writers)by(rewrite Code;cbn[packet_writers List.In];do 6 right;left;reflexivity).
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia) Bank Work pc result b AS NC N1 N2
(fun X=>Skip(proj1 X)) NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(sstore_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call Exact.
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
assert(A:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
change(en=a)in Exact;subst en.
assert(Memory:store_memory (lower+1) a ev rec)by(exact(Cells ev rec (proj1 A) Fr Gap)).
unfold w2w in Fe;rewrite Code in Fe.
refine(store_initialized_meter input ctxt s0 k a u ev rec (lower+1) D Caller Fe Call ltac:(lia) (proj1 A) _ Fr Gap _).
- change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buf.
- exact(store_sites_warm input ctxt s0 k a ev rec (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Caller (proj1 A) Fr L Memory).
Qed.
End QZd.

Module Q0m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaKG QBn QEO Qr8 QqJ QaPZ QRN QC8 Qgu Qas QY Qm6 QhB QiD Qdm Qap Qkp QaT Qfm Qbf QbF QcY Qaj Qdl QaK Qmg Qeq Qb1 QbA QQ QcP QaR QcQ QdF QbO Qab Qai QaN QrD QJ Qac Qag Qaa QRR QN QG QaF QhV Qay.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import QT Qcq.

Import QGe Qbqz QQB Qa0H Qjw QlA QanF Qq1 Qtm Qp9 Qgo.

Import Qer QrS QLl QZd QoC QmD QtK Qrz Qqa QMx Qra QaQ QxZ Qmi QQg.

Definition history_call_pending (s t:state 64 HostMemory.HostMemory) j:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)[240;241;242;244;245;250;255]).

Theorem history_target_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first owns (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
receipt_root_query head msg owns ->
(forall x,Inv x ->runtime_tables_owning x bs tx msg fence first owns) ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active history_call_pending ->
history_pending_edges start head lower Inv Active (fun s t j=>history_store_pending s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Query Tables Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct In as[Code|OtherIn].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS OtherIn))))]. }
destruct Heads as((Bank & Keys) & (Full & Floors & Owner & Order0) & Targets & J).
destruct(packet_owner_reserved start x bs tx msg fence first Full Floors Owner)as((_ & C) & _).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(J Prefix Lx en Frame)as(T & Sponge & _ & _ & (child & r & aa & ak & Fr & Small & Gap & St & L) & Core & Links & _).
pose proof(handles_from_core _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Cs Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query (Tables x Lx)
(target_from_stack head bs msg x ev rec tail (proj1 Targets) Cs Missing)). }
destruct(Target)as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal (@memory 64 _) Frame).
assert(Key:separated_block_account_key bs target \/created_key en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(created_key_regions x en bs tx msg fence first target _ A).
apply(regions_frame x x en _ _ _ _ _ Frame);intros pred H;exists pred;auto. }
pose proof(proj1(Links bs tx Bs Ts))as F.
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit (while_body_run _ _ _ w G Pos Tick)) Inside)as Hit.
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
unfold w2w in Fe;rewrite <-Code in Fe.
exact(self_meter_site input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak
D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold gas_cell;rewrite Mem;exact Ptr)
ltac:(unfold gas_cell;rewrite Mem;exact Tgt) Key (conj Xa(conj Ca(fun _ _=>eq_refl)))
(conj St Ix) Sponge U P Fe Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
Qed.
End Q0m.

Module Q6Y.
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
Import Qpu QaKH Qa1Y Qa4t Qacl QbgT QaLi QaXN QaBa QaAj QaFA QaNt QiY QGm QaVB QY QT QhB Qap QaT QZ Qih QaK Qcq Qak QaX6 Qtm Qa4 Qaw1 Qvf QQ Qa6 QcQ Qab Qai Qan QJ QaY Qac Qaa QN Qha Qa7 QG QhV.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem indexed_destruct_credit input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
spendable t ev<=spendable h ev /\gas_cell t ev 32=gas_cell h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(destruct_high_words input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(destruct_clear_flow h t ev r lower (ev+n2w 32)%w (path_mapped _ _ _ _ M Hit) Eh Fr _ ltac:(lia) _ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L (ev+n2w 32)%w ltac:(lia)). }
refine(destruct_meter_flow h t ev r lower (path_mapped _ _ _ _ M Hit) Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem initialized_destruct_meter input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
destruct_fields s ev rec ->placed_frame_buffer s ev ->
(active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\
gas_cell t ev 32=gas_cell s ev 32 /\observed_equal s t ev rec.
Proof.
intros D start U P Site Fetch Run Time Fields Pb.
pose proof(light_destruct_dispatch input ctxt s0 k s t ev rec lower D U P Site Fetch Run Time Fields Pb)as Saved.
destruct Fields as
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B0 & Loc & Init & Journal & Log & Apart).
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k s D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(indexed_destruct_credit input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms (reached_root _ _) Fetch B0 Loc Order Floor Cut Init Journal Log)as Pay.
rename B0 into Live.
pose proof(proj1(proj1(proj1(proj1(proj2 Live)))))as St.
destruct(nested_frame_geometry _ _ _ (proj1 Live))as((Fr & Gap & _) & _).

split.
- refine(simple2_credit_dispatch 255 (or_intror(or_introl eq_refl)) frame_dispatch_call s s t ev rec St (reached_root _ _) Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached frame_dispatch_call s (function_body guestFn_op_selfdestruct) h)in Hit.
change(evaluate((function_body guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(state_frame s)ev);rewrite <-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+ refine(proj2(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) frame_dispatch_call s s t ev rec (ev+n2w 32)%w St (reached_root _ _) Fetch Ms Fr Gap _ _ Run)).
* pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
* intros h y r Hit Eq Eval Good.
change(reached frame_dispatch_call s (function_body guestFn_op_selfdestruct) h)in Hit.
change(evaluate((function_body guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
change(gas_cell y ev 32=gas_cell(state_frame s)ev 32);rewrite <-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+ exact(proj2(proj1 Saved)).
Qed.
End Q6Y.
